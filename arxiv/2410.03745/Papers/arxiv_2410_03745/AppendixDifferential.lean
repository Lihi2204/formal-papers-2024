module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David A. Cox, "Notes on Three Formulas of
   Abel", arXiv:2410.03745, https://arxiv.org/abs/2410.03745. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03745.DifferentialFormula
public import TauCeti.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Abel's Original Differential Formula, Sylow's Correction, and Rowe's `Θ` Form

Formalization of Appendices A.2–A.4 of David A. Cox, *Notes on Three Formulas of Abel*
(`arXiv:2410.03745v1`), proved under standard Lean axioms:
* **Abel's Partial-Fraction Proof (`\label{SecRoweAbel}`,
  `\label{n86}`–`\label{n88a}`)**: `abel_eq_n86`, `abel_eq_n87`, `abel_eq_n88`, `abel_eq_n89`,
  `abel_eq_n88a`, `abel_original_formula_dv`, and `abel_original_formula_dv_roots`.
* **Sylow's Correction and Figure Transformation**: `sylowTheta1`, `mul_sylowTheta1_of_dvd`,
  `abel_remark_A11_counterexample`, and `abel_figure_A2_transformation`.
* **Rowe's `Θ`-Operator Form**: `abel_formula_dv_booleTheta`.

Source discrepancies: None.
-/

public section
noncomputable section

namespace Papers.arxiv_2410_03745
open Polynomial
open scoped Polynomial.Bivariate

/-! ### Section 1: Regularity and Linearity Helpers at Finite Places -/

section PlaceHelpers
variable {L : Type*} [Field L]

private theorem div_mem_integers {β : L} (P : L[X]) {Q : L[X]} (hQ : Q.eval β ≠ 0) :
    (algebraMap L[X] (RatFunc L) P / algebraMap L[X] (RatFunc L) Q) ∈
      (ratFuncPlaceAt β).integers :=
  mem_integers_adicOfIrreducible_X_sub_C_iff.mpr fun h0 ↦
    hQ (eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd P Q) h0)
private theorem one_div_mem_integers {β : L} {Q : L[X]} (hQ : Q.eval β ≠ 0) :
    (1 / algebraMap L[X] (RatFunc L) Q) ∈ (ratFuncPlaceAt β).integers := by
  rw [← map_one (algebraMap L[X] (RatFunc L))]; exact div_mem_integers 1 hQ
private theorem ratFuncDeriv_mem_integers {β : L} {g : RatFunc L}
    (hg : g ∈ (ratFuncPlaceAt β).integers) : ratFuncDeriv g ∈ (ratFuncPlaceAt β).integers := by
  have hgd : ratFuncDeriv g = algebraMap L[X] (RatFunc L)
      (g.num.derivative * g.denom - g.num * g.denom.derivative) /
        algebraMap L[X] (RatFunc L) (g.denom ^ 2) := by
    conv_lhs => rw [← RatFunc.num_div_denom g]
    rw [ratFuncDeriv_div, ratFuncDeriv_algebraMap_polynomial, ratFuncDeriv_algebraMap_polynomial,
      map_sub, map_mul, map_mul, map_pow]
  exact hgd ▸ div_mem_integers _
    (by simp [pow_ne_zero 2 (mem_integers_adicOfIrreducible_X_sub_C_iff.mp hg)])
private theorem iterated_ratFuncDeriv_mem_integers {β : L} (k : ℕ) {g : RatFunc L}
    (hg : g ∈ (ratFuncPlaceAt β).integers) :
    (ratFuncDeriv^[k]) g ∈ (ratFuncPlaceAt β).integers := by
  induction k generalizing g with
  | zero => exact hg
  | succ m ih => rw [Function.iterate_succ_apply]; exact ih (ratFuncDeriv_mem_integers hg)
private theorem ratFuncEvalAt_add_of_mem_integers {β : L} {g₁ g₂ : RatFunc L}
    (hg₁ : g₁ ∈ (ratFuncPlaceAt β).integers) (hg₂ : g₂ ∈ (ratFuncPlaceAt β).integers) :
    ratFuncEvalAt β (g₁ + g₂) = ratFuncEvalAt β g₁ + ratFuncEvalAt β g₂ := by
  rw [ratFuncEvalAt_eq_laurentCoeff_zero (Subring.add_mem _ hg₁ hg₂),
    ratFuncEvalAt_eq_laurentCoeff_zero hg₁, ratFuncEvalAt_eq_laurentCoeff_zero hg₂, map_add]
private theorem ratFuncEvalAt_neg_of_mem_integers {β : L} {g : RatFunc L}
    (hg : g ∈ (ratFuncPlaceAt β).integers) : ratFuncEvalAt β (-g) = -ratFuncEvalAt β g := by
  rw [ratFuncEvalAt_eq_laurentCoeff_zero (Subring.neg_mem _ hg),
    ratFuncEvalAt_eq_laurentCoeff_zero hg, map_neg]
private theorem ratFuncEvalAt_C_mul_of_mem_integers {β : L} (c : L) {g : RatFunc L}
    (hg : g ∈ (ratFuncPlaceAt β).integers) :
    ratFuncEvalAt β (RatFunc.C c * g) = c * ratFuncEvalAt β g := by
  have hc_mem : (RatFunc.C c : RatFunc L) ∈ (ratFuncPlaceAt β).integers := by
    rw [← RatFunc.algebraMap_C, ← div_one (algebraMap L[X] (RatFunc L) (C c)),
      ← map_one (algebraMap L[X] (RatFunc L))]; exact div_mem_integers _ (by simp)
  rw [ratFuncEvalAt_eq_laurentCoeff_zero (Subring.mul_mem _ hc_mem hg),
    ratFuncEvalAt_eq_laurentCoeff_zero hg,
    show RatFunc.C c * g = c • g by rw [Algebra.smul_def, RatFunc.algebraMap_eq_C],
    map_smul, smul_eq_mul]
private theorem ratFuncEvalAt_sum_of_mem_integers {ι : Type*} (β : L) (s : Finset ι)
    (f : ι → RatFunc L) (hf : ∀ i ∈ s, f i ∈ (ratFuncPlaceAt β).integers) :
    ratFuncEvalAt β (∑ i ∈ s, f i) = ∑ i ∈ s, ratFuncEvalAt β (f i) := by
  rw [ratFuncEvalAt_eq_laurentCoeff_zero (Subring.sum_mem _ hf), map_sum]
  exact Finset.sum_congr rfl fun i hi ↦ (ratFuncEvalAt_eq_laurentCoeff_zero (hf i hi)).symm
private def ratFuncDerivLin : Module.End L (RatFunc L) :=
  (ratFuncDeriv (K := L)).toLinearMap
private theorem ratFuncDeriv_iterate_eq_pow (k : ℕ) (g : RatFunc L) :
    (ratFuncDeriv^[k]) g = (ratFuncDerivLin ^ k) g :=
  (pow_apply_eq_iterate ratFuncDerivLin k g).symm
private theorem iterated_ratFuncDeriv_sum {ι : Type*} (k : ℕ) (s : Finset ι) (f : ι → RatFunc L) :
    (ratFuncDeriv^[k]) (∑ i ∈ s, f i) = ∑ i ∈ s, (ratFuncDeriv^[k]) (f i) := by
  simp only [ratFuncDeriv_iterate_eq_pow, map_sum]
private theorem iterated_ratFuncDeriv_C_mul (k : ℕ) (c : L) (g : RatFunc L) :
    (ratFuncDeriv^[k]) (RatFunc.C c * g) = RatFunc.C c * (ratFuncDeriv^[k]) g := by
  have hsmul : ∀ h : RatFunc L, RatFunc.C c * h = c • h := fun h ↦ by
    rw [Algebra.smul_def, RatFunc.algebraMap_eq_C]
  rw [ratFuncDeriv_iterate_eq_pow, ratFuncDeriv_iterate_eq_pow, hsmul, map_smul, ← hsmul]
private theorem iterated_ratFuncDeriv_neg (k : ℕ) (g : RatFunc L) :
    (ratFuncDeriv^[k]) (-g) = -(ratFuncDeriv^[k]) g := by
  simp only [ratFuncDeriv_iterate_eq_pow, map_neg]
private theorem iterated_ratFuncDeriv_add (k : ℕ) (g₁ g₂ : RatFunc L) :
    (ratFuncDeriv^[k]) (g₁ + g₂) = (ratFuncDeriv^[k]) g₁ + (ratFuncDeriv^[k]) g₂ := by
  simp only [ratFuncDeriv_iterate_eq_pow, map_add]
private theorem pow_mul_div_mem_integers {ιJ : Type*} {J : Finset ιJ} {c : L} (hc : c ≠ 0)
    {β : ιJ → L} (hβ : Set.Pairwise (J : Set ιJ) (fun j₁ j₂ ↦ β j₁ ≠ β j₂)) {ν : ιJ → ℕ}
    {θ₁L : L[X]} (hθ₁ : θ₁L = C c * ∏ j ∈ J, (X - C (β j)) ^ ν j) {j : ιJ} (hj : j ∈ J)
    (P : L[X]) :
    ((RatFunc.X - RatFunc.C (β j)) ^ ν j *
      (algebraMap L[X] (RatFunc L) P / algebraMap L[X] (RatFunc L) θ₁L)) ∈
        (ratFuncPlaceAt (β j)).integers := by
  classical
  let θ_rem : L[X] := C c * ∏ k ∈ J.erase j, (X - C (β k)) ^ ν k
  have hfac : θ₁L = (X - C (β j)) ^ ν j * θ_rem := by
    rw [hθ₁, ← Finset.mul_prod_erase J _ hj]; ring
  have hrem_ne : θ_rem.eval (β j) ≠ 0 := by
    dsimp only [θ_rem]; rw [eval_mul, eval_C, eval_prod]
    refine mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_)
    rw [eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero (ν k) (sub_ne_zero.mpr
      (hβ hj (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk).symm))
  have hpow0 := pow_ne_zero (ν j) (TauCeti.RatFunc.X_sub_C_ne_zero (β j))
  have hcancel : (RatFunc.X - RatFunc.C (β j)) ^ ν j *
      (algebraMap L[X] (RatFunc L) P / algebraMap L[X] (RatFunc L) θ₁L) =
      algebraMap L[X] (RatFunc L) P / algebraMap L[X] (RatFunc L) θ_rem := by
    conv_lhs => rw [hfac, map_mul, map_pow, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    field_simp
  exact hcancel ▸ div_mem_integers P hrem_ne
end PlaceHelpers

/-! ### Section 2: Abel's Partial-Fraction Proof of the Original Differential Formula -/

section AbelPartialFractionProof
variable {K A L : Type*} [Field K] [CommRing A] [Field L] [IsAlgClosed L]
  [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L]

private theorem sol_eval_props {χ : K[X][Y]} (hχ : χ.Monic) {θ : A[X][Y]} {f₂ F₀ : K[X]}
    (hf₂ : f₂ ≠ 0) (hF₀ : F₀ ≠ 0) {F : A[X]}
    (hfact : abelResultant χ θ = F₀.map (algebraMap K A) * F)
    (hcop : IsCoprime (F.map (algebraMap A L)) (F.map (algebraMap A L)).derivative)
    {x₀ y₀ : L} (htr : Transcendental K x₀) (hχ0 : χ.aevalAeval x₀ y₀ = 0)
    (hθ0 : θ.aevalAeval x₀ y₀ = 0) :
    ((f₂ * F₀).map (algebraMap K L)).eval x₀ ≠ 0 ∧ (F.map (algebraMap A L)).eval x₀ = 0 ∧
      (F.map (algebraMap A L)).derivative.eval x₀ ≠ 0 := by
  have hθ₁x : ((f₂ * F₀).map (algebraMap K L)).eval x₀ ≠ 0 := by
    rw [Polynomial.eval_map_algebraMap]
    exact aeval_ne_zero_of_transcendental htr (mul_ne_zero hf₂ hF₀)
  have hr0 := (aeval_abelResultant_eq_zero_iff hχ θ x₀).mpr ⟨y₀, hχ0, hθ0⟩
  rw [hfact, map_mul, Polynomial.aeval_map_algebraMap, mul_eq_zero] at hr0
  have hFL0 : (F.map (algebraMap A L)).eval x₀ = 0 := by
    rw [Polynomial.eval_map_algebraMap]
    exact hr0.resolve_left (aeval_ne_zero_of_transcendental htr hF₀)
  exact ⟨hθ₁x, hFL0, deriv_eval_ne_zero_of_isCoprime hcop hFL0⟩
private theorem roots_factorization_and_bij {ι : Type*} [DecidableEq L] {χ : K[X][Y]}
    (hχ : χ.Monic) (hn : 1 ≤ χ.natDegree) (hdiscr : χ.discr ≠ 0) {θ : A[X][Y]} {F₀ : K[X]}
    (hF₀ : F₀ ≠ 0) {F : A[X]} (hfact : abelResultant χ θ = F₀.map (algebraMap K A) * F)
    (hF_tr : ∀ x₀ : L, Polynomial.aeval x₀ F = 0 → Transcendental K x₀)
    (hcop : IsCoprime (F.map (algebraMap A L)) (F.map (algebraMap A L)).derivative)
    (I : Finset ι) (x y : ι → L) (hinjI : Set.InjOn (fun i ↦ (x i, y i)) (I : Set ι))
    (hsolI : ∀ i ∈ I, Transcendental K (x i) ∧ χ.aevalAeval (x i) (y i) = 0 ∧
      θ.aevalAeval (x i) (y i) = 0)
    (hfullI : ∀ x₀ y₀ : L, Transcendental K x₀ → χ.aevalAeval x₀ y₀ = 0 →
      θ.aevalAeval x₀ y₀ = 0 → ∃ i ∈ I, x i = x₀ ∧ y i = y₀) :
    F.map (algebraMap A L) ≠ 0 ∧ F.map (algebraMap A L) =
      C (F.map (algebraMap A L)).leadingCoeff *
        ∏ z ∈ (F.map (algebraMap A L)).roots.toFinset, (X - C z) ∧
    (∀ {M : Type*} [AddCommMonoid M] (g : L → M),
      ∑ i ∈ I, g (x i) = ∑ z ∈ (F.map (algebraMap A L)).roots.toFinset, g z) := by
  let FL := F.map (algebraMap A L)
  have hFL_ne : FL ≠ 0 := fun h0 ↦
    not_isCoprime_zero_zero (by dsimp only [FL] at h0; simpa [h0] using hcop)
  have hFL_prod : FL = C FL.leadingCoeff * ∏ z ∈ FL.roots.toFinset, (X - C z) := by
    conv_lhs => rw [(IsAlgClosed.splits FL).eq_prod_roots]
    congr 1; rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, (nodup_roots hcop).dedup]
  refine ⟨hFL_ne, hFL_prod, fun g ↦ Finset.sum_bij (fun i _ ↦ x i) (fun i hi ↦ ?_)
    (fun i₁ hi₁ i₂ hi₂ hx_eq ↦ ?_) (fun x₀ hx₀ ↦ ?_) (fun _ _ ↦ rfl)⟩
  · have hxF := ((aeval_abelResultant_factorization_iff hχ hF₀ hfact hF_tr).2 (x i)).mpr
      ⟨(hsolI i hi).1, y i, (hsolI i hi).2⟩
    exact Multiset.mem_toFinset.mpr ((mem_roots hFL_ne).mpr
      (by dsimp only [FL, IsRoot]; rwa [Polynomial.eval_map_algebraMap]))
  · have hxF := ((aeval_abelResultant_factorization_iff hχ hF₀ hfact hF_tr).2 (x i₁)).mpr
      ⟨(hsolI i₁ hi₁).1, y i₁, (hsolI i₁ hi₁).2⟩
    have huniq := unique_y_of_coprime hχ hn hdiscr hF₀ hfact hF_tr hcop hxF
    exact hinjI hi₁ hi₂ (Prod.ext hx_eq
      (huniq.unique (hsolI i₁ hi₁).2 ⟨hx_eq ▸ (hsolI i₂ hi₂).2.1, hx_eq ▸ (hsolI i₂ hi₂).2.2⟩))
  · have h2 := (mem_roots hFL_ne).mp (Multiset.mem_toFinset.mp hx₀)
    dsimp only [FL, IsRoot] at h2; rw [Polynomial.eval_map_algebraMap] at h2
    obtain ⟨htr, y₀, hyχ, hyθ⟩ :=
      ((aeval_abelResultant_factorization_iff hχ hF₀ hfact hF_tr).2 x₀).mp h2
    obtain ⟨i, hi, hxi, _⟩ := hfullI x₀ y₀ htr hyχ hyθ; exact ⟨i, hi, hxi⟩

/-- **Abel's Rational Sum Reduction**: on transcendental solutions $(x_i, y_i)$ of
$\chi = \theta = 0$, $\sum_{i \in I} f(x_i, y_i) \, D x_i = -\sum_{i \in I} R_D(x_i) /
(\theta_1(x_i) F'(x_i))$ where $\theta_1 = f_2 F_0$. -/
theorem abel_eq_n86 {ι : Type*} (D : Derivation K L L) {χ : K[X][Y]} (hχ : χ.Monic)
    (hn : 1 ≤ χ.natDegree) (hdiscr : χ.discr ≠ 0) {θ : A[X][Y]} (f₁ : K[X][Y]) {f₂ F₀ : K[X]}
    (hf₂ : f₂ ≠ 0) (hF₀ : F₀ ≠ 0) {F : A[X]}
    (hfact : abelResultant χ θ = F₀.map (algebraMap K A) * F)
    (hcop : IsCoprime (F.map (algebraMap A L)) (F.map (algebraMap A L)).derivative) (I : Finset ι)
    (x y : ι → L) (hsolI : ∀ i ∈ I, Transcendental K (x i) ∧ χ.aevalAeval (x i) (y i) = 0 ∧
      θ.aevalAeval (x i) (y i) = 0) :
    ∑ i ∈ I, (f₁.aevalAeval (x i) (y i) /
        (Polynomial.aeval (x i) f₂ * χ.derivative.aevalAeval (x i) (y i))) * D (x i) =
      -∑ i ∈ I, (abelPolyR D χ θ f₁).eval (x i) / (((f₂ * F₀).map (algebraMap K L)).eval (x i) *
        (F.map (algebraMap A L)).derivative.eval (x i)) := by
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hterm := (term_eq_neg_residue_S D hχ hn hdiscr f₁ hf₂ hF₀ hfact hcop
    (hsolI i hi).1 (hsolI i hi).2.1 (hsolI i hi).2.2).2.2.2
  obtain ⟨hθ₁x, hFLx, hF'x⟩ := sol_eval_props hχ hf₂ hF₀ hfact hcop (hsolI i hi).1
    (hsolI i hi).2.1 (hsolI i hi).2.2
  rw [hterm, neg_inj]; let θ₁L := (f₂ * F₀).map (algebraMap K L); let FL := F.map (algebraMap A L)
  have hS_eq : abelRatFuncS D χ θ f₁ f₂ F₀ F =
      algebraMap L[X] (RatFunc L) (abelPolyR D χ θ f₁) / algebraMap L[X] (RatFunc L) (θ₁L * FL) :=
    by rw [abelRatFuncS_def]; dsimp only [θ₁L, FL]; rw [Polynomial.map_mul]
  have hden_der : (θ₁L * FL).derivative.eval (x i) = θ₁L.eval (x i) * FL.derivative.eval (x i) := by
    rw [derivative_mul, eval_add, eval_mul, eval_mul, hFLx, mul_zero, zero_add]
  rw [hS_eq, ratFuncResAt_polynomial_div_of_simple_root _ (by rw [eval_mul, hFLx, mul_zero])
    (hden_der ▸ mul_ne_zero hθ₁x hF'x), hden_der]

/-- **Abel's Quotient-Remainder Splitting**: decomposing $R_D = \theta_1 R_2 + R_3$ splits the sum
into $-\sum_{i \in I} R_2(x_i) / F'(x_i) - \sum_{i \in I} R_3(x_i) / (\theta_1(x_i) F'(x_i))$. -/
theorem abel_eq_n87 {ι : Type*} (D : Derivation K L L) {χ : K[X][Y]} (hχ : χ.Monic)
    (hn : 1 ≤ χ.natDegree) (hdiscr : χ.discr ≠ 0) {θ : A[X][Y]} (f₁ : K[X][Y]) {f₂ F₀ : K[X]}
    (hf₂ : f₂ ≠ 0) (hF₀ : F₀ ≠ 0) {F : A[X]}
    (hfact : abelResultant χ θ = F₀.map (algebraMap K A) * F)
    (hcop : IsCoprime (F.map (algebraMap A L)) (F.map (algebraMap A L)).derivative) {R₂ R₃ : L[X]}
    (hdiv : abelPolyR D χ θ f₁ = (f₂ * F₀).map (algebraMap K L) * R₂ + R₃) (I : Finset ι)
    (x y : ι → L) (hsolI : ∀ i ∈ I, Transcendental K (x i) ∧ χ.aevalAeval (x i) (y i) = 0 ∧
      θ.aevalAeval (x i) (y i) = 0) :
    ∑ i ∈ I, (f₁.aevalAeval (x i) (y i) /
        (Polynomial.aeval (x i) f₂ * χ.derivative.aevalAeval (x i) (y i))) * D (x i) =
      -(∑ i ∈ I, R₂.eval (x i) / (F.map (algebraMap A L)).derivative.eval (x i)) -
        ∑ i ∈ I, R₃.eval (x i) / (((f₂ * F₀).map (algebraMap K L)).eval (x i) *
          (F.map (algebraMap A L)).derivative.eval (x i)) := by
  rw [abel_eq_n86 D hχ hn hdiscr f₁ hf₂ hF₀ hfact hcop I x y hsolI, ← neg_add',
    ← Finset.sum_add_distrib, neg_inj]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨hθ₁x, _, hF'x⟩ := sol_eval_props hχ hf₂ hF₀ hfact hcop (hsolI i hi).1
    (hsolI i hi).2.1 (hsolI i hi).2.2
  rw [hdiv, eval_add, eval_mul]; field_simp

/-- **Abel's Quotient Sum Identity**: when $1 \le \deg(F)$ and $\deg(R_3) < \deg(\theta_1)$,
$\sum_{i \in I} R_2(x_i) / F'(x_i) = \Pi(R_2 / F) = \Pi(S_D)$. -/
theorem abel_eq_n88 {ι : Type*} (D : Derivation K L L) {χ : K[X][Y]} (hχ : χ.Monic)
    (hn : 1 ≤ χ.natDegree) (hdiscr : χ.discr ≠ 0) {θ : A[X][Y]} (f₁ : K[X][Y]) {f₂ F₀ : K[X]}
    (hf₂ : f₂ ≠ 0) (hF₀ : F₀ ≠ 0) {F : A[X]}
    (hfact : abelResultant χ θ = F₀.map (algebraMap K A) * F)
    (hF_tr : ∀ x₀ : L, Polynomial.aeval x₀ F = 0 → Transcendental K x₀)
    (hcop : IsCoprime (F.map (algebraMap A L)) (F.map (algebraMap A L)).derivative)
    (hmF : 1 ≤ (F.map (algebraMap A L)).natDegree) {R₂ R₃ : L[X]}
    (hdiv : abelPolyR D χ θ f₁ = (f₂ * F₀).map (algebraMap K L) * R₂ + R₃)
    (hdeg : R₃.degree < ((f₂ * F₀).map (algebraMap K L)).degree) (I : Finset ι) (x y : ι → L)
    (hinjI : Set.InjOn (fun i ↦ (x i, y i)) (I : Set ι))
    (hsolI : ∀ i ∈ I, Transcendental K (x i) ∧ χ.aevalAeval (x i) (y i) = 0 ∧
      θ.aevalAeval (x i) (y i) = 0)
    (hfullI : ∀ x₀ y₀ : L, Transcendental K x₀ → χ.aevalAeval x₀ y₀ = 0 →
      θ.aevalAeval x₀ y₀ = 0 → ∃ i ∈ I, x i = x₀ ∧ y i = y₀) :
    let FL := F.map (algebraMap A L)
    (∑ i ∈ I, R₂.eval (x i) / FL.derivative.eval (x i) =
      ratFuncPi (algebraMap L[X] (RatFunc L) R₂ / algebraMap L[X] (RatFunc L) FL)) ∧
    (ratFuncPi (algebraMap L[X] (RatFunc L) R₂ / algebraMap L[X] (RatFunc L) FL) =
      ratFuncPi (abelRatFuncS D χ θ f₁ f₂ F₀ F)) := by
  classical
  intro FL; obtain ⟨hFL_ne, hFL_prod, hbij⟩ :=
    roots_factorization_and_bij hχ hn hdiscr hF₀ hfact hF_tr hcop I x y hinjI hsolI hfullI
  refine ⟨by
    rw [hbij (fun z ↦ R₂.eval z / FL.derivative.eval z)]
    exact abel_lemma_one hFL_ne hFL_prod R₂, ?_⟩
  let θ₁L := (f₂ * F₀).map (algebraMap K L)
  have hθ₁_ne : θ₁L ≠ 0 := Polynomial.map_ne_zero (mul_ne_zero hf₂ hF₀)
  have hS_decomp : abelRatFuncS D χ θ f₁ f₂ F₀ F =
      algebraMap L[X] (RatFunc L) R₂ / algebraMap L[X] (RatFunc L) FL +
        algebraMap L[X] (RatFunc L) R₃ / algebraMap L[X] (RatFunc L) (θ₁L * FL) := by
    rw [abelRatFuncS_def, hdiv, show f₂.map (algebraMap K L) * F₀.map (algebraMap K L) = θ₁L from
      (Polynomial.map_mul _).symm, show F.map (algebraMap A L) = FL from rfl]
    have hθ₁_rf := RatFunc.algebraMap_ne_zero hθ₁_ne
    have hFL_rf := RatFunc.algebraMap_ne_zero hFL_ne
    dsimp only [θ₁L, FL] at hθ₁_rf hFL_rf ⊢; rw [map_add, map_mul, map_mul]; field_simp
  have hpi_R₃ : ratFuncPi (algebraMap L[X] (RatFunc L) R₃ /
      algebraMap L[X] (RatFunc L) (θ₁L * FL)) = 0 := by
    rcases eq_or_ne R₃ 0 with rfl | hR₃_ne; · simp [ratFuncPi_zero]
    refine ratFuncPi_div_eq_zero ?_
    rw [degree_eq_natDegree hR₃_ne, degree_eq_natDegree hθ₁_ne, Nat.cast_lt] at hdeg
    rw [degree_eq_natDegree hR₃_ne, degree_eq_natDegree (mul_ne_zero hθ₁_ne hFL_ne),
      natDegree_mul hθ₁_ne hFL_ne]; change 1 ≤ FL.natDegree at hmF
    exact_mod_cast (by omega : R₃.natDegree + 2 ≤ θ₁L.natDegree + FL.natDegree)
  rw [hS_decomp, ratFuncPi_add, hpi_R₃, add_zero]

/-- **Abel's Reciprocal Partial-Fraction Identity**: for $1 \le \deg(F)$, $1 / F$ expands over
$(x_i)_{i \in I}$ both pointwise at non-roots $\beta \in L$ and in `RatFunc L`. -/
theorem abel_eq_n89 {ι : Type*} {χ : K[X][Y]} (hχ : χ.Monic) (hn : 1 ≤ χ.natDegree)
    (hdiscr : χ.discr ≠ 0) {θ : A[X][Y]} {F₀ : K[X]} (hF₀ : F₀ ≠ 0) {F : A[X]}
    (hfact : abelResultant χ θ = F₀.map (algebraMap K A) * F)
    (hF_tr : ∀ x₀ : L, Polynomial.aeval x₀ F = 0 → Transcendental K x₀)
    (hcop : IsCoprime (F.map (algebraMap A L)) (F.map (algebraMap A L)).derivative)
    (hmF : 1 ≤ (F.map (algebraMap A L)).natDegree) (I : Finset ι) (x y : ι → L)
    (hinjI : Set.InjOn (fun i ↦ (x i, y i)) (I : Set ι))
    (hsolI : ∀ i ∈ I, Transcendental K (x i) ∧ χ.aevalAeval (x i) (y i) = 0 ∧
      θ.aevalAeval (x i) (y i) = 0)
    (hfullI : ∀ x₀ y₀ : L, Transcendental K x₀ → χ.aevalAeval x₀ y₀ = 0 →
      θ.aevalAeval x₀ y₀ = 0 → ∃ i ∈ I, x i = x₀ ∧ y i = y₀) :
    let FL := F.map (algebraMap A L)
    (∀ β : L, FL.eval β ≠ 0 →
      1 / FL.eval β = -∑ i ∈ I, 1 / ((x i - β) * FL.derivative.eval (x i))) ∧
    ((1 : RatFunc L) / algebraMap L[X] (RatFunc L) FL =
      -∑ i ∈ I, (1 : RatFunc L) /
        ((RatFunc.C (x i) - RatFunc.X) * RatFunc.C (FL.derivative.eval (x i)))) := by
  classical
  intro FL; obtain ⟨hFL_ne, hFL_prod, hbij⟩ :=
    roots_factorization_and_bij hχ hn hdiscr hF₀ hfact hF_tr hcop I x y hinjI hsolI hfullI
  refine ⟨fun β hβ ↦ ?_, ?_⟩
  · have hβ_notMem : β ∉ FL.roots.toFinset := fun hmem ↦
      hβ ((mem_roots hFL_ne).mp (Multiset.mem_toFinset.mp hmem))
    rw [simple_root_partial_fractions hmF hFL_prod hβ_notMem, ← Finset.sum_neg_distrib,
      hbij (fun z ↦ -(1 / ((z - β) * FL.derivative.eval z)))]
    exact Finset.sum_congr rfl fun z _ ↦ by
      have hsub : (z - β) * FL.derivative.eval z = -((β - z) * FL.derivative.eval z) := by ring
      dsimp only [FL] at hsub ⊢; rw [hsub, div_neg, neg_neg]
  · rw [simple_root_partial_fractions_ratFunc hmF hFL_prod, ← Finset.sum_neg_distrib,
      hbij (fun z ↦ -((1 : RatFunc L) /
        ((RatFunc.C z - RatFunc.X) * RatFunc.C (FL.derivative.eval z))))]
    exact Finset.sum_congr rfl fun z _ ↦ by
      have hsub : (RatFunc.C z - RatFunc.X) * RatFunc.C (FL.derivative.eval z) =
          -((RatFunc.X - RatFunc.C z) * RatFunc.C (FL.derivative.eval z)) := by ring
      dsimp only [FL] at hsub ⊢; rw [hsub, div_neg, neg_neg]

omit [IsAlgClosed L] [Algebra K A] [IsScalarTower K A L] in
private theorem eval_FL_beta_ne_zero {ιJ : Type*} {f₂ F₀ : K[X]} (hf₂ : f₂ ≠ 0) (hF₀ : F₀ ≠ 0)
    {F : A[X]} (hF_tr : ∀ x₀ : L, Polynomial.aeval x₀ F = 0 → Transcendental K x₀)
    {J : Finset ιJ} {c : L} {β : ιJ → L} {ν : ιJ → ℕ} (hν : ∀ j ∈ J, 1 ≤ ν j)
    (hθ₁ : (f₂ * F₀).map (algebraMap K L) = C c * ∏ j ∈ J, (X - C (β j)) ^ ν j) {j : ιJ}
    (hj : j ∈ J) :
    ((f₂ * F₀).map (algebraMap K L)).eval (β j) = 0 ∧ (F.map (algebraMap A L)).eval (β j) ≠ 0 := by
  have h0p : (0 : L) ^ ν j = 0 := zero_pow (by have := hν j hj; omega)
  have hβ_θ₁ : ((f₂ * F₀).map (algebraMap K L)).eval (β j) = 0 := by
    rw [hθ₁, eval_mul, eval_C, eval_prod]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hj (by simp [h0p]))
  refine ⟨hβ_θ₁, fun h0 ↦ ?_⟩
  rw [Polynomial.eval_map_algebraMap] at h0 hβ_θ₁
  exact aeval_ne_zero_of_transcendental (hF_tr (β j) h0) (mul_ne_zero hf₂ hF₀) hβ_θ₁
omit [IsAlgClosed L] [IsScalarTower K A L] in
private theorem pow_mul_S_mem_integers {ιJ : Type*} (D : Derivation K L L) (χ : K[X][Y])
    (θ : A[X][Y]) (f₁ : K[X][Y]) {f₂ F₀ : K[X]} {F : A[X]} {J : Finset ιJ} {c : L} (hc : c ≠ 0)
    {β : ιJ → L} (hβ : Set.Pairwise (J : Set ιJ) (fun j₁ j₂ ↦ β j₁ ≠ β j₂)) {ν : ιJ → ℕ}
    (hθ₁ : (f₂ * F₀).map (algebraMap K L) = C c * ∏ j ∈ J, (X - C (β j)) ^ ν j) {j : ιJ}
    (hj : j ∈ J) (hFL_β : (F.map (algebraMap A L)).eval (β j) ≠ 0) :
    ((RatFunc.X - RatFunc.C (β j)) ^ ν j * abelRatFuncS D χ θ f₁ f₂ F₀ F) ∈
      (ratFuncPlaceAt (β j)).integers := by
  let θ₁L := (f₂ * F₀).map (algebraMap K L); let FL := F.map (algebraMap A L)
  rw [show (RatFunc.X - RatFunc.C (β j)) ^ ν j * abelRatFuncS D χ θ f₁ f₂ F₀ F =
    ((RatFunc.X - RatFunc.C (β j)) ^ ν j *
      (algebraMap L[X] (RatFunc L) (abelPolyR D χ θ f₁) / algebraMap L[X] (RatFunc L) θ₁L)) *
        (1 / algebraMap L[X] (RatFunc L) FL) by
    rw [abelRatFuncS_def, show f₂.map (algebraMap K L) * F₀.map (algebraMap K L) = θ₁L from
      (Polynomial.map_mul _).symm, show F.map (algebraMap A L) = FL from rfl, map_mul]; ring]
  exact Subring.mul_mem _ (pow_mul_div_mem_integers hc hβ hθ₁ hj _) (one_div_mem_integers hFL_β)

/-- **Abel's Remainder Sum Identity**: applying `abel_lemma_two`, exchanging summations over $I$
and $J$, invoking `abel_eq_n89`, and restoring $R_D = \theta_1 R_2 + R_3$ rewrites
$\sum_{i \in I} R_3(x_i) / (\theta_1(x_i) F'(x_i))$ in iterated-derivative form. -/
theorem abel_eq_n88a [CharZero L] {ι ιJ : Type*} (D : Derivation K L L) {χ : K[X][Y]}
    (hχ : χ.Monic) (hn : 1 ≤ χ.natDegree) (hdiscr : χ.discr ≠ 0) {θ : A[X][Y]} (f₁ : K[X][Y])
    {f₂ F₀ : K[X]} (hf₂ : f₂ ≠ 0) (hF₀ : F₀ ≠ 0) {F : A[X]}
    (hfact : abelResultant χ θ = F₀.map (algebraMap K A) * F)
    (hF_tr : ∀ x₀ : L, Polynomial.aeval x₀ F = 0 → Transcendental K x₀)
    (hcop : IsCoprime (F.map (algebraMap A L)) (F.map (algebraMap A L)).derivative)
    (hmF : 1 ≤ (F.map (algebraMap A L)).natDegree) {R₂ R₃ : L[X]}
    (hdiv : abelPolyR D χ θ f₁ = (f₂ * F₀).map (algebraMap K L) * R₂ + R₃)
    (hdeg : R₃.degree < ((f₂ * F₀).map (algebraMap K L)).degree) (J : Finset ιJ) {c : L}
    (hc : c ≠ 0) (β : ιJ → L) (hβ : Set.Pairwise (J : Set ιJ) (fun j₁ j₂ ↦ β j₁ ≠ β j₂))
    (ν : ιJ → ℕ) (hν : ∀ j ∈ J, 1 ≤ ν j)
    (hθ₁ : (f₂ * F₀).map (algebraMap K L) = C c * ∏ j ∈ J, (X - C (β j)) ^ ν j) (I : Finset ι)
    (x y : ι → L) (hinjI : Set.InjOn (fun i ↦ (x i, y i)) (I : Set ι))
    (hsolI : ∀ i ∈ I, Transcendental K (x i) ∧ χ.aevalAeval (x i) (y i) = 0 ∧
      θ.aevalAeval (x i) (y i) = 0)
    (hfullI : ∀ x₀ y₀ : L, Transcendental K x₀ → χ.aevalAeval x₀ y₀ = 0 →
      θ.aevalAeval x₀ y₀ = 0 → ∃ i ∈ I, x i = x₀ ∧ y i = y₀) :
    ∑ i ∈ I, R₃.eval (x i) / (((f₂ * F₀).map (algebraMap K L)).eval (x i) *
        (F.map (algebraMap A L)).derivative.eval (x i)) =
      -∑ j ∈ J, (((ν j - 1).factorial : L)⁻¹) * ratFuncEvalAt (β j) ((ratFuncDeriv^[ν j - 1])
        ((RatFunc.X - RatFunc.C (β j)) ^ ν j * abelRatFuncS D χ θ f₁ f₂ F₀ F)) := by
  classical
  let ιL := algebraMap L[X] (RatFunc L)
  let θ₁L := (f₂ * F₀).map (algebraMap K L); let FL := F.map (algebraMap A L)
  have hθ₁_ne : θ₁L ≠ 0 := Polynomial.map_ne_zero (mul_ne_zero hf₂ hF₀)
  have hFL_ne : FL ≠ 0 := by rintro h0; simp [FL, h0] at hmF
  have hβ_eval := fun j (hj : j ∈ J) ↦ eval_FL_beta_ne_zero hf₂ hF₀ hF_tr hν hθ₁ hj
  have hrem_mem := fun (j : ιJ) (hj : j ∈ J) ↦ pow_mul_div_mem_integers hc hβ hθ₁ hj R₃
  let q_fn : ι → RatFunc L := fun i ↦
    1 / ((RatFunc.C (x i) - RatFunc.X) * RatFunc.C (FL.derivative.eval (x i)))
  have hstep1 : ∑ i ∈ I, R₃.eval (x i) / (θ₁L.eval (x i) * FL.derivative.eval (x i)) =
      ∑ i ∈ I, ∑ j ∈ J, (((ν j - 1).factorial : L)⁻¹) * ratFuncEvalAt (β j)
        ((ratFuncDeriv^[ν j - 1]) (((RatFunc.X - RatFunc.C (β j)) ^ ν j * (ιL R₃ / ιL θ₁L)) *
          q_fn i)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hθ₁x, _, _⟩ := sol_eval_props hχ hf₂ hF₀ hfact hcop (hsolI i hi).1
      (hsolI i hi).2.1 (hsolI i hi).2.2
    rw [← div_div, (abel_lemma_two hc hβ hν hθ₁ hdeg hθ₁x).2, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hxi_ne : x i ≠ β j := fun h ↦ hθ₁x (h ▸ (hβ_eval j hj).1)
    have hscale : ((RatFunc.X - RatFunc.C (β j)) ^ ν j * (ιL R₃ / ιL θ₁L)) * q_fn i =
        RatFunc.C (FL.derivative.eval (x i))⁻¹ * ((RatFunc.X - RatFunc.C (β j)) ^ ν j *
          (ιL R₃ / ((RatFunc.C (x i) - RatFunc.X) * ιL θ₁L))) := by
      dsimp only [q_fn]; rw [map_inv₀]; simp only [div_eq_mul_inv, mul_inv]; ring
    have hinter_mem : (ratFuncDeriv^[ν j - 1]) ((RatFunc.X - RatFunc.C (β j)) ^ ν j *
        (ιL R₃ / ((RatFunc.C (x i) - RatFunc.X) * ιL θ₁L))) ∈ (ratFuncPlaceAt (β j)).integers :=
      iterated_ratFuncDeriv_mem_integers _ (by
        rw [show (RatFunc.X - RatFunc.C (β j)) ^ ν j * (ιL R₃ /
            ((RatFunc.C (x i) - RatFunc.X) * ιL θ₁L)) = ((RatFunc.X - RatFunc.C (β j)) ^ ν j *
              (ιL R₃ / ιL θ₁L)) * (1 / ιL (C (x i) - X)) by
          dsimp only [ιL]; rw [map_sub, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
          simp only [div_eq_mul_inv, mul_inv]; ring]
        exact Subring.mul_mem _ (hrem_mem j hj)
          (one_div_mem_integers (by rw [eval_sub, eval_C, eval_X]; exact sub_ne_zero.mpr hxi_ne)))
    rw [hscale, iterated_ratFuncDeriv_C_mul, ratFuncEvalAt_C_mul_of_mem_integers _ hinter_mem]; ring
  rw [hstep1, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← Finset.mul_sum]
  let p_j : RatFunc L := (RatFunc.X - RatFunc.C (β j)) ^ ν j * (ιL R₃ / ιL θ₁L)
  have hqi_mem : ∀ i ∈ I, q_fn i ∈ (ratFuncPlaceAt (β j)).integers := fun i hi ↦ by
    obtain ⟨hθ₁x, _, hF'x⟩ := sol_eval_props hχ hf₂ hF₀ hfact hcop (hsolI i hi).1
      (hsolI i hi).2.1 (hsolI i hi).2.2
    rw [show q_fn i = 1 / ιL ((C (x i) - X) * C (FL.derivative.eval (x i))) by simp [q_fn, ιL]]
    exact one_div_mem_integers (by
      rw [eval_mul, eval_sub, eval_C, eval_X, eval_C]
      exact mul_ne_zero (sub_ne_zero.mpr fun h ↦ hθ₁x (h ▸ (hβ_eval j hj).1)) hF'x)
  change (((ν j - 1).factorial : L)⁻¹) *
      ∑ i ∈ I, ratFuncEvalAt (β j) ((ratFuncDeriv^[ν j - 1]) (p_j * q_fn i)) = _
  rw [← ratFuncEvalAt_sum_of_mem_integers (β j) I _ (fun i hi ↦
      iterated_ratFuncDeriv_mem_integers _ (Subring.mul_mem _ (hrem_mem j hj) (hqi_mem i hi))),
    ← iterated_ratFuncDeriv_sum, ← Finset.mul_sum]
  have hpf := (abel_eq_n89 hχ hn hdiscr hF₀ hfact hF_tr hcop hmF I x y hinjI hsolI hfullI).2
  have hq_sum : ∑ i ∈ I, q_fn i = -((1 : RatFunc L) / ιL FL) := by
    dsimp only [q_fn, FL, ιL] at hpf ⊢; rw [hpf, neg_neg]
  have hpR₃ : p_j * (-((1 : RatFunc L) / ιL FL)) =
      -((RatFunc.X - RatFunc.C (β j)) ^ ν j * (ιL R₃ / ιL (θ₁L * FL))) := by
    dsimp only [p_j, ιL]; rw [map_mul]; ring
  have hg₃_mem : ((RatFunc.X - RatFunc.C (β j)) ^ ν j * (ιL R₃ / ιL (θ₁L * FL))) ∈
      (ratFuncPlaceAt (β j)).integers := by
    rw [show (RatFunc.X - RatFunc.C (β j)) ^ ν j * (ιL R₃ / ιL (θ₁L * FL)) = p_j * (1 / ιL FL) by
      dsimp only [p_j, ιL]; rw [map_mul]; ring]
    exact Subring.mul_mem _ (hrem_mem j hj) (one_div_mem_integers (hβ_eval j hj).2)
  rw [hq_sum, hpR₃, iterated_ratFuncDeriv_neg,
    ratFuncEvalAt_neg_of_mem_integers (iterated_ratFuncDeriv_mem_integers _ hg₃_mem), mul_neg,
    neg_inj]
  have hS_decomp : (RatFunc.X - RatFunc.C (β j)) ^ ν j * abelRatFuncS D χ θ f₁ f₂ F₀ F =
      (RatFunc.X - RatFunc.C (β j)) ^ ν j * (ιL R₂ / ιL FL) +
        (RatFunc.X - RatFunc.C (β j)) ^ ν j * (ιL R₃ / ιL (θ₁L * FL)) := by
    dsimp only [ιL]; rw [abelRatFuncS_def, hdiv,
      show f₂.map (algebraMap K L) * F₀.map (algebraMap K L) = θ₁L from (Polynomial.map_mul _).symm,
      show F.map (algebraMap A L) = FL from rfl]
    have hθ₁_rf := RatFunc.algebraMap_ne_zero hθ₁_ne
    have hFL_rf := RatFunc.algebraMap_ne_zero hFL_ne
    dsimp only [θ₁L, FL] at hθ₁_rf hFL_rf ⊢; rw [map_add, map_mul, map_mul]; field_simp
  have hg₂_reg : (ιL R₂ / ιL FL) ∈ (ratFuncPlaceAt (β j)).integers :=
    div_mem_integers R₂ (hβ_eval j hj).2
  have hg₂_pow : ((RatFunc.X - RatFunc.C (β j)) ^ ν j * (ιL R₂ / ιL FL)) ∈
      (ratFuncPlaceAt (β j)).integers := by
    rw [show (RatFunc.X - RatFunc.C (β j)) ^ ν j = ιL ((X - C (β j)) ^ ν j) / ιL 1 by simp [ιL]]
    exact Subring.mul_mem _ (div_mem_integers _ (by simp)) hg₂_reg
  have hg₂_zero : (((ν j - 1).factorial : L)⁻¹) * ratFuncEvalAt (β j) ((ratFuncDeriv^[ν j - 1])
      ((RatFunc.X - RatFunc.C (β j)) ^ ν j * (ιL R₂ / ιL FL))) = 0 :=
    (ratFuncResAt_eq_iteratedDeriv (hν j hj) hg₂_pow).symm.trans
      (ratFuncResAt_eq_zero_of_mem_integers hg₂_reg)
  rw [hS_decomp, iterated_ratFuncDeriv_add,
    ratFuncEvalAt_add_of_mem_integers (iterated_ratFuncDeriv_mem_integers _ hg₂_pow)
      (iterated_ratFuncDeriv_mem_integers _ hg₃_mem), mul_add, hg₂_zero, zero_add]

/-- **Abel's Original Iterated-Derivative Differential Formula**: given $(f_2 F_0)(x) =
c \prod_{j \in J} (x - \beta_j)^{\nu_j}$ in characteristic zero, $\sum_{i \in I} f(x_i, y_i) \,
D x_i = \sum_{j \in J} \frac{1}{(\nu_j - 1)!} (D_X^{\nu_j - 1}((X - \beta_j)^{\nu_j} S_D))(\beta_j)
- \Pi(S_D)$. -/
theorem abel_original_formula_dv [CharZero L] {ι ιJ : Type*} (D : Derivation K L L) {χ : K[X][Y]}
    (hχ : χ.Monic) (hn : 1 ≤ χ.natDegree) (hdiscr : χ.discr ≠ 0) {θ : A[X][Y]} (f₁ : K[X][Y])
    {f₂ F₀ : K[X]} (hf₂ : f₂ ≠ 0) (hF₀ : F₀ ≠ 0) {F : A[X]}
    (hfact : abelResultant χ θ = F₀.map (algebraMap K A) * F)
    (hF_tr : ∀ x₀ : L, Polynomial.aeval x₀ F = 0 → Transcendental K x₀)
    (hcop : IsCoprime (F.map (algebraMap A L)) (F.map (algebraMap A L)).derivative) (J : Finset ιJ)
    {c : L} (hc : c ≠ 0) (β : ιJ → L) (hβ : Set.Pairwise (J : Set ιJ) (fun j₁ j₂ ↦ β j₁ ≠ β j₂))
    (ν : ιJ → ℕ) (hν : ∀ j ∈ J, 1 ≤ ν j)
    (hθ₁ : (f₂ * F₀).map (algebraMap K L) = C c * ∏ j ∈ J, (X - C (β j)) ^ ν j) (I : Finset ι)
    (x y : ι → L) (hinjI : Set.InjOn (fun i ↦ (x i, y i)) (I : Set ι))
    (hsolI : ∀ i ∈ I, Transcendental K (x i) ∧ χ.aevalAeval (x i) (y i) = 0 ∧
      θ.aevalAeval (x i) (y i) = 0)
    (hfullI : ∀ x₀ y₀ : L, Transcendental K x₀ → χ.aevalAeval x₀ y₀ = 0 →
      θ.aevalAeval x₀ y₀ = 0 → ∃ i ∈ I, x i = x₀ ∧ y i = y₀) :
    ∑ i ∈ I, (f₁.aevalAeval (x i) (y i) /
        (Polynomial.aeval (x i) f₂ * χ.derivative.aevalAeval (x i) (y i))) * D (x i) =
      (∑ j ∈ J, (((ν j - 1).factorial : L)⁻¹) * ratFuncEvalAt (β j) ((ratFuncDeriv^[ν j - 1])
        ((RatFunc.X - RatFunc.C (β j)) ^ ν j * abelRatFuncS D χ θ f₁ f₂ F₀ F))) -
      ratFuncPi (abelRatFuncS D χ θ f₁ f₂ F₀ F) := by
  classical
  let FL := F.map (algebraMap A L); let θ₁L := (f₂ * F₀).map (algebraMap K L)
  have hθ₁_ne : θ₁L ≠ 0 := Polynomial.map_ne_zero (mul_ne_zero hf₂ hF₀)
  by_cases hmF : 1 ≤ FL.natDegree
  · let R := abelPolyR D χ θ f₁
    have hdiv : R = θ₁L * (R / θ₁L) + R % θ₁L := (EuclideanDomain.div_add_mod R θ₁L).symm
    have hdeg : (R % θ₁L).degree < θ₁L.degree := Polynomial.degree_mod_lt R hθ₁_ne
    obtain ⟨hn88_1, hn88_2⟩ := abel_eq_n88 D hχ hn hdiscr f₁ hf₂ hF₀ hfact hF_tr hcop hmF hdiv
      hdeg I x y hinjI hsolI hfullI
    rw [abel_eq_n87 D hχ hn hdiscr f₁ hf₂ hF₀ hfact hcop hdiv I x y hsolI, hn88_1, hn88_2,
      abel_eq_n88a D hχ hn hdiscr f₁ hf₂ hF₀ hfact hF_tr hcop hmF hdiv hdeg J hc β hβ ν hν hθ₁
        I x y hinjI hsolI hfullI]; ring
  · rw [abel_formula_dv D hχ hn hdiscr f₁ hf₂ hF₀ hfact hF_tr hcop I x y hinjI hsolI hfullI]
    congr 1
    have hroots_eq : θ₁L.roots.toFinset = J.image β := by
      ext z; simp only [Multiset.mem_toFinset, mem_roots hθ₁_ne, IsRoot.def, Finset.mem_image]
      refine ⟨fun hz ↦ ?_, fun ⟨j, hj, hzj⟩ ↦
        hzj ▸ (eval_FL_beta_ne_zero hf₂ hF₀ hF_tr hν hθ₁ hj).1⟩
      dsimp only [θ₁L] at hz; rw [hθ₁, eval_mul, eval_C, eval_prod, mul_eq_zero] at hz
      obtain ⟨j, hj, hj0⟩ := Finset.prod_eq_zero_iff.mp (hz.resolve_left hc)
      rw [eval_pow, eval_sub, eval_X, eval_C, pow_eq_zero_iff', sub_eq_zero] at hj0
      exact ⟨j, hj, hj0.1.symm⟩
    have hinjβ : Set.InjOn β (J : Set ιJ) := fun _ hi _ hj hij ↦
      by_contra fun hne ↦ hβ hi hj hne hij
    change (∑ z ∈ θ₁L.roots.toFinset, _) = _; rw [hroots_eq, Finset.sum_image hinjβ]
    exact Finset.sum_congr rfl fun j hj ↦ ratFuncResAt_eq_iteratedDeriv (hν j hj)
      (pow_mul_S_mem_integers D χ θ f₁ hc hβ hθ₁ hj
        (eval_FL_beta_ne_zero hf₂ hF₀ hF_tr hν hθ₁ hj).2)

/-- Canonical `roots.toFinset` specialization of `abel_original_formula_dv` using
`Polynomial.rootMultiplicity` at each root $\beta$ of $f_2 F_0$. -/
theorem abel_original_formula_dv_roots [CharZero L] [DecidableEq L] {ι : Type*}
    (D : Derivation K L L) {χ : K[X][Y]} (hχ : χ.Monic) (hn : 1 ≤ χ.natDegree)
    (hdiscr : χ.discr ≠ 0) {θ : A[X][Y]} (f₁ : K[X][Y]) {f₂ F₀ : K[X]} (hf₂ : f₂ ≠ 0)
    (hF₀ : F₀ ≠ 0) {F : A[X]} (hfact : abelResultant χ θ = F₀.map (algebraMap K A) * F)
    (hF_tr : ∀ x₀ : L, Polynomial.aeval x₀ F = 0 → Transcendental K x₀)
    (hcop : IsCoprime (F.map (algebraMap A L)) (F.map (algebraMap A L)).derivative) (I : Finset ι)
    (x y : ι → L) (hinjI : Set.InjOn (fun i ↦ (x i, y i)) (I : Set ι))
    (hsolI : ∀ i ∈ I, Transcendental K (x i) ∧ χ.aevalAeval (x i) (y i) = 0 ∧
      θ.aevalAeval (x i) (y i) = 0)
    (hfullI : ∀ x₀ y₀ : L, Transcendental K x₀ → χ.aevalAeval x₀ y₀ = 0 →
      θ.aevalAeval x₀ y₀ = 0 → ∃ i ∈ I, x i = x₀ ∧ y i = y₀) :
    let θ₁L := (f₂ * F₀).map (algebraMap K L)
    ∑ i ∈ I, (f₁.aevalAeval (x i) (y i) /
        (Polynomial.aeval (x i) f₂ * χ.derivative.aevalAeval (x i) (y i))) * D (x i) =
      (∑ β ∈ θ₁L.roots.toFinset, (((θ₁L.rootMultiplicity β - 1).factorial : L)⁻¹) *
        ratFuncEvalAt β ((ratFuncDeriv^[θ₁L.rootMultiplicity β - 1])
          ((RatFunc.X - RatFunc.C β) ^ θ₁L.rootMultiplicity β *
            abelRatFuncS D χ θ f₁ f₂ F₀ F))) -
      ratFuncPi (abelRatFuncS D χ θ f₁ f₂ F₀ F) := by
  intro θ₁L; have hθ₁_ne : θ₁L ≠ 0 := Polynomial.map_ne_zero (mul_ne_zero hf₂ hF₀)
  have hθ₁_fac : θ₁L = C θ₁L.leadingCoeff *
      ∏ β ∈ θ₁L.roots.toFinset, (X - C β) ^ θ₁L.rootMultiplicity β := by
    conv_lhs => rw [(IsAlgClosed.splits θ₁L).eq_prod_roots]
    rw [Polynomial.prod_multiset_root_eq_finset_root]
  have hν_pos : ∀ β ∈ θ₁L.roots.toFinset, 1 ≤ θ₁L.rootMultiplicity β := fun β hβ ↦
    Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hθ₁_ne).mpr
      ((mem_roots hθ₁_ne).mp (Multiset.mem_toFinset.mp hβ)))
  exact abel_original_formula_dv D hχ hn hdiscr f₁ hf₂ hF₀ hfact hF_tr hcop θ₁L.roots.toFinset
    (leadingCoeff_ne_zero.mpr hθ₁_ne) id (fun _ _ _ _ h ↦ h) θ₁L.rootMultiplicity hν_pos hθ₁_fac
    I x y hinjI hsolI hfullI

/-! ### Section 3: Sylow's Correction, Remark on Abel's Derivative Slip, and Figure A.2 -/

/-- Sylow's corrected quotient polynomial $\theta_1^{(\nu)}(X) = \nu! \, (\theta_1 /_m
(X - \beta)^\nu)$ when $(X - \beta)^\nu \mid \theta_1$. -/
def sylowTheta1 {R : Type*} [CommRing R] (θ₁ : R[X]) (β : R) (ν : ℕ) : R[X] :=
  C (ν.factorial : R) * (θ₁ /ₘ (X - C β) ^ ν)
/-- Explicit formula for `sylowTheta1`. -/
theorem sylowTheta1_def {R : Type*} [CommRing R] (θ₁ : R[X]) (β : R) (ν : ℕ) :
    sylowTheta1 θ₁ β ν = C (ν.factorial : R) * (θ₁ /ₘ (X - C β) ^ ν) := (rfl)
/-- Division identity $(X - \beta)^\nu \cdot \theta_1^{(\nu)}(X) = \nu! \, \theta_1(X)$ when
$(X - \beta)^\nu \mid \theta_1$. -/
theorem mul_sylowTheta1_of_dvd {R : Type*} [CommRing R] {θ₁ : R[X]} {β : R} {ν : ℕ}
    (hdvd : (X - C β) ^ ν ∣ θ₁) :
    (X - C β) ^ ν * sylowTheta1 θ₁ β ν = C (ν.factorial : R) * θ₁ := by
  have hm : ((X - C β) ^ ν).Monic := (monic_X_sub_C β).pow ν
  have hmod : θ₁ %ₘ (X - C β) ^ ν = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hm).mpr hdvd
  have hdiv : (X - C β) ^ ν * (θ₁ /ₘ (X - C β) ^ ν) = θ₁ := by
    have h := Polynomial.modByMonic_add_div θ₁ ((X - C β) ^ ν); rwa [hmod, zero_add] at h
  rw [sylowTheta1_def, mul_left_comm, hdiv]
private theorem eval_ratFuncDeriv_div_at {M : Type*} [Field M] {β : M} (P : M[X]) {Q : M[X]}
    (hQ : Q.eval β ≠ 0) :
    ratFuncEvalAt β (ratFuncDeriv (algebraMap M[X] (RatFunc M) P /
      algebraMap M[X] (RatFunc M) Q)) =
      (P.derivative.eval β * Q.eval β - P.eval β * Q.derivative.eval β) / Q.eval β ^ 2 := by
  rw [ratFuncDeriv_div, ratFuncDeriv_algebraMap_polynomial, ratFuncDeriv_algebraMap_polynomial,
    ← map_mul, ← map_mul, ← map_sub, ← map_pow,
    ratFuncEvalAt_div _ (by rw [eval_pow]; exact pow_ne_zero 2 hQ)]; simp
private theorem res_inv_X_sq_mul_X_sub_one {M : Type*} [Field M] [CharZero M] :
    ratFuncResAt (0 : M) (1 / algebraMap M[X] (RatFunc M) (X ^ 2 * (X - 1))) = -1 := by
  let ιM := algebraMap M[X] (RatFunc M)
  have hcancel : (RatFunc.X - RatFunc.C (0 : M)) ^ 2 * (1 / ιM (X ^ 2 * (X - 1))) =
      ιM 1 / ιM (X - 1) := by
    have hX0 := RatFunc.algebraMap_ne_zero (K := M) X_ne_zero
    have hX1 := RatFunc.algebraMap_ne_zero (K := M) (X_sub_C_ne_zero 1)
    have hXr : (RatFunc.X : RatFunc M) = ιM X := RatFunc.algebraMap_X.symm
    dsimp only [ιM] at hX0 hX1 hXr ⊢; rw [map_zero, sub_zero, hXr, map_one, map_mul, map_pow]
    field_simp
  have hreg : ((RatFunc.X - RatFunc.C (0 : M)) ^ 2 * (1 / ιM (X ^ 2 * (X - 1)))) ∈
      (ratFuncPlaceAt (0 : M)).integers := hcancel ▸ div_mem_integers 1 (by simp)
  rw [ratFuncResAt_eq_iteratedDeriv (by decide : 1 ≤ 2) hreg, show 2 - 1 = 1 from rfl,
    Nat.factorial_one, Nat.cast_one, inv_one, one_mul, Function.iterate_one, hcancel]
  dsimp only [ιM]; rw [eval_ratFuncDeriv_div_at 1 (by simp)]; simp

/-- Concrete witnesses contrasting `sylowTheta1` with literal $\nu$-th derivatives at $\nu = 1, 2$
for $\theta_1 = X(X - 1)$ and $\theta_1 = X^2(X - 1)$ in $\mathbb{Q}[X]$. -/
theorem abel_remark_A11_counterexample :
    let θ₁_lin : ℚ[X] := X * (X - 1); let θ₁_quad : ℚ[X] := X ^ 2 * (X - 1)
    let ιQ := algebraMap ℚ[X] (RatFunc ℚ)
    ((X - C (0 : ℚ)) ^ 1 ∣ θ₁_lin) ∧ θ₁_lin.derivative = 2 * X - 1 ∧
    sylowTheta1 θ₁_lin 0 1 = X - 1 ∧ θ₁_lin.derivative ≠ sylowTheta1 θ₁_lin 0 1 ∧
    θ₁_lin.derivative.eval 0 = (sylowTheta1 θ₁_lin 0 1).eval 0 ∧
    ((X - C (0 : ℚ)) ^ 2 ∣ θ₁_quad) ∧ (Polynomial.derivative^[2] θ₁_quad) = 6 * X - 2 ∧
    sylowTheta1 θ₁_quad 0 2 = 2 * (X - 1) ∧ ratFuncResAt (0 : ℚ) (1 / ιQ θ₁_quad) = -1 ∧
    ratFuncEvalAt (0 : ℚ) (ratFuncDeriv (RatFunc.C (2 : ℚ) / ιQ (sylowTheta1 θ₁_quad 0 2))) = -1 ∧
    ratFuncEvalAt (0 : ℚ)
      (ratFuncDeriv (RatFunc.C (2 : ℚ) / ιQ (Polynomial.derivative^[2] θ₁_quad))) = -3 := by
  dsimp only
  have hc2 : (C (2 : ℚ) : ℚ[X]) = 2 := map_ofNat C 2
  have hdvd1 : (X - C (0 : ℚ)) ^ 1 ∣ (X * (X - 1) : ℚ[X]) := by
    rw [C_0, sub_zero, pow_one]; exact ⟨X - 1, rfl⟩
  have hder1 : (X * (X - 1) : ℚ[X]).derivative = 2 * X - 1 := by
    rw [derivative_mul, derivative_X, derivative_sub, derivative_X, derivative_one]; ring
  have hsylow1 : sylowTheta1 (X * (X - 1) : ℚ[X]) 0 1 = X - 1 := by
    have hm := mul_sylowTheta1_of_dvd hdvd1
    rw [Nat.factorial_one, Nat.cast_one, C_1, one_mul, C_0, sub_zero, pow_one] at hm
    exact mul_left_cancel₀ X_ne_zero hm
  have hdvd2 : (X - C (0 : ℚ)) ^ 2 ∣ (X ^ 2 * (X - 1) : ℚ[X]) := by
    rw [C_0, sub_zero]; exact ⟨X - 1, rfl⟩
  have hder2 : (Polynomial.derivative^[2] (X ^ 2 * (X - 1) : ℚ[X])) = 6 * X - 2 := by
    rw [Function.iterate_succ_apply', Function.iterate_one,
      show (X ^ 2 * (X - 1) : ℚ[X]) = X ^ 3 - X ^ 2 by ring, derivative_sub, derivative_X_pow,
      derivative_X_pow, show 3 - 1 = 2 from rfl, show 2 - 1 = 1 from rfl, derivative_sub,
      derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow, show 2 - 1 = 1 from rfl,
      derivative_mul, derivative_C, zero_mul, zero_add, pow_one, derivative_X]
    simp only [Nat.cast_ofNat, map_ofNat]; ring
  have hsylow2 : sylowTheta1 (X ^ 2 * (X - 1) : ℚ[X]) 0 2 = 2 * (X - 1) := by
    have hm := mul_sylowTheta1_of_dvd hdvd2
    rw [show Nat.factorial 2 = 2 from rfl, Nat.cast_ofNat, hc2, C_0, sub_zero] at hm
    exact mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero) (hm.trans (by ring))
  refine ⟨hdvd1, hder1, hsylow1, ?_, ?_, hdvd2, hder2, hsylow2, res_inv_X_sq_mul_X_sub_one, ?_, ?_⟩
  · rw [hder1, hsylow1]; intro h; have hev := congrArg (eval (1 : ℚ)) h; norm_num at hev
  · rw [hder1, hsylow1]; norm_num
  · rw [hsylow2, ← RatFunc.algebraMap_C, eval_ratFuncDeriv_div_at (C 2) (by simp)]; simp; norm_num
  · rw [hder2, ← RatFunc.algebraMap_C, eval_ratFuncDeriv_div_at (C 2) (by simp)]; simp; norm_num

/-- **Transformation of Abel's Original Formula to the Modern Residue Formula**: with $F_2 = F_0$,
$\theta_1 = f_2 F_0$, and Sylow's quotient $\theta_1^{(\nu_j)} = \nu_j! \, \theta_1 /
(X - \beta_j)^{\nu_j}$, Abel's original differential expression transforms into
`abel_original_formula_dv` and `abel_formula_dv`. -/
theorem abel_figure_A2_transformation [CharZero L] {ι ιJ : Type*} (D : Derivation K L L)
    {χ : K[X][Y]} (hχ : χ.Monic) (hn : 1 ≤ χ.natDegree) (hdiscr : χ.discr ≠ 0) {θ : A[X][Y]}
    (f₁ : K[X][Y]) {f₂ F₀ : K[X]} (hf₂ : f₂ ≠ 0) (hF₀ : F₀ ≠ 0) {F : A[X]}
    (hfact : abelResultant χ θ = F₀.map (algebraMap K A) * F)
    (hF_tr : ∀ x₀ : L, Polynomial.aeval x₀ F = 0 → Transcendental K x₀)
    (hcop : IsCoprime (F.map (algebraMap A L)) (F.map (algebraMap A L)).derivative) (J : Finset ιJ)
    {c : L} (hc : c ≠ 0) (β : ιJ → L) (hβ : Set.Pairwise (J : Set ιJ) (fun j₁ j₂ ↦ β j₁ ≠ β j₂))
    (ν : ιJ → ℕ) (hν : ∀ j ∈ J, 1 ≤ ν j)
    (hθ₁ : (f₂ * F₀).map (algebraMap K L) = C c * ∏ j ∈ J, (X - C (β j)) ^ ν j) (I : Finset ι)
    (x y : ι → L) (hinjI : Set.InjOn (fun i ↦ (x i, y i)) (I : Set ι))
    (hsolI : ∀ i ∈ I, Transcendental K (x i) ∧ χ.aevalAeval (x i) (y i) = 0 ∧
      θ.aevalAeval (x i) (y i) = 0)
    (hfullI : ∀ x₀ y₀ : L, Transcendental K x₀ → χ.aevalAeval x₀ y₀ = 0 →
      θ.aevalAeval x₀ y₀ = 0 → ∃ i ∈ I, x i = x₀ ∧ y i = y₀) :
    let ιL := algebraMap L[X] (RatFunc L)
    let F₀L := F₀.map (algebraMap K L); let FL := F.map (algebraMap A L)
    let θ₁L := (f₂ * F₀).map (algebraMap K L)
    let rawSymSum : RatFunc L := ιL (abelPolyR D χ θ f₁) / ιL (F₀L * FL)
    let S := abelRatFuncS D χ θ f₁ f₂ F₀ F
    let abelEq36 := -ratFuncPi ((ιL F₀L / ιL θ₁L) * rawSymSum) +
      ∑ j ∈ J, (ν j : L) * ratFuncEvalAt (β j) ((ratFuncDeriv^[ν j - 1])
        ((ιL F₀L / ιL (sylowTheta1 θ₁L (β j) (ν j))) * rawSymSum))
    let iterForm := (∑ j ∈ J, (((ν j - 1).factorial : L)⁻¹) * ratFuncEvalAt (β j)
      ((ratFuncDeriv^[ν j - 1]) ((RatFunc.X - RatFunc.C (β j)) ^ ν j * S))) - ratFuncPi S
    let resForm := (∑ j ∈ J, ratFuncResAt (β j) S) - ratFuncPi S
    abelEq36 = iterForm ∧ iterForm = resForm ∧ resForm = ∑ i ∈ I, (f₁.aevalAeval (x i) (y i) /
      (Polynomial.aeval (x i) f₂ * χ.derivative.aevalAeval (x i) (y i))) * D (x i) := by
  classical
  intro ιL F₀L FL θ₁L rawSymSum S abelEq36 iterForm resForm
  have hF₀L_ne : F₀L ≠ 0 := Polynomial.map_ne_zero hF₀
  have hθ₁L_ne : θ₁L ≠ 0 := Polynomial.map_ne_zero (mul_ne_zero hf₂ hF₀)
  have hFL_ne : FL ≠ 0 := fun h0 ↦
    not_isCoprime_zero_zero (by dsimp only [FL] at h0; simpa [h0] using hcop)
  have hpi_arg : (ιL F₀L / ιL θ₁L) * rawSymSum = S := by
    dsimp only [rawSymSum, S, ιL]; rw [abelRatFuncS_def]
    have hF₀_rf := RatFunc.algebraMap_ne_zero hF₀L_ne
    have hθ₁_rf := RatFunc.algebraMap_ne_zero hθ₁L_ne
    have hFL_rf := RatFunc.algebraMap_ne_zero hFL_ne
    dsimp only [θ₁L, F₀L, FL] at hF₀_rf hθ₁_rf hFL_rf ⊢
    rw [Polynomial.map_mul, map_mul, map_mul, map_mul, map_mul]; field_simp
  have hpowS_mem := fun (j : ιJ) (hj : j ∈ J) ↦ pow_mul_S_mem_integers D χ θ f₁ hc hβ hθ₁ hj
    (eval_FL_beta_ne_zero hf₂ hF₀ hF_tr hν hθ₁ hj).2
  have h1 : abelEq36 = iterForm := by
    dsimp only [abelEq36, iterForm]; rw [hpi_arg, sub_eq_neg_add, add_right_inj]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hdvd_j : (X - C (β j)) ^ ν j ∣ θ₁L := by
      dsimp only [θ₁L]; rw [hθ₁]; exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hj) _
    have hmul_syl := mul_sylowTheta1_of_dvd hdvd_j
    have hfac_ne : ((ν j).factorial : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsyl_ne : sylowTheta1 θ₁L (β j) (ν j) ≠ 0 := fun h0 ↦
      mul_ne_zero (C_ne_zero.mpr hfac_ne) hθ₁L_ne
        (by rw [h0, mul_zero] at hmul_syl; exact hmul_syl.symm)
    have hrat_eq : (ιL F₀L / ιL (sylowTheta1 θ₁L (β j) (ν j))) * rawSymSum =
        RatFunc.C (((ν j).factorial : L)⁻¹) * ((RatFunc.X - RatFunc.C (β j)) ^ ν j * S) := by
      have hm_rf := congrArg ιL hmul_syl; dsimp only [rawSymSum, S, ιL] at hm_rf ⊢
      rw [map_mul, map_pow, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_mul,
        RatFunc.algebraMap_C] at hm_rf
      rw [abelRatFuncS_def, show f₂.map (algebraMap K L) * F₀.map (algebraMap K L) = θ₁L from
        (Polynomial.map_mul _).symm, show F.map (algebraMap A L) = FL from rfl]
      have hF₀_rf := RatFunc.algebraMap_ne_zero hF₀L_ne
      have hθ₁_rf := RatFunc.algebraMap_ne_zero hθ₁L_ne
      have hFL_rf := RatFunc.algebraMap_ne_zero hFL_ne
      have hsyl_rf := RatFunc.algebraMap_ne_zero hsyl_ne
      have hfac_rf := (_root_.map_ne_zero RatFunc.C).mpr hfac_ne
      dsimp only [θ₁L, F₀L, FL] at hm_rf hF₀_rf hθ₁_rf hFL_rf hsyl_rf ⊢
      rw [map_inv₀, map_mul, map_mul]; field_simp
      linear_combination (algebraMap L[X] (RatFunc L) (abelPolyR D χ θ f₁)) * hm_rf.symm
    rw [hrat_eq, iterated_ratFuncDeriv_C_mul,
      ratFuncEvalAt_C_mul_of_mem_integers _ (iterated_ratFuncDeriv_mem_integers _ (hpowS_mem j hj)),
      ← mul_assoc]; congr 1
    have hν1 : ν j = (ν j - 1) + 1 := by have := hν j hj; omega
    have hfac_rec : ((ν j).factorial : L) = (ν j : L) * ((ν j - 1).factorial : L) := by
      conv_lhs => rw [hν1, Nat.factorial_succ]; rw [← hν1, Nat.cast_mul]
    rw [hfac_rec, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by have := hν j hj; omega)), one_mul]
  have h2 : iterForm = resForm := by
    dsimp only [iterForm, resForm]; congr 1
    exact Finset.sum_congr rfl fun j hj ↦
      (ratFuncResAt_eq_iteratedDeriv (hν j hj) (hpowS_mem j hj)).symm
  exact ⟨h1, h2, h2.symm.trans (abel_original_formula_dv D hχ hn hdiscr f₁ hf₂ hF₀ hfact hF_tr
    hcop J hc β hβ ν hν hθ₁ I x y hinjI hsolI hfullI).symm⟩

/-! ### Section 4: Rowe's Symbolic `Θ`-Operator Differential Formula -/

/-- **Rowe's Symbolic `Θ`-Operator Form of Abel's Differential Formula**: under the hypotheses of
`abel_formula_dv`, $\sum_{i \in I} f(x_i, y_i) \, D x_i = \Theta[1 / (f_2 F_0)](R_D / F)$. -/
theorem abel_formula_dv_booleTheta {ι : Type*} (D : Derivation K L L) {χ : K[X][Y]}
    (hχ : χ.Monic) (hn : 1 ≤ χ.natDegree) (hdiscr : χ.discr ≠ 0) {θ : A[X][Y]} (f₁ : K[X][Y])
    {f₂ F₀ : K[X]} (hf₂ : f₂ ≠ 0) (hF₀ : F₀ ≠ 0) {F : A[X]}
    (hfact : abelResultant χ θ = F₀.map (algebraMap K A) * F)
    (hF_tr : ∀ x₀ : L, Polynomial.aeval x₀ F = 0 → Transcendental K x₀)
    (hcop : IsCoprime (F.map (algebraMap A L)) (F.map (algebraMap A L)).derivative) (I : Finset ι)
    (x y : ι → L) (hinjI : Set.InjOn (fun i ↦ (x i, y i)) (I : Set ι))
    (hsolI : ∀ i ∈ I, Transcendental K (x i) ∧ χ.aevalAeval (x i) (y i) = 0 ∧
      θ.aevalAeval (x i) (y i) = 0)
    (hfullI : ∀ x₀ y₀ : L, Transcendental K x₀ → χ.aevalAeval x₀ y₀ = 0 →
      θ.aevalAeval x₀ y₀ = 0 → ∃ i ∈ I, x i = x₀ ∧ y i = y₀) :
    ∑ i ∈ I, (f₁.aevalAeval (x i) (y i) /
        (Polynomial.aeval (x i) f₂ * χ.derivative.aevalAeval (x i) (y i))) * D (x i) =
      booleTheta (1 / algebraMap L[X] (RatFunc L) ((f₂ * F₀).map (algebraMap K L)))
        (algebraMap L[X] (RatFunc L) (abelPolyR D χ θ f₁) /
          algebraMap L[X] (RatFunc L) (F.map (algebraMap A L))) := by
  classical
  let ιL := algebraMap L[X] (RatFunc L)
  rw [abel_formula_dv D hχ hn hdiscr f₁ hf₂ hF₀ hfact hF_tr hcop I x y hinjI hsolI hfullI,
    booleTheta_eq]
  let θ₁L := (f₂ * F₀).map (algebraMap K L); let FL := F.map (algebraMap A L)
  let φ : RatFunc L := 1 / ιL θ₁L; let g : RatFunc L := ιL (abelPolyR D χ θ f₁) / ιL FL
  have hθ₁_ne : θ₁L ≠ 0 := Polynomial.map_ne_zero (mul_ne_zero hf₂ hF₀)
  have hprod : φ * g = abelRatFuncS D χ θ f₁ f₂ F₀ F := by
    dsimp only [φ, g, ιL]; rw [abelRatFuncS_def,
      show f₂.map (algebraMap K L) * F₀.map (algebraMap K L) = θ₁L from
        (Polynomial.map_mul _).symm, show F.map (algebraMap A L) = FL from rfl, map_mul,
      one_div_mul_eq_div, div_div, mul_comm (algebraMap L[X] (RatFunc L) FL) _]
  have hdvd1 : φ.denom ∣ θ₁L := (show φ = ιL 1 / ιL θ₁L by simp [φ, ιL]) ▸
    RatFunc.denom_div_dvd 1 θ₁L
  have hdvd2 : θ₁L ∣ φ.denom := by
    have hnum_den : ιL 1 / ιL θ₁L = ιL φ.num / ιL φ.denom := by
      dsimp only [ιL]; rw [map_one]; exact (RatFunc.num_div_denom φ).symm
    have hcross : ιL φ.denom = ιL (φ.num * θ₁L) := by
      dsimp only [ιL] at hnum_den ⊢; rw [map_mul]
      rwa [div_eq_div_iff (RatFunc.algebraMap_ne_zero hθ₁_ne)
        (RatFunc.algebraMap_ne_zero φ.denom_ne_zero), map_one, one_mul] at hnum_den
    exact ⟨φ.num, by rw [mul_comm]; exact RatFunc.algebraMap_injective L hcross⟩
  have hroots : φ.denom.roots.toFinset = θ₁L.roots.toFinset := by
    ext β
    simp only [Multiset.mem_toFinset, mem_roots φ.denom_ne_zero, mem_roots hθ₁_ne, IsRoot.def]
    exact ⟨eval_eq_zero_of_dvd_of_eval_eq_zero hdvd1, eval_eq_zero_of_dvd_of_eval_eq_zero hdvd2⟩
  change _ = (∑ β ∈ φ.denom.roots.toFinset, ratFuncResAt β (φ * g)) - ratFuncPi (φ * g)
  rw [hroots, hprod]

end AbelPartialFractionProof

end Papers.arxiv_2410_03745
