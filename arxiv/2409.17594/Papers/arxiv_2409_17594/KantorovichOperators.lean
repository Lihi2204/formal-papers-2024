module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaspreet Kaur, Meenu Goyal, Khursheed J.
   Ansari, "Fractional $\alpha$-Bernstein-Kantorovich operators of order $\beta$: A new
   construction and approximation results", arXiv:2409.17594, https://arxiv.org/abs/2409.17594.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17594.AlphaBernstein
public import PaperLib.NumericalAnalysis.PeetreKFunctional.BivariateModulus

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fractional, Affine-Preserving, and Bivariate $\alpha$-Bernstein–Kantorovich Operators

Formalizes the positive linear operator families and moment identities of Kaur, Goyal, and Ansari
(`arXiv:2409.17594v1`):

- Classical Bernstein–Kantorovich operator $K_n$ (Section 1, Eq. (1.1), L42–44).
- Univariate fractional $\alpha$-Bernstein–Kantorovich operator $K_{n, \alpha}^\beta$ of order
  $\beta \in (0, 1]$ (Section 1, Eq. (1.4), L63–66), its reduction $K_{n, 1}^1 = K_n$, exact
  moments $e_0, e_1, e_2$, first and second central moments, and fourth central moment bound
  $K_{n, \alpha}^\beta((t - x)^4; x) \le \frac{600}{(n + 1)^2}$.
- Affine-preserving fractional $\alpha$-Bernstein–Kantorovich operator
  $A_{n, \alpha}^\beta : C([0, 2], \mathbb{R}) \to_p C([0, 1], \mathbb{R})$ (Section 2, Eq. (2.1),
  L294–302, with scaling $a_{n, k} = \frac{k(n + 1)(\beta + 1)}{n[k(\beta + 1) + 1]}$).
- Bivariate fractional $\alpha$-Bernstein–Kantorovich operator
  $K_{n, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2} : C(I^2, \mathbb{R}) \to_p C(I^2, \mathbb{R})$
  (Section 3, Eq. (3.1), L340–344), tensor factorization on separable functions, Lemma 2
  (`\label{lemma3}`, L346–356) moments ($e_{00}, e_{10}, e_{01}, e_{20}, e_{02}$), and central
  moments $\delta_{n, \alpha_1, \beta_1}^2(x)$, $\delta_{m, \alpha_2, \beta_2}^2(y)$.
-/

@[expose] public section

namespace Papers.arxiv_2409_17594

open Filter MeasureTheory Set Topology
open scoped Polynomial unitInterval

/-! ### Section 1: Classical and Fractional $\alpha$-Bernstein–Kantorovich Operators -/

section UnivariateKantorovich

/-- Kantorovich cell evaluation point $\mathrm{proj}_{[0, 1]}\bigl(\frac{k + t}{n + 1}\bigr)$,
equal to $\frac{k + t}{n + 1}$ whenever $k \le n$ and $t \in [0, 1]$. -/
noncomputable def kantorovichCellPt (n k : ℕ) (t : ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (((k : ℝ) + t) / ((n : ℝ) + 1))

/-- Coercion of `kantorovichCellPt` when $k \le n$ and $t \in [0, 1]$. -/
lemma coe_kantorovichCellPt {n k : ℕ} (hk : k ≤ n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (kantorovichCellPt n k t : ℝ) = ((k : ℝ) + t) / ((n : ℝ) + 1) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
  have hmem : ((k : ℝ) + t) / ((n : ℝ) + 1) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [ht.1]) hn1.le, (div_le_one hn1).mpr (by linarith [ht.2])⟩
  exact congr_arg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)

private lemma continuous_kantorovichCellPt (n k : ℕ) :
    Continuous (kantorovichCellPt n k) :=
  continuous_projIcc.comp (by fun_prop)

/-- Classical Bernstein–Kantorovich operator $K_n : C([0, 1], \mathbb{R}) \to_p
C([0, 1], \mathbb{R})$ (Section 1, Eq. (1.1), L42–44):
$$K_n(f; x) = \sum_{k = 0}^n p_{n, k}(x) \int_0^1 f\Bigl(\frac{k + t}{n + 1}\Bigr)\,dt.$$ -/
noncomputable def bernsteinKantorovichOp (n : ℕ) :
    C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ) :=
  PositiveLinearMap.mk₀
    { toFun := fun f ↦
        ⟨fun x ↦ ∑ k ∈ Finset.range (n + 1),
            (bernsteinPolynomial ℝ n k).eval (x : ℝ) *
              ∫ t in (0 : ℝ)..1, f (kantorovichCellPt n k t),
          by
            have hc : ∀ k, Continuous (fun x : unitInterval ↦
                (bernsteinPolynomial ℝ n k).eval (x : ℝ)) := fun k ↦
              (bernsteinPolynomial ℝ n k).continuous.comp continuous_subtype_val
            fun_prop⟩
      map_add' := fun f g ↦ by
        ext x
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hf : IntervalIntegrable (fun t ↦ f (kantorovichCellPt n k t)) volume 0 1 :=
          (f.continuous.comp (continuous_kantorovichCellPt n k)).intervalIntegrable 0 1
        have hg : IntervalIntegrable (fun t ↦ g (kantorovichCellPt n k t)) volume 0 1 :=
          (g.continuous.comp (continuous_kantorovichCellPt n k)).intervalIntegrable 0 1
        rw [intervalIntegral.integral_add hf hg]; ring
      map_smul' := fun c f ↦ by
        ext x
        simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [intervalIntegral.integral_const_mul]; ring }
    fun f hf ↦ ContinuousMap.le_def.mpr fun x ↦ by
      change 0 ≤ ∑ k ∈ Finset.range (n + 1),
        (bernsteinPolynomial ℝ n k).eval (x : ℝ) *
          ∫ t in (0 : ℝ)..1, f (kantorovichCellPt n k t)
      refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ ?_
      · simpa using alphaBernsteinBasis_nonneg n k zero_le_one le_rfl x
      · exact intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ hf _

/-- Pointwise evaluation of `bernsteinKantorovichOp`. -/
lemma bernsteinKantorovichOp_apply (n : ℕ) (f : C(unitInterval, ℝ)) (x : unitInterval) :
    bernsteinKantorovichOp n f x =
      ∑ k ∈ Finset.range (n + 1),
        (bernsteinPolynomial ℝ n k).eval (x : ℝ) *
          ∫ t in (0 : ℝ)..1, f (kantorovichCellPt n k t) := rfl

/-- Change-of-variables cell integral representation of the classical Bernstein–Kantorovich
operator (`main.tex:42-44`, Eq. (1.1); see `README.md` `## Formalization Notes` and
`bernsteinKantorovichOp_literal_prefactor_fails_one` for the printed prefactor/limits):
$$K_n(f; x) = (n + 1) \sum_{k = 0}^n p_{n, k}(x) \int_{k / (n + 1)}^{(k + 1) / (n + 1)}
f(u)\,du.$$ -/
theorem bernsteinKantorovichOp_eq_sum_cell_integral (n : ℕ) (f : C(unitInterval, ℝ))
    (x : unitInterval) :
    bernsteinKantorovichOp n f x =
      ((n : ℝ) + 1) * ∑ k ∈ Finset.range (n + 1),
        (bernsteinPolynomial ℝ n k).eval (x : ℝ) *
          ∫ u in ((k : ℝ) / ((n : ℝ) + 1))..(((k : ℝ) + 1) / ((n : ℝ) + 1)),
            f (Set.projIcc 0 1 zero_le_one u) := by
  rw [bernsteinKantorovichOp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hab : (k : ℝ) / ((n : ℝ) + 1) ≤ ((k : ℝ) + 1) / ((n : ℝ) + 1) :=
    div_le_div_of_nonneg_right (by linarith) hn1.le
  have hrl := riemannLiouvilleIntegral_cell_eq one_pos n k
    (fun u ↦ f (Set.projIcc 0 1 zero_le_one u))
  rw [riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab, Real.rpow_one, Real.Gamma_one, mul_one] at hrl
  have hrl_lhs : (∫ t in ((k : ℝ) / ((n : ℝ) + 1))..(((k : ℝ) + 1) / ((n : ℝ) + 1)),
      ((((k : ℝ) + 1) / ((n : ℝ) + 1) - t) ^ ((1 : ℝ) - 1) / 1) •
        f (Set.projIcc 0 1 zero_le_one t)) =
      ∫ u in ((k : ℝ) / ((n : ℝ) + 1))..(((k : ℝ) + 1) / ((n : ℝ) + 1)),
        f (Set.projIcc 0 1 zero_le_one u) :=
    intervalIntegral.integral_congr fun u _ ↦ by simp
  have hrl_rhs : (∫ t in (0 : ℝ)..1,
      (1 - t) ^ ((1 : ℝ) - 1) *
        f (Set.projIcc 0 1 zero_le_one (((k : ℝ) + t) / ((n : ℝ) + 1)))) =
      ∫ t in (0 : ℝ)..1, f (kantorovichCellPt n k t) :=
    intervalIntegral.integral_congr fun t _ ↦ by simp [kantorovichCellPt]
  rw [hrl_lhs, hrl_rhs] at hrl
  rw [hrl]
  field_simp [hn1.ne']

/-- Fractional Kantorovich cell functional
$\mathcal{I}_{n, k}^\beta(f) = \frac{\Gamma(\beta + 1)}{\Gamma(\beta)} \int_0^1 (1 - t)^{\beta - 1}
f\bigl(\frac{k + t}{n + 1}\bigr)\,dt$. -/
noncomputable def fracCellIntegral (n k : ℕ) (β : ℝ) (f : C(unitInterval, ℝ)) : ℝ :=
  Real.Gamma (β + 1) / Real.Gamma β *
    ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * f (kantorovichCellPt n k t)

/-- Definitional unfolding of `fracCellIntegral`. -/
lemma fracCellIntegral_def (n k : ℕ) (β : ℝ) (f : C(unitInterval, ℝ)) :
    fracCellIntegral n k β f =
      Real.Gamma (β + 1) / Real.Gamma β *
        ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * f (kantorovichCellPt n k t) := rfl

/-- Representation of `fracCellIntegral` via the Riemann–Liouville fractional integral on
$[\frac{k}{n + 1}, \frac{k + 1}{n + 1}]$ for $\beta > 0$ (Section 1, Eq. (1.4) & Definition 3,
L63–83). -/
theorem fracCellIntegral_eq_riemannLiouvilleIntegral (n k : ℕ) {β : ℝ} (hβ : 0 < β)
    (f : C(unitInterval, ℝ)) :
    fracCellIntegral n k β f =
      Real.Gamma (β + 1) * ((n : ℝ) + 1) ^ β *
        riemannLiouvilleIntegral β ((k : ℝ) / ((n : ℝ) + 1))
          (fun u ↦ f (Set.projIcc 0 1 zero_le_one u))
          (((k : ℝ) + 1) / ((n : ℝ) + 1)) := by
  rw [fracCellIntegral_def, riemannLiouvilleIntegral_cell_eq hβ n k]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpow : ((n : ℝ) + 1) ^ β ≠ 0 := (Real.rpow_pos_of_pos hn1 β).ne'
  have hG : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hcongr : (∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * f (kantorovichCellPt n k t)) =
      ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) *
        f (Set.projIcc 0 1 zero_le_one (((k : ℝ) + t) / ((n : ℝ) + 1))) := rfl
  rw [hcongr]
  field_simp [hpow, hG]

private lemma fracCellIntegral_add {β : ℝ} (hβ : 0 < β) (n k : ℕ)
    (f g : C(unitInterval, ℝ)) :
    fracCellIntegral n k β (f + g) = fracCellIntegral n k β f + fracCellIntegral n k β g := by
  rw [fracCellIntegral_def, fracCellIntegral_def, fracCellIntegral_def]
  have hf := intervalIntegrable_one_sub_rpow_mul hβ
    (g := fun t ↦ f (kantorovichCellPt n k t))
    (f.continuous.comp (continuous_kantorovichCellPt n k)).continuousOn
  have hg := intervalIntegrable_one_sub_rpow_mul hβ
    (g := fun t ↦ g (kantorovichCellPt n k t))
    (g.continuous.comp (continuous_kantorovichCellPt n k)).continuousOn
  have hsum : (fun t ↦ (1 - t) ^ (β - 1) * ((f + g) (kantorovichCellPt n k t))) =
      fun t ↦ (1 - t) ^ (β - 1) * f (kantorovichCellPt n k t) +
        (1 - t) ^ (β - 1) * g (kantorovichCellPt n k t) := by
    ext t; simp [mul_add]
  rw [hsum, intervalIntegral.integral_add hf hg, mul_add]

private lemma fracCellIntegral_smul (n k : ℕ) (β c : ℝ) (f : C(unitInterval, ℝ)) :
    fracCellIntegral n k β (c • f) = c * fracCellIntegral n k β f := by
  rw [fracCellIntegral_def, fracCellIntegral_def]
  have hcongr : (fun t ↦ (1 - t) ^ (β - 1) * ((c • f) (kantorovichCellPt n k t))) =
      fun t ↦ c * ((1 - t) ^ (β - 1) * f (kantorovichCellPt n k t)) := by
    ext t; simp [smul_eq_mul]; ring
  rw [hcongr, intervalIntegral.integral_const_mul]; ring

/-- Berwal et al.'s fractional $\alpha$-Bernstein–Kantorovich operator of order $\beta$:
$K_{n, \alpha}^\beta : C([0, 1], \mathbb{R}) \to_p C([0, 1], \mathbb{R})$ for $n \in \mathbb{N}$,
$\alpha \in [0, 1]$, and $\beta > 0$ (Section 1, Eq. (1.4), L63–66). -/
noncomputable def fracAlphaBernsteinKantorovichOp (n : ℕ) (α β : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 < β) :
    C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ) :=
  PositiveLinearMap.mk₀
    { toFun := fun f ↦
        ⟨fun x ↦ ∑ k ∈ Finset.range (n + 1),
            alphaBernsteinBasis n k α x * fracCellIntegral n k β f,
          by
            have hc : ∀ k, Continuous (fun x : unitInterval ↦ alphaBernsteinBasis n k α x) :=
              fun k ↦ (alphaBernsteinBasisPoly n k α).continuous.comp continuous_subtype_val
            fun_prop⟩
      map_add' := fun f g ↦ by
        ext x
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [fracCellIntegral_add hβ0]; ring
      map_smul' := fun c f ↦ by
        ext x
        simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [fracCellIntegral_smul]; ring }
    fun f hf ↦ ContinuousMap.le_def.mpr fun x ↦ by
      change 0 ≤ ∑ k ∈ Finset.range (n + 1),
        alphaBernsteinBasis n k α x * fracCellIntegral n k β f
      refine Finset.sum_nonneg fun k _ ↦
        mul_nonneg (alphaBernsteinBasis_nonneg n k hα0 hα1 x) ?_
      exact fracKernel_integral_nonneg hβ0 fun t _ ↦ hf _

/-- Pointwise evaluation of `fracAlphaBernsteinKantorovichOp` (Section 1, Eq. (1.4)). -/
lemma fracAlphaBernsteinKantorovichOp_apply (n : ℕ) (α β : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (f : C(unitInterval, ℝ)) (x : unitInterval) :
    fracAlphaBernsteinKantorovichOp n α β hα0 hα1 hβ0 f x =
      ∑ k ∈ Finset.range (n + 1),
        alphaBernsteinBasis n k α x *
          (Real.Gamma (β + 1) / Real.Gamma β *
            ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * f (kantorovichCellPt n k t)) := rfl

/-- Evaluation of `fracAlphaBernsteinKantorovichOp` on the restriction of $F : \mathbb{R} \to
\mathbb{R}$. -/
lemma fracAlphaBernsteinKantorovichOp_apply_ext (n : ℕ) (α β : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (F : ℝ → ℝ) (hF : ContinuousOn F unitInterval)
    (x : unitInterval) :
    fracAlphaBernsteinKantorovichOp n α β hα0 hα1 hβ0
        ⟨fun u ↦ F u, hF.comp_continuous continuous_subtype_val Subtype.prop⟩ x =
      ∑ k ∈ Finset.range (n + 1),
        alphaBernsteinBasis n k α x *
          (Real.Gamma (β + 1) / Real.Gamma β *
            ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * F (((k : ℝ) + t) / ((n : ℝ) + 1))) := by
  rw [fracAlphaBernsteinKantorovichOp_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  congr 2
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  simp [coe_kantorovichCellPt hkn ht]

/-- At $\alpha = 1, \beta = 1$, $K_{n, 1}^1 = K_n$ recovers the classical Bernstein–Kantorovich
operator (Section 3, L344–345). -/
theorem fracAlphaBernsteinKantorovichOp_one_one (n : ℕ) :
    fracAlphaBernsteinKantorovichOp n 1 1 zero_le_one le_rfl one_pos =
      bernsteinKantorovichOp n := by
  ext f x
  rw [fracAlphaBernsteinKantorovichOp_apply, bernsteinKantorovichOp_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [alphaBernsteinBasis_one]
  have hG : Real.Gamma (1 + 1) / Real.Gamma 1 = 1 := by
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
    norm_num
  rw [hG, one_mul]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp

/-- Zeroth moment $K_{n, \alpha}^\beta(1) = 1$. -/
@[simp]
theorem fracAlphaBernsteinKantorovichOp_one (n : ℕ) (α β : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 < β) :
    fracAlphaBernsteinKantorovichOp n α β hα0 hα1 hβ0 1 = 1 := by
  ext x
  rw [fracAlphaBernsteinKantorovichOp_apply]
  have hcongr : ∀ k ∈ Finset.range (n + 1),
      alphaBernsteinBasis n k α x *
        (Real.Gamma (β + 1) / Real.Gamma β *
          ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) *
            (1 : C(unitInterval, ℝ)) (kantorovichCellPt n k t)) =
      alphaBernsteinBasis n k α x := fun k _ ↦ by
    have hk : (Real.Gamma (β + 1) / Real.Gamma β *
        ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) *
          (1 : C(unitInterval, ℝ)) (kantorovichCellPt n k t)) = 1 := by
      simpa using fracKernel_moment_zero hβ0
    rw [hk, mul_one]
  rw [Finset.sum_congr rfl hcongr, sum_alphaBernsteinBasis, ContinuousMap.one_apply]

/-- Contraction bound $\|K_{n, \alpha}^\beta(f)\| \le \|f\|$. -/
theorem norm_fracAlphaBernsteinKantorovichOp_le (n : ℕ) (α β : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (f : C(unitInterval, ℝ)) :
    ‖fracAlphaBernsteinKantorovichOp n α β hα0 hα1 hβ0 f‖ ≤ ‖f‖ := by
  let L := fracAlphaBernsteinKantorovichOp n α β hα0 hα1 hβ0
  rw [ContinuousMap.norm_le _ (norm_nonneg f)]
  intro x
  rw [Real.norm_eq_abs]
  have hbound : |f| ≤ ‖f‖ • (1 : C(unitInterval, ℝ)) :=
    ContinuousMap.le_def.mpr fun t ↦ by
      simpa [Real.norm_eq_abs, smul_eq_mul] using f.norm_coe_le_norm t
  calc |L f x| ≤ L |f| x := L.abs_apply_le_apply_abs f x
    _ ≤ L (‖f‖ • 1) x := L.monotone hbound x
    _ = ‖f‖ := by rw [map_smul, fracAlphaBernsteinKantorovichOp_one]; simp

private lemma fracKernel_cell_moment_one {β : ℝ} (hβ : 0 < β) (n k : ℕ) :
    Real.Gamma (β + 1) / Real.Gamma β *
      (∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * (((k : ℝ) + t) / ((n : ℝ) + 1))) =
      (k : ℝ) / ((n : ℝ) + 1) + 1 / (((n : ℝ) + 1) * (β + 1)) := by
  have h0 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (β - 1)) volume 0 1 := by
    simpa [mul_one] using intervalIntegrable_one_sub_rpow_mul hβ (g := fun _ ↦ 1)
      continuousOn_const
  have h1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (β - 1) * t) volume 0 1 :=
    intervalIntegrable_one_sub_rpow_mul hβ (g := fun t ↦ t) continuousOn_id
  have hsplit : (fun t : ℝ ↦ (1 - t) ^ (β - 1) * (((k : ℝ) + t) / ((n : ℝ) + 1))) =
      fun t ↦ ((k : ℝ) / ((n : ℝ) + 1)) * (1 - t) ^ (β - 1) +
        (1 / ((n : ℝ) + 1)) * ((1 - t) ^ (β - 1) * t) := by
    ext t; ring
  rw [hsplit, intervalIntegral.integral_add (h0.const_mul _) (h1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have m0 := fracKernel_moment_zero hβ
  have m1 := fracKernel_moment_one hβ
  calc Real.Gamma (β + 1) / Real.Gamma β *
        ((k : ℝ) / ((n : ℝ) + 1) * (∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1)) +
          1 / ((n : ℝ) + 1) * (∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * t))
      = (k : ℝ) / ((n : ℝ) + 1) *
          (Real.Gamma (β + 1) / Real.Gamma β * ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1)) +
        1 / ((n : ℝ) + 1) *
          (Real.Gamma (β + 1) / Real.Gamma β * ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * t) := by ring
    _ = (k : ℝ) / ((n : ℝ) + 1) * 1 + 1 / ((n : ℝ) + 1) * (1 / (β + 1)) := by rw [m0, m1]
    _ = (k : ℝ) / ((n : ℝ) + 1) + 1 / (((n : ℝ) + 1) * (β + 1)) := by
          have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
          have hb1 : β + 1 ≠ 0 := by linarith
          field_simp [hn1, hb1]

private lemma fracKernel_cell_moment_two {β : ℝ} (hβ : 0 < β) (n k : ℕ) :
    Real.Gamma (β + 1) / Real.Gamma β *
      (∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * (((k : ℝ) + t) / ((n : ℝ) + 1)) ^ 2) =
      (k : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2 +
        2 * (k : ℝ) / (((n : ℝ) + 1) ^ 2 * (β + 1)) +
        2 / (((n : ℝ) + 1) ^ 2 * (β + 1) * (β + 2)) := by
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hb1 : β + 1 ≠ 0 := by linarith
  have hb2 : β + 2 ≠ 0 := by linarith
  have i0 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (β - 1)) volume 0 1 := by
    simpa [mul_one] using intervalIntegrable_one_sub_rpow_mul hβ (g := fun _ ↦ 1)
      continuousOn_const
  have i1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (β - 1) * t) volume 0 1 :=
    intervalIntegrable_one_sub_rpow_mul hβ (g := fun t ↦ t) continuousOn_id
  have i2 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (β - 1) * t ^ 2) volume 0 1 :=
    intervalIntegrable_one_sub_rpow_mul hβ (g := fun t ↦ t ^ 2) (continuousOn_id.pow 2)
  have hsplit : (fun t : ℝ ↦ (1 - t) ^ (β - 1) * (((k : ℝ) + t) / ((n : ℝ) + 1)) ^ 2) =
      fun t ↦ (((k : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2) * (1 - t) ^ (β - 1) +
        (2 * (k : ℝ) / ((n : ℝ) + 1) ^ 2) * ((1 - t) ^ (β - 1) * t)) +
        (1 / ((n : ℝ) + 1) ^ 2) * ((1 - t) ^ (β - 1) * t ^ 2) := by
    ext t; rw [div_pow]; ring
  rw [hsplit, intervalIntegral.integral_add ((i0.const_mul _).add (i1.const_mul _))
    (i2.const_mul _), intervalIntegral.integral_add (i0.const_mul _) (i1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have m0 := fracKernel_moment_zero hβ
  have m1 := fracKernel_moment_one hβ
  have m2 := fracKernel_moment_two hβ
  calc Real.Gamma (β + 1) / Real.Gamma β *
        ((k : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2 * (∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1)) +
          2 * (k : ℝ) / ((n : ℝ) + 1) ^ 2 * (∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * t) +
          1 / ((n : ℝ) + 1) ^ 2 * (∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * t ^ 2))
      = (k : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2 *
          (Real.Gamma (β + 1) / Real.Gamma β * ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1)) +
        2 * (k : ℝ) / ((n : ℝ) + 1) ^ 2 *
          (Real.Gamma (β + 1) / Real.Gamma β * ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * t) +
        1 / ((n : ℝ) + 1) ^ 2 *
          (Real.Gamma (β + 1) / Real.Gamma β * ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * t ^ 2) := by
            ring
    _ = (k : ℝ) / ((n : ℝ) + 1) ^ 2 * (k : ℝ) * 1 +
          2 * (k : ℝ) / ((n : ℝ) + 1) ^ 2 * (1 / (β + 1)) +
          1 / ((n : ℝ) + 1) ^ 2 * (2 / ((β + 1) * (β + 2))) := by
            rw [m0, m1, m2]; ring
    _ = _ := by field_simp [hn1, hb1, hb2]

/-- First moment $K_{n, \alpha}^\beta(e_1; x) = \frac{n x}{n + 1} + \frac{1}{(n + 1)(\beta + 1)}$
for all $n \in \mathbb{N}$ ($\alpha \in [0, 1], \beta > 0$). -/
theorem fracAlphaBernsteinKantorovichOp_id (n : ℕ) (α β : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (x : unitInterval) :
    fracAlphaBernsteinKantorovichOp n α β hα0 hα1 hβ0
        (ContinuousMap.restrict unitInterval (.id ℝ)) x =
      (n : ℝ) * (x : ℝ) / ((n : ℝ) + 1) + 1 / (((n : ℝ) + 1) * (β + 1)) := by
  have hf_eq : ContinuousMap.restrict unitInterval (.id ℝ) =
      ⟨fun u ↦ id (u : ℝ),
        continuousOn_id.comp_continuous continuous_subtype_val Subtype.prop⟩ := by
    ext u; rfl
  rw [hf_eq, fracAlphaBernsteinKantorovichOp_apply_ext n α β hα0 hα1 hβ0 id continuousOn_id x]
  simp only [id_eq]
  simp_rw [fracKernel_cell_moment_one hβ0 n]
  have hsplit : (∑ k ∈ Finset.range (n + 1),
      alphaBernsteinBasis n k α x * ((k : ℝ) / ((n : ℝ) + 1) + 1 / (((n : ℝ) + 1) * (β + 1)))) =
      (1 / ((n : ℝ) + 1)) * (∑ k ∈ Finset.range (n + 1), (k : ℝ) * alphaBernsteinBasis n k α x) +
      (1 / (((n : ℝ) + 1) * (β + 1))) *
        ∑ k ∈ Finset.range (n + 1), alphaBernsteinBasis n k α x := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit, sum_mul_alphaBernsteinBasis, sum_alphaBernsteinBasis]
  ring

/-- Second moment $K_{n, \alpha}^\beta(e_2; x)$ for $n \ge 2$:
$$K_{n, \alpha}^\beta(e_2; x) = \frac{n^2}{(n + 1)^2}\Bigl[x^2 + \frac{n + 2(1 - \alpha)}{n^2}
x(1 - x)\Bigr] + \frac{2 n x}{(\beta + 1)(n + 1)^2} +
\frac{2}{(n + 1)^2 (2 + \beta)(1 + \beta)}.$$ -/
theorem fracAlphaBernsteinKantorovichOp_sq {n : ℕ} (hn : 2 ≤ n) (α β : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (x : unitInterval) :
    fracAlphaBernsteinKantorovichOp n α β hα0 hα1 hβ0
        (ContinuousMap.restrict unitInterval (.id ℝ) ^ 2) x =
      (n : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2 *
          ((x : ℝ) ^ 2 + ((n : ℝ) + 2 * (1 - α)) / (n : ℝ) ^ 2 * (x : ℝ) * (1 - (x : ℝ))) +
        2 * (n : ℝ) * (x : ℝ) / ((β + 1) * ((n : ℝ) + 1) ^ 2) +
        2 / (((n : ℝ) + 1) ^ 2 * (2 + β) * (1 + β)) := by
  have hf_eq : ContinuousMap.restrict unitInterval (.id ℝ) ^ 2 =
      ⟨fun u ↦ (u : ℝ) ^ 2,
        (continuousOn_id.pow 2).comp_continuous continuous_subtype_val Subtype.prop⟩ := by
    ext u; rfl
  rw [hf_eq, fracAlphaBernsteinKantorovichOp_apply_ext n α β hα0 hα1 hβ0 (fun u ↦ u ^ 2)
    (continuousOn_id.pow 2) x]
  simp_rw [fracKernel_cell_moment_two hβ0 n]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hb1_pos : (0 : ℝ) < β + 1 := by linarith
  have hb2_pos : (0 : ℝ) < β + 2 := by linarith
  have hsplit : (∑ k ∈ Finset.range (n + 1), alphaBernsteinBasis n k α x *
      ((k : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2 + 2 * (k : ℝ) / (((n : ℝ) + 1) ^ 2 * (β + 1)) +
        2 / (((n : ℝ) + 1) ^ 2 * (β + 1) * (β + 2)))) =
      (1 / ((n : ℝ) + 1) ^ 2) *
        (∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 2 * alphaBernsteinBasis n k α x) +
      (2 / (((n : ℝ) + 1) ^ 2 * (β + 1))) *
        (∑ k ∈ Finset.range (n + 1), (k : ℝ) * alphaBernsteinBasis n k α x) +
      (2 / (((n : ℝ) + 1) ^ 2 * (β + 1) * (β + 2))) *
        (∑ k ∈ Finset.range (n + 1), alphaBernsteinBasis n k α x) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit, sum_sq_mul_alphaBernsteinBasis hn, sum_mul_alphaBernsteinBasis,
    sum_alphaBernsteinBasis]
  field_simp [hn_pos.ne', hn1_pos.ne', hb1_pos.ne', hb2_pos.ne',
    (show (2 + β) ≠ 0 by linarith), (show (1 + β) ≠ 0 by linarith)]
  ring

/-- First central moment $K_{n, \alpha}^\beta(t - x; x) =
\frac{-x + 1/(\beta + 1)}{n + 1}$. -/
theorem fracAlphaBernsteinKantorovichOp_centralMoment_one (n : ℕ) (α β : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (x : unitInterval) :
    (fracAlphaBernsteinKantorovichOp n α β hα0 hα1 hβ0).centralMoment 1 x =
      (-(x : ℝ) + 1 / (β + 1)) / ((n : ℝ) + 1) := by
  rw [PositiveLinearMap.centralMoment_one, fracAlphaBernsteinKantorovichOp_id,
    fracAlphaBernsteinKantorovichOp_one, ContinuousMap.one_apply]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hb1 : β + 1 ≠ 0 := by linarith
  field_simp [hn1, hb1]
  ring

/-- Second central moment $K_{n, \alpha}^\beta((t - x)^2; x)$ for $n \ge 2$. -/
theorem fracAlphaBernsteinKantorovichOp_centralMoment_two {n : ℕ} (hn : 2 ≤ n) (α β : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (x : unitInterval) :
    (fracAlphaBernsteinKantorovichOp n α β hα0 hα1 hβ0).centralMoment 2 x =
      (((n : ℝ) + 2 * (1 - α)) * (x : ℝ) * (1 - (x : ℝ)) +
          (x : ℝ) ^ 2 - 2 * (x : ℝ) / (β + 1) +
          2 / ((2 + β) * (1 + β))) / ((n : ℝ) + 1) ^ 2 := by
  rw [PositiveLinearMap.centralMoment_two, fracAlphaBernsteinKantorovichOp_sq hn,
    fracAlphaBernsteinKantorovichOp_id, fracAlphaBernsteinKantorovichOp_one,
    ContinuousMap.one_apply]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hb1_pos : (0 : ℝ) < β + 1 := by linarith
  have hb2_pos : (0 : ℝ) < 2 + β := by linarith
  field_simp [hn_pos.ne', hn1_pos.ne', hb1_pos.ne', hb2_pos.ne',
    (show (1 + β) ≠ 0 by linarith)]
  ring

/-- Fourth central moment localization bound for $K_{n, \alpha}^\beta$:
$K_{n, \alpha}^\beta((t - x)^4; x) \le \frac{600}{(n + 1)^2}$ for all $n \in \mathbb{N}$. -/
theorem fracAlphaBernsteinKantorovichOp_centralMoment_four_le (n : ℕ) (α β : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (x : unitInterval) :
    (fracAlphaBernsteinKantorovichOp n α β hα0 hα1 hβ0).centralMoment 4 x ≤
      600 / ((n : ℝ) + 1) ^ 2 := by
  let L := fracAlphaBernsteinKantorovichOp n α β hα0 hα1 hβ0
  have hf_eq : (ContinuousMap.restrict unitInterval (.id ℝ) - .const _ (x : ℝ)) ^ 4 =
      ⟨fun u ↦ ((u : ℝ) - (x : ℝ)) ^ 4, by fun_prop⟩ := by
    ext u; simp
  rw [PositiveLinearMap.centralMoment_def, hf_eq]
  have heval := fracAlphaBernsteinKantorovichOp_apply_ext n α β hα0 hα1 hβ0
    (fun u ↦ (u - (x : ℝ)) ^ 4) (by fun_prop) x
  rw [heval]
  have hcauch : ∀ a b : ℝ, (a + b) ^ 4 ≤ 8 * a ^ 4 + 8 * b ^ 4 := fun a b ↦ by
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (a - b), sq_nonneg (a + b),
      sq_nonneg (a * (a - b)), sq_nonneg (b * (a - b))]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcell : ∀ k ≤ n,
      Real.Gamma (β + 1) / Real.Gamma β *
        (∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * (((k : ℝ) + t) / ((n : ℝ) + 1) - (x : ℝ)) ^ 4) ≤
      (8 * ((k : ℝ) - (n : ℝ) * (x : ℝ)) ^ 4 + 8) / ((n : ℝ) + 1) ^ 4 := fun k _ ↦ by
    let Ck : ℝ := (8 * ((k : ℝ) - (n : ℝ) * (x : ℝ)) ^ 4 + 8) / ((n : ℝ) + 1) ^ 4
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
        (((k : ℝ) + t) / ((n : ℝ) + 1) - (x : ℝ)) ^ 4 ≤ Ck := fun t ht ↦ by
      have hnum : ((k : ℝ) + t) / ((n : ℝ) + 1) - (x : ℝ) =
          (((k : ℝ) - (n : ℝ) * (x : ℝ)) + (t - (x : ℝ))) / ((n : ℝ) + 1) := by
        field_simp [hn1.ne']; ring
      have htx : |t - (x : ℝ)| ≤ 1 :=
        abs_le.mpr ⟨by linarith [ht.1, x.2.2], by linarith [ht.2, x.2.1]⟩
      have htx4 : (t - (x : ℝ)) ^ 4 ≤ 1 := by
        calc (t - (x : ℝ)) ^ 4
            = |t - (x : ℝ)| ^ 4 := ((even_iff_two_dvd.mpr ⟨2, rfl⟩).pow_abs _).symm
          _ ≤ 1 := pow_le_one₀ (abs_nonneg _) htx
      rw [hnum, div_pow]
      exact div_le_div_of_nonneg_right
        ((hcauch _ _).trans (by linarith)) (by positivity)
    have hdiff_nn : 0 ≤ Real.Gamma (β + 1) / Real.Gamma β *
        ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) *
          (Ck - (((k : ℝ) + t) / ((n : ℝ) + 1) - (x : ℝ)) ^ 4) :=
      fracKernel_integral_nonneg hβ0 fun t ht ↦ sub_nonneg.mpr (hpt t ht)
    have i1' : IntervalIntegrable (fun t : ℝ ↦ Ck * (1 - t) ^ (β - 1)) volume 0 1 := by
      simpa [mul_comm] using intervalIntegrable_one_sub_rpow_mul hβ0
        (g := fun _ ↦ Ck) continuousOn_const
    have i2 := intervalIntegrable_one_sub_rpow_mul hβ0
      (g := fun t ↦ (((k : ℝ) + t) / ((n : ℝ) + 1) - (x : ℝ)) ^ 4) (by fun_prop)
    have hsub_eq : (fun t : ℝ ↦ (1 - t) ^ (β - 1) *
        (Ck - (((k : ℝ) + t) / ((n : ℝ) + 1) - (x : ℝ)) ^ 4)) =
        fun t ↦ Ck * (1 - t) ^ (β - 1) -
          (1 - t) ^ (β - 1) * (((k : ℝ) + t) / ((n : ℝ) + 1) - (x : ℝ)) ^ 4 := by
      ext t; ring
    rw [hsub_eq, intervalIntegral.integral_sub i1' i2, intervalIntegral.integral_const_mul,
      mul_sub, show Real.Gamma (β + 1) / Real.Gamma β *
        (Ck * ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1)) =
        Ck * (Real.Gamma (β + 1) / Real.Gamma β * ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1)) by ring,
      fracKernel_moment_zero hβ0, mul_one] at hdiff_nn
    linarith
  calc ∑ k ∈ Finset.range (n + 1), alphaBernsteinBasis n k α x *
        (Real.Gamma (β + 1) / Real.Gamma β *
          ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * (((k : ℝ) + t) / ((n : ℝ) + 1) - (x : ℝ)) ^ 4)
      ≤ ∑ k ∈ Finset.range (n + 1), alphaBernsteinBasis n k α x *
          ((8 * ((k : ℝ) - (n : ℝ) * (x : ℝ)) ^ 4 + 8) / ((n : ℝ) + 1) ^ 4) :=
        Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
          (hcell k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
          (alphaBernsteinBasis_nonneg n k hα0 hα1 x)
    _ = (8 * (∑ k ∈ Finset.range (n + 1),
          ((k : ℝ) - (n : ℝ) * (x : ℝ)) ^ 4 * alphaBernsteinBasis n k α x) +
        8 * (∑ k ∈ Finset.range (n + 1), alphaBernsteinBasis n k α x)) / ((n : ℝ) + 1) ^ 4 := by
        rw [add_div, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ (8 * (24 * ((n : ℝ) ^ 2 + (n : ℝ) + 1)) + 8 * 1) / ((n : ℝ) + 1) ^ 4 := by
        rw [sum_alphaBernsteinBasis]
        exact div_le_div_of_nonneg_right
          (by linarith [sum_fourth_central_alphaBernsteinBasis_le n hα0 hα1 x]) (by positivity)
    _ ≤ 600 / ((n : ℝ) + 1) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith [sq_nonneg (n : ℝ), pow_nonneg hn_nn 3, pow_nonneg hn_nn 4]

/-- Degree-$1$ second moment $K_{1, \alpha}^\beta(e_2; x) =
\frac{x}{4} + \frac{x}{2(\beta + 1)} + \frac{1}{2(2 + \beta)(1 + \beta)}$ for all
$\alpha \in [0, 1]$ and $\beta > 0$. -/
theorem fracAlphaBernsteinKantorovichOp_sq_deg_one (α β : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (x : unitInterval) :
    fracAlphaBernsteinKantorovichOp 1 α β hα0 hα1 hβ0
        (ContinuousMap.restrict unitInterval (.id ℝ) ^ 2) x =
      (x : ℝ) / 4 + (x : ℝ) / (2 * (β + 1)) + 1 / (2 * (2 + β) * (1 + β)) := by
  have hf_eq : ContinuousMap.restrict unitInterval (.id ℝ) ^ 2 =
      ⟨fun u ↦ (u : ℝ) ^ 2,
        (continuousOn_id.pow 2).comp_continuous continuous_subtype_val Subtype.prop⟩ := by
    ext u; rfl
  rw [hf_eq, fracAlphaBernsteinKantorovichOp_apply_ext 1 α β hα0 hα1 hβ0 (fun u ↦ u ^ 2)
    (continuousOn_id.pow 2) x, Finset.sum_range_succ, Finset.sum_range_one,
    fracKernel_cell_moment_two hβ0 1 0, fracKernel_cell_moment_two hβ0 1 1,
    (alphaBernsteinBasis_one_deg α x).1, (alphaBernsteinBasis_one_deg α x).2]
  have hb1 : β + 1 ≠ 0 := by linarith
  have hb2 : β + 2 ≠ 0 := by linarith
  have h1b : 1 + β ≠ 0 := by linarith
  have h2b : 2 + β ≠ 0 := by linarith
  field_simp [hb1, hb2, h1b, h2b]
  ring

/-- Uniform convergence $K_{n, \alpha}^\beta(f) \to f$ on $[0, 1]$ as $n \to \infty$ for all
$\alpha \in [0, 1]$, $\beta > 0$, and $f \in C([0, 1], \mathbb{R})$ (`main.tex:63-66`). -/
theorem tendsto_fracAlphaBernsteinKantorovichOp (α β : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (f : C(unitInterval, ℝ)) :
    Tendsto (fun n ↦ fracAlphaBernsteinKantorovichOp n α β hα0 hα1 hβ0 f) atTop (𝓝 f) := by
  let L : ℕ → C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ) :=
    fun n ↦ fracAlphaBernsteinKantorovichOp n α β hα0 hα1 hβ0
  refine PositiveLinearMap.tendsto_of_tendsto_one_and_dist_sq L ?_ ?_ f
  · simp [L]
  · have hzero : Tendsto (fun n : ℕ ↦ (25 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero (fun n ↦ Real.sSup_nonneg ?_) (fun n ↦ Real.sSup_le ?_ (by positivity))
      hzero
    · rintro _ ⟨x, rfl⟩
      exact (L n).map_nonneg (ContinuousMap.le_def.mpr fun _ ↦ sq_nonneg _) x
    · rintro _ ⟨x, rfl⟩
      have hd_eq : (⟨fun t : unitInterval ↦ dist t x ^ 2, by fun_prop⟩ : C(unitInterval, ℝ)) =
          (ContinuousMap.restrict unitInterval (.id ℝ) - .const _ (x : ℝ)) ^ 2 := by
        ext t
        simp [Subtype.dist_eq, Real.dist_eq, sq_abs]
      dsimp only
      rw [hd_eq]
      let d : C(unitInterval, ℝ) :=
        ContinuousMap.restrict unitInterval (.id ℝ) - .const _ (x : ℝ)
      have hcs := (L n).apply_mul_sq_le (d ^ 2) 1 x
      rw [mul_one, one_pow, fracAlphaBernsteinKantorovichOp_one, ContinuousMap.one_apply,
        mul_one, show (d ^ 2) ^ 2 = d ^ 4 by ext t; simp; ring] at hcs
      have h4 := fracAlphaBernsteinKantorovichOp_centralMoment_four_le n α β hα0 hα1 hβ0 x
      rw [PositiveLinearMap.centralMoment_def] at h4
      have hsq : (L n (d ^ 2) x) ^ 2 ≤ (25 / ((n : ℝ) + 1)) ^ 2 :=
        hcs.trans (h4.trans (by
          rw [div_pow]
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)))
      have hnn : 0 ≤ L n (d ^ 2) x :=
        (L n).map_nonneg (ContinuousMap.le_def.mpr fun _ ↦ sq_nonneg _) x
      simpa [Real.sqrt_sq hnn, Real.sqrt_sq (by positivity : 0 ≤ 25 / ((n : ℝ) + 1))] using
        Real.sqrt_le_sqrt hsq

end UnivariateKantorovich

/-! ### Section 2: Affine-Preserving Operators $A_{n, \alpha}^\beta$ -/

section AffinePreservingKantorovich

/-- Affine-preserving scaling factor $a_{n, k}(\beta) =
\frac{k (n + 1) (\beta + 1)}{n [k (\beta + 1) + 1]}$ (`main.tex:297-302`, derived from Eq. (2) on
`main.tex:300`; see `README.md` `## Formalization Notes` and
`literal_affineScaleFactor_fails_moment_eq2` for the printed $k(\beta) + 1$ denominator). -/
noncomputable def affineScaleFactor (n k : ℕ) (β : ℝ) : ℝ :=
  if n = 0 then 0
  else ((k : ℝ) * ((n : ℝ) + 1) * (β + 1)) / ((n : ℝ) * ((k : ℝ) * (β + 1) + 1))

/-- Scaled cell evaluation point $a_{n, k}(\beta) \frac{k + t}{n + 1} \in [0, 2]$ for $k \le n$,
$\beta > 0$, and $t \in [0, 1]$ (`main.tex:294-296`; see `README.md` `## Formalization Notes` and
`affineScaledArg_gt_one_at_top_cell` for the top-cell exit from $[0, 1]$). -/
lemma affineScaledArg_mem_Icc_two {n k : ℕ} (hk : k ≤ n) {β : ℝ} (hβ0 : 0 < β)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    affineScaleFactor n k β * (((k : ℝ) + t) / ((n : ℝ) + 1)) ∈ Icc (0 : ℝ) 2 := by
  unfold affineScaleFactor
  split_ifs with hn0
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hb1_pos : (0 : ℝ) < β + 1 := by linarith
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
    have hden_pos : 0 < (n : ℝ) * ((k : ℝ) * (β + 1) + 1) := by positivity
    have hkt_nn : 0 ≤ (k : ℝ) + t := by linarith [ht.1]
    refine ⟨div_nonneg (by positivity) hden_pos.le |> fun h ↦
      mul_nonneg h (div_nonneg hkt_nn hn1_pos.le), ?_⟩
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk0)
      have heq : ((k : ℝ) * ((n : ℝ) + 1) * (β + 1)) / ((n : ℝ) * ((k : ℝ) * (β + 1) + 1)) *
          (((k : ℝ) + t) / ((n : ℝ) + 1)) =
          ((k : ℝ) * (β + 1) * ((k : ℝ) + t)) / ((n : ℝ) * ((k : ℝ) * (β + 1) + 1)) := by
        field_simp [hn1_pos.ne', hden_pos.ne']
      rw [heq, div_le_iff₀ hden_pos]
      have hkt : (k : ℝ) + t ≤ 2 * (k : ℝ) := by linarith [ht.2]
      have h1 : (k : ℝ) * (β + 1) * ((k : ℝ) + t) ≤ (k : ℝ) * (β + 1) * (2 * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hkt (by positivity)
      have h2 : (k : ℝ) * (β + 1) * (2 * (k : ℝ)) ≤ 2 * ((n : ℝ) * ((k : ℝ) * (β + 1) + 1)) := by
        nlinarith [mul_le_mul_of_nonneg_right hkn (show 0 ≤ 2 * ((k : ℝ) * (β + 1)) by positivity)]
      linarith

/-- Projected affine-preserving cell point in $[0, 2]$. -/
noncomputable def affineCellPt (n k : ℕ) (β t : ℝ) : Icc (0 : ℝ) 2 :=
  Set.projIcc 0 2 (by norm_num) (affineScaleFactor n k β * (((k : ℝ) + t) / ((n : ℝ) + 1)))

/-- Coercion of `affineCellPt` when $k \le n$, $\beta > 0$, and $t \in [0, 1]$. -/
lemma coe_affineCellPt {n k : ℕ} (hk : k ≤ n) {β : ℝ} (hβ0 : 0 < β)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (affineCellPt n k β t : ℝ) = affineScaleFactor n k β * (((k : ℝ) + t) / ((n : ℝ) + 1)) :=
  congr_arg Subtype.val (Set.projIcc_of_mem (by norm_num) (affineScaledArg_mem_Icc_two hk hβ0 ht))

private lemma continuous_affineCellPt (n k : ℕ) (β : ℝ) :
    Continuous (affineCellPt n k β) :=
  continuous_projIcc.comp (by fun_prop)

/-- Affine-preserving fractional $\alpha$-Bernstein–Kantorovich operator
$A_{n, \alpha}^\beta : C([0, 2], \mathbb{R}) \to_p C([0, 1], \mathbb{R})$ (Section 2, Eq. (2.1),
L294–302). -/
noncomputable def affineFracKantorovichOp (n : ℕ) (α β : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 < β) :
    C(Icc (0 : ℝ) 2, ℝ) →ₚ[ℝ] C(unitInterval, ℝ) :=
  PositiveLinearMap.mk₀
    { toFun := fun f ↦
        ⟨fun x ↦ ∑ k ∈ Finset.range (n + 1),
            alphaBernsteinBasis n k α x *
              (Real.Gamma (β + 1) / Real.Gamma β *
                ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * f (affineCellPt n k β t)),
          by
            have hc : ∀ k, Continuous (fun x : unitInterval ↦ alphaBernsteinBasis n k α x) :=
              fun k ↦ (alphaBernsteinBasisPoly n k α).continuous.comp continuous_subtype_val
            fun_prop⟩
      map_add' := fun f g ↦ by
        ext x
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hf := intervalIntegrable_one_sub_rpow_mul hβ0
          (g := fun t ↦ f (affineCellPt n k β t))
          (f.continuous.comp (continuous_affineCellPt n k β)).continuousOn
        have hg := intervalIntegrable_one_sub_rpow_mul hβ0
          (g := fun t ↦ g (affineCellPt n k β t))
          (g.continuous.comp (continuous_affineCellPt n k β)).continuousOn
        simp_rw [mul_add]
        rw [intervalIntegral.integral_add hf hg]; ring
      map_smul' := fun c f ↦ by
        ext x
        simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsm : (fun t : ℝ ↦ (1 - t) ^ (β - 1) * (c * f (affineCellPt n k β t))) =
            fun t ↦ c * ((1 - t) ^ (β - 1) * f (affineCellPt n k β t)) := by
          ext t; ring
        rw [hsm, intervalIntegral.integral_const_mul]; ring }
    fun f hf ↦ ContinuousMap.le_def.mpr fun x ↦ by
      change 0 ≤ ∑ k ∈ Finset.range (n + 1),
        alphaBernsteinBasis n k α x *
          (Real.Gamma (β + 1) / Real.Gamma β *
            ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * f (affineCellPt n k β t))
      refine Finset.sum_nonneg fun k _ ↦
        mul_nonneg (alphaBernsteinBasis_nonneg n k hα0 hα1 x) ?_
      exact fracKernel_integral_nonneg hβ0 fun t _ ↦ hf _

/-- Pointwise evaluation of `affineFracKantorovichOp` (Section 2, Eq. (2.1)). -/
lemma affineFracKantorovichOp_apply (n : ℕ) (α β : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (f : C(Icc (0 : ℝ) 2, ℝ)) (x : unitInterval) :
    affineFracKantorovichOp n α β hα0 hα1 hβ0 f x =
      ∑ k ∈ Finset.range (n + 1),
        alphaBernsteinBasis n k α x *
          (Real.Gamma (β + 1) / Real.Gamma β *
            ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * f (affineCellPt n k β t)) := rfl

/-- Evaluation of `affineFracKantorovichOp` on the restriction of $F : \mathbb{R} \to
\mathbb{R}$ to $[0, 2]$. -/
lemma affineFracKantorovichOp_apply_ext (n : ℕ) (α β : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (F : ℝ → ℝ) (hF : ContinuousOn F (Icc 0 2))
    (x : unitInterval) :
    affineFracKantorovichOp n α β hα0 hα1 hβ0
        ⟨fun u ↦ F u, hF.comp_continuous continuous_subtype_val Subtype.prop⟩ x =
      ∑ k ∈ Finset.range (n + 1),
        alphaBernsteinBasis n k α x *
          (Real.Gamma (β + 1) / Real.Gamma β *
            ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) *
              F (affineScaleFactor n k β * (((k : ℝ) + t) / ((n : ℝ) + 1)))) := by
  rw [affineFracKantorovichOp_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  congr 2
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  simp [coe_affineCellPt hkn hβ0 ht]

end AffinePreservingKantorovich

/-! ### Section 3: Bivariate Operators $K_{n, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2}$ -/

section BivariateKantorovich

/-- Bivariate cell integral functional
$$\mathcal{I}_{n, m, k, j}^{\beta_1, \beta_2}(f) =
\frac{\Gamma(\beta_1 + 1)\Gamma(\beta_2 + 1)}{\Gamma(\beta_1)\Gamma(\beta_2)}
\int_0^1 (1 - t)^{\beta_1 - 1} \Bigl(\int_0^1 (1 - s)^{\beta_2 - 1}
f\Bigl(\frac{k + t}{n + 1}, \frac{j + s}{m + 1}\Bigr)\,ds\Bigr)\,dt.$$ -/
noncomputable def bivariateCellIntegral (n m k j : ℕ) (β₁ β₂ : ℝ)
    (f : C(unitInterval × unitInterval, ℝ)) : ℝ :=
  (Real.Gamma (β₁ + 1) / Real.Gamma β₁) * (Real.Gamma (β₂ + 1) / Real.Gamma β₂) *
    ∫ t in (0 : ℝ)..1, (1 - t) ^ (β₁ - 1) *
      ∫ s in (0 : ℝ)..1, (1 - s) ^ (β₂ - 1) *
        f (kantorovichCellPt n k t, kantorovichCellPt m j s)

private lemma continuous_innerCellIntegral {β₂ : ℝ} (hβ₂ : 0 < β₂) (n m k j : ℕ)
    (f : C(unitInterval × unitInterval, ℝ)) :
    Continuous (fun t : ℝ ↦ ∫ s in (0 : ℝ)..1, (1 - s) ^ (β₂ - 1) *
      f (kantorovichCellPt n k t, kantorovichCellPt m j s)) := by
  let g : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..1, (1 - s) ^ (β₂ - 1) *
    f (kantorovichCellPt n k t, kantorovichCellPt m j s)
  have hG : 0 < Real.Gamma (β₂ + 1) / Real.Gamma β₂ :=
    div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos hβ₂)
  have huc_f : UniformContinuous f :=
    CompactSpace.uniformContinuous_of_continuous f.continuous
  have hc_pt : Continuous (kantorovichCellPt n k) := continuous_kantorovichCellPt n k
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let η : ℝ := (ε / 2) * (Real.Gamma (β₂ + 1) / Real.Gamma β₂)
  have hη : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁, hfδ⟩ := Metric.uniformContinuous_iff.mp huc_f η hη
  obtain ⟨δ, hδ, hptδ⟩ := Metric.continuousAt_iff.mp (hc_pt.continuousAt (x := t₀)) δ₁ hδ₁
  refine ⟨δ, hδ, fun {t} ht ↦ ?_⟩
  have hpt_lt : dist (kantorovichCellPt n k t) (kantorovichCellPt n k t₀) < δ₁ := hptδ ht
  have hf_bound : ∀ s ∈ Icc (0 : ℝ) 1,
      |f (kantorovichCellPt n k t, kantorovichCellPt m j s) -
        f (kantorovichCellPt n k t₀, kantorovichCellPt m j s)| ≤ η := fun s _ ↦ by
    have hd : dist (kantorovichCellPt n k t, kantorovichCellPt m j s)
        (kantorovichCellPt n k t₀, kantorovichCellPt m j s) < δ₁ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hpt_lt
    exact (Real.dist_eq _ _ ▸ hfδ hd).le
  have i_t := intervalIntegrable_one_sub_rpow_mul hβ₂
    (g := fun s ↦ f (kantorovichCellPt n k t, kantorovichCellPt m j s))
    (f.continuous.comp ((continuous_const (y := kantorovichCellPt n k t)).prodMk
      (continuous_kantorovichCellPt m j))).continuousOn
  have i_t0 := intervalIntegrable_one_sub_rpow_mul hβ₂
    (g := fun s ↦ f (kantorovichCellPt n k t₀, kantorovichCellPt m j s))
    (f.continuous.comp ((continuous_const (y := kantorovichCellPt n k t₀)).prodMk
      (continuous_kantorovichCellPt m j))).continuousOn
  have i_const : IntervalIntegrable (fun s : ℝ ↦ η * (1 - s) ^ (β₂ - 1)) volume 0 1 := by
    simpa [mul_comm] using intervalIntegrable_one_sub_rpow_mul hβ₂
      (g := fun _ ↦ η) continuousOn_const
  have hdiff_eq : g t - g t₀ = ∫ s in (0 : ℝ)..1, (1 - s) ^ (β₂ - 1) *
      (f (kantorovichCellPt n k t, kantorovichCellPt m j s) -
        f (kantorovichCellPt n k t₀, kantorovichCellPt m j s)) := by
    dsimp [g]
    rw [← intervalIntegral.integral_sub i_t i_t0]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  have i_diff : IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ (β₂ - 1) *
      (f (kantorovichCellPt n k t, kantorovichCellPt m j s) -
        f (kantorovichCellPt n k t₀, kantorovichCellPt m j s))) volume 0 1 := by
    refine (i_t.sub i_t0).congr ?_
    intro s _; simp [mul_sub]
  have hupper : Real.Gamma (β₂ + 1) / Real.Gamma β₂ * (g t - g t₀) ≤ η := by
    have hnn := fracKernel_integral_nonneg hβ₂ (g := fun s ↦
      η - (f (kantorovichCellPt n k t, kantorovichCellPt m j s) -
        f (kantorovichCellPt n k t₀, kantorovichCellPt m j s)))
      fun s hs ↦ by linarith [(le_abs_self _).trans (hf_bound s hs)]
    have hsub : (fun s : ℝ ↦ (1 - s) ^ (β₂ - 1) *
        (η - (f (kantorovichCellPt n k t, kantorovichCellPt m j s) -
          f (kantorovichCellPt n k t₀, kantorovichCellPt m j s)))) =
        fun s ↦ η * (1 - s) ^ (β₂ - 1) - (1 - s) ^ (β₂ - 1) *
          (f (kantorovichCellPt n k t, kantorovichCellPt m j s) -
            f (kantorovichCellPt n k t₀, kantorovichCellPt m j s)) := by
      ext s; ring
    rw [hsub, intervalIntegral.integral_sub i_const i_diff,
      intervalIntegral.integral_const_mul] at hnn
    rw [hdiff_eq]
    have hm0 := fracKernel_moment_zero hβ₂
    nlinarith
  have hlower : -η ≤ Real.Gamma (β₂ + 1) / Real.Gamma β₂ * (g t - g t₀) := by
    have hnn := fracKernel_integral_nonneg hβ₂ (g := fun s ↦
      η + (f (kantorovichCellPt n k t, kantorovichCellPt m j s) -
        f (kantorovichCellPt n k t₀, kantorovichCellPt m j s)))
      fun s hs ↦ by linarith [(neg_abs_le _).trans' (neg_le_neg (hf_bound s hs))]
    have hadd : (fun s : ℝ ↦ (1 - s) ^ (β₂ - 1) *
        (η + (f (kantorovichCellPt n k t, kantorovichCellPt m j s) -
          f (kantorovichCellPt n k t₀, kantorovichCellPt m j s)))) =
        fun s ↦ η * (1 - s) ^ (β₂ - 1) + (1 - s) ^ (β₂ - 1) *
          (f (kantorovichCellPt n k t, kantorovichCellPt m j s) -
            f (kantorovichCellPt n k t₀, kantorovichCellPt m j s)) := by
      ext s; ring
    rw [hadd, intervalIntegral.integral_add i_const i_diff,
      intervalIntegral.integral_const_mul] at hnn
    rw [hdiff_eq]
    have hm0 := fracKernel_moment_zero hβ₂
    nlinarith
  have habs_mul : |Real.Gamma (β₂ + 1) / Real.Gamma β₂ * (g t - g t₀)| ≤ η :=
    abs_le.mpr ⟨hlower, hupper⟩
  rw [abs_mul, abs_of_pos hG] at habs_mul
  have habs : |g t - g t₀| ≤ ε / 2 := by
    have h1 : Real.Gamma (β₂ + 1) / Real.Gamma β₂ * |g t - g t₀| ≤
        Real.Gamma (β₂ + 1) / Real.Gamma β₂ * (ε / 2) := by
      dsimp [η] at habs_mul; linarith
    exact le_of_mul_le_mul_left h1 hG
  rw [Real.dist_eq]
  linarith

private lemma bivariateCellIntegral_add {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (n m k j : ℕ) (f g : C(unitInterval × unitInterval, ℝ)) :
    bivariateCellIntegral n m k j β₁ β₂ (f + g) =
      bivariateCellIntegral n m k j β₁ β₂ f + bivariateCellIntegral n m k j β₁ β₂ g := by
  unfold bivariateCellIntegral
  have hin : ∀ t : ℝ,
      (∫ s in (0 : ℝ)..1, (1 - s) ^ (β₂ - 1) *
        (f + g) (kantorovichCellPt n k t, kantorovichCellPt m j s)) =
      (∫ s in (0 : ℝ)..1, (1 - s) ^ (β₂ - 1) *
        f (kantorovichCellPt n k t, kantorovichCellPt m j s)) +
      (∫ s in (0 : ℝ)..1, (1 - s) ^ (β₂ - 1) *
        g (kantorovichCellPt n k t, kantorovichCellPt m j s)) := fun t ↦ by
    have hf := intervalIntegrable_one_sub_rpow_mul hβ₂
      (g := fun s ↦ f (kantorovichCellPt n k t, kantorovichCellPt m j s))
      (f.continuous.comp ((continuous_const (y := kantorovichCellPt n k t)).prodMk
        (continuous_kantorovichCellPt m j))).continuousOn
    have hg := intervalIntegrable_one_sub_rpow_mul hβ₂
      (g := fun s ↦ g (kantorovichCellPt n k t, kantorovichCellPt m j s))
      (g.continuous.comp ((continuous_const (y := kantorovichCellPt n k t)).prodMk
        (continuous_kantorovichCellPt m j))).continuousOn
    have hsum : (fun s ↦ (1 - s) ^ (β₂ - 1) *
        (f + g) (kantorovichCellPt n k t, kantorovichCellPt m j s)) =
        fun s ↦ (1 - s) ^ (β₂ - 1) * f (kantorovichCellPt n k t, kantorovichCellPt m j s) +
          (1 - s) ^ (β₂ - 1) * g (kantorovichCellPt n k t, kantorovichCellPt m j s) := by
      ext s; simp [mul_add]
    rw [hsum, intervalIntegral.integral_add hf hg]
  simp_rw [hin, mul_add]
  have hf_out := intervalIntegrable_one_sub_rpow_mul hβ₁
    (continuous_innerCellIntegral hβ₂ n m k j f).continuousOn
  have hg_out := intervalIntegrable_one_sub_rpow_mul hβ₁
    (continuous_innerCellIntegral hβ₂ n m k j g).continuousOn
  rw [intervalIntegral.integral_add hf_out hg_out, mul_add]

private lemma bivariateCellIntegral_smul (n m k j : ℕ) (β₁ β₂ c : ℝ)
    (f : C(unitInterval × unitInterval, ℝ)) :
    bivariateCellIntegral n m k j β₁ β₂ (c • f) =
      c * bivariateCellIntegral n m k j β₁ β₂ f := by
  unfold bivariateCellIntegral
  have hin : ∀ t : ℝ,
      (∫ s in (0 : ℝ)..1, (1 - s) ^ (β₂ - 1) *
        (c • f) (kantorovichCellPt n k t, kantorovichCellPt m j s)) =
      c * ∫ s in (0 : ℝ)..1, (1 - s) ^ (β₂ - 1) *
        f (kantorovichCellPt n k t, kantorovichCellPt m j s) := fun t ↦ by
    have hsm : (fun s ↦ (1 - s) ^ (β₂ - 1) *
        (c • f) (kantorovichCellPt n k t, kantorovichCellPt m j s)) =
        fun s ↦ c * ((1 - s) ^ (β₂ - 1) *
          f (kantorovichCellPt n k t, kantorovichCellPt m j s)) := by
      ext s; simp [smul_eq_mul]; ring
    rw [hsm, intervalIntegral.integral_const_mul]
  simp_rw [hin, show ∀ t : ℝ, (1 - t) ^ (β₁ - 1) *
    (c * ∫ s in (0 : ℝ)..1, (1 - s) ^ (β₂ - 1) *
      f (kantorovichCellPt n k t, kantorovichCellPt m j s)) =
    c * ((1 - t) ^ (β₁ - 1) * ∫ s in (0 : ℝ)..1, (1 - s) ^ (β₂ - 1) *
      f (kantorovichCellPt n k t, kantorovichCellPt m j s)) from fun _ ↦ by ring,
    intervalIntegral.integral_const_mul]
  ring

private lemma bivariateCellIntegral_nonneg {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (n m k j : ℕ) {f : C(unitInterval × unitInterval, ℝ)} (hf : 0 ≤ f) :
    0 ≤ bivariateCellIntegral n m k j β₁ β₂ f := by
  unfold bivariateCellIntegral
  have hG2 : 0 ≤ Real.Gamma (β₂ + 1) / Real.Gamma β₂ :=
    div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.Gamma_pos_of_pos hβ₂).le
  rw [mul_assoc]
  refine mul_nonneg (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
    (Real.Gamma_pos_of_pos hβ₁).le) (mul_nonneg hG2 ?_)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_nonneg measurableSet_Ioo fun t ht ↦
    mul_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.2).le _) ?_
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦
    mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (hf _)

/-- Bivariate fractional $\alpha$-Bernstein–Kantorovich operator
$K_{n, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2} : C(I^2, \mathbb{R}) \to_p C(I^2, \mathbb{R})$
(Section 3, Eq. (3.1), L340–344). -/
noncomputable def bivariateFracKantorovichOp (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    C(unitInterval × unitInterval, ℝ) →ₚ[ℝ] C(unitInterval × unitInterval, ℝ) :=
  PositiveLinearMap.mk₀
    { toFun := fun f ↦
        ⟨fun p ↦ ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
            alphaBernsteinBasis n k α₁ p.1 * alphaBernsteinBasis m j α₂ p.2 *
              bivariateCellIntegral n m k j β₁ β₂ f,
          by
            have hc1 : ∀ k, Continuous (fun p : unitInterval × unitInterval ↦
                alphaBernsteinBasis n k α₁ p.1) := fun k ↦
              (alphaBernsteinBasisPoly n k α₁).continuous.comp
                (continuous_subtype_val.comp continuous_fst)
            have hc2 : ∀ j, Continuous (fun p : unitInterval × unitInterval ↦
                alphaBernsteinBasis m j α₂ p.2) := fun j ↦
              (alphaBernsteinBasisPoly m j α₂).continuous.comp
                (continuous_subtype_val.comp continuous_snd)
            fun_prop⟩
      map_add' := fun f g ↦ by
        ext p
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [bivariateCellIntegral_add hβ₁ hβ₂]; ring
      map_smul' := fun c f ↦ by
        ext p
        simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [bivariateCellIntegral_smul]; ring }
    fun f hf ↦ ContinuousMap.le_def.mpr fun p ↦ by
      change 0 ≤ ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        alphaBernsteinBasis n k α₁ p.1 * alphaBernsteinBasis m j α₂ p.2 *
          bivariateCellIntegral n m k j β₁ β₂ f
      refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg (alphaBernsteinBasis_nonneg n k hα₁0 hα₁1 p.1)
          (alphaBernsteinBasis_nonneg m j hα₂0 hα₂1 p.2))
          (bivariateCellIntegral_nonneg hβ₁ hβ₂ n m k j hf)

/-- Pointwise evaluation of `bivariateFracKantorovichOp` (Section 3, Eq. (3.1)). -/
lemma bivariateFracKantorovichOp_apply (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (f : C(unitInterval × unitInterval, ℝ)) (p : unitInterval × unitInterval) :
    bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f p =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        alphaBernsteinBasis n k α₁ p.1 * alphaBernsteinBasis m j α₂ p.2 *
          bivariateCellIntegral n m k j β₁ β₂ f := rfl

/-- Tensor-product factorization of `bivariateFracKantorovichOp` on separable functions
$(t, s) \mapsto u(t)\, v(s)$:
$$K_{n, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2}(u \otimes v; x, y) =
K_{n, \alpha_1}^{\beta_1}(u; x) \cdot K_{m, \alpha_2}^{\beta_2}(v; y).$$ -/
theorem bivariateFracKantorovichOp_tensor (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (u v : C(unitInterval, ℝ)) (p : unitInterval × unitInterval) :
    bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
        ⟨fun q ↦ u q.1 * v q.2, by fun_prop⟩ p =
      fracAlphaBernsteinKantorovichOp n α₁ β₁ hα₁0 hα₁1 hβ₁ u p.1 *
        fracAlphaBernsteinKantorovichOp m α₂ β₂ hα₂0 hα₂1 hβ₂ v p.2 := by
  rw [bivariateFracKantorovichOp_apply, fracAlphaBernsteinKantorovichOp_apply,
    fracAlphaBernsteinKantorovichOp_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  unfold bivariateCellIntegral
  simp only [ContinuousMap.coe_mk]
  have hin : ∀ t : ℝ,
      (∫ s in (0 : ℝ)..1, (1 - s) ^ (β₂ - 1) *
        (u (kantorovichCellPt n k t) * v (kantorovichCellPt m j s))) =
      u (kantorovichCellPt n k t) *
        ∫ s in (0 : ℝ)..1, (1 - s) ^ (β₂ - 1) * v (kantorovichCellPt m j s) := fun t ↦ by
    have hsm : (fun s ↦ (1 - s) ^ (β₂ - 1) *
        (u (kantorovichCellPt n k t) * v (kantorovichCellPt m j s))) =
        fun s ↦ u (kantorovichCellPt n k t) *
          ((1 - s) ^ (β₂ - 1) * v (kantorovichCellPt m j s)) := by
      ext s; ring
    rw [hsm, intervalIntegral.integral_const_mul]
  simp_rw [hin]
  let Iv : ℝ := ∫ s in (0 : ℝ)..1, (1 - s) ^ (β₂ - 1) * v (kantorovichCellPt m j s)
  have hout : (∫ t in (0 : ℝ)..1, (1 - t) ^ (β₁ - 1) * (u (kantorovichCellPt n k t) * Iv)) =
      Iv * ∫ t in (0 : ℝ)..1, (1 - t) ^ (β₁ - 1) * u (kantorovichCellPt n k t) := by
    have hsm : (fun t ↦ (1 - t) ^ (β₁ - 1) * (u (kantorovichCellPt n k t) * Iv)) =
        fun t ↦ Iv * ((1 - t) ^ (β₁ - 1) * u (kantorovichCellPt n k t)) := by
      ext t; ring
    rw [hsm, intervalIntegral.integral_const_mul]
  change alphaBernsteinBasis n k α₁ p.1 * alphaBernsteinBasis m j α₂ p.2 *
      (Real.Gamma (β₁ + 1) / Real.Gamma β₁ * (Real.Gamma (β₂ + 1) / Real.Gamma β₂) *
        ∫ t in (0 : ℝ)..1, (1 - t) ^ (β₁ - 1) * (u (kantorovichCellPt n k t) * Iv)) =
      alphaBernsteinBasis n k α₁ p.1 *
        (Real.Gamma (β₁ + 1) / Real.Gamma β₁ *
          ∫ t in (0 : ℝ)..1, (1 - t) ^ (β₁ - 1) * u (kantorovichCellPt n k t)) *
      (alphaBernsteinBasis m j α₂ p.2 *
        (Real.Gamma (β₂ + 1) / Real.Gamma β₂ * Iv))
  rw [hout]; ring

/-- Reduction of $K_{n, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2}$ at $\beta_1 = \beta_2 = 1$ to
the bivariate $\alpha$-Bernstein–Kantorovich operators (`main.tex:344`):
$$K_{n, m, \alpha_1, \alpha_2}^{1, 1}(f; x, y) = \sum_{k = 0}^n \sum_{j = 0}^m
b_{n, k}^{\alpha_1}(x) b_{m, j}^{\alpha_2}(y) \int_0^1 \int_0^1
f\Bigl(\frac{k + t}{n + 1}, \frac{j + s}{m + 1}\Bigr)\,ds\,dt.$$ -/
theorem bivariateFracKantorovichOp_beta_one_one (n m : ℕ) (α₁ α₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (f : C(unitInterval × unitInterval, ℝ)) (p : unitInterval × unitInterval) :
    bivariateFracKantorovichOp n m α₁ α₂ 1 1 hα₁0 hα₁1 hα₂0 hα₂1 one_pos one_pos f p =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        alphaBernsteinBasis n k α₁ p.1 * alphaBernsteinBasis m j α₂ p.2 *
          ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
            f (kantorovichCellPt n k t, kantorovichCellPt m j s) := by
  rw [bivariateFracKantorovichOp_apply]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  unfold bivariateCellIntegral
  have hG : Real.Gamma ((1 : ℝ) + 1) / Real.Gamma 1 = 1 := by
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
    norm_num
  rw [hG, one_mul, one_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [sub_self, Real.rpow_zero, one_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [Real.rpow_zero, one_mul]

/-- Reduction of $K_{n, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2}$ at
$\alpha_1 = \alpha_2 = \beta_1 = \beta_2 = 1$ to the classical bivariate Bernstein–Kantorovich
operators (`main.tex:344-345`):
$$K_{n, m, 1, 1}^{1, 1}(f; x, y) = \sum_{k = 0}^n \sum_{j = 0}^m p_{n, k}(x) p_{m, j}(y)
\int_0^1 \int_0^1 f\Bigl(\frac{k + t}{n + 1}, \frac{j + s}{m + 1}\Bigr)\,ds\,dt.$$ -/
theorem bivariateFracKantorovichOp_all_one (n m : ℕ)
    (f : C(unitInterval × unitInterval, ℝ)) (p : unitInterval × unitInterval) :
    bivariateFracKantorovichOp n m 1 1 1 1
        zero_le_one le_rfl zero_le_one le_rfl one_pos one_pos f p =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        (bernsteinPolynomial ℝ n k).eval (p.1 : ℝ) *
          (bernsteinPolynomial ℝ m j).eval (p.2 : ℝ) *
          ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
            f (kantorovichCellPt n k t, kantorovichCellPt m j s) := by
  rw [bivariateFracKantorovichOp_beta_one_one]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [alphaBernsteinBasis_one, alphaBernsteinBasis_one]

/-- Tensor-product specialization at $\alpha_1 = \alpha_2 = \beta_1 = \beta_2 = 1$ recovering the
product of classical Bernstein–Kantorovich operators $K_n(u; x)\, K_m(v; y)$ (`main.tex:344-345`).
-/
theorem bivariateFracKantorovichOp_all_one_tensor (n m : ℕ)
    (u v : C(unitInterval, ℝ)) (p : unitInterval × unitInterval) :
    bivariateFracKantorovichOp n m 1 1 1 1
        zero_le_one le_rfl zero_le_one le_rfl one_pos one_pos
        ⟨fun q ↦ u q.1 * v q.2, by fun_prop⟩ p =
      bernsteinKantorovichOp n u p.1 * bernsteinKantorovichOp m v p.2 := by
  rw [bivariateFracKantorovichOp_tensor, fracAlphaBernsteinKantorovichOp_one_one,
    fracAlphaBernsteinKantorovichOp_one_one]

/-- Bivariate coordinate projection $e_{10}(t, s) = t$ on $I^2$. -/
def bivariateCoordX : C(unitInterval × unitInterval, ℝ) :=
  ⟨fun q ↦ (q.1 : ℝ), continuous_subtype_val.comp continuous_fst⟩

/-- Pointwise evaluation of `bivariateCoordX`. -/
@[simp]
lemma bivariateCoordX_apply (q : unitInterval × unitInterval) :
    bivariateCoordX q = (q.1 : ℝ) := rfl

/-- Bivariate coordinate projection $e_{01}(t, s) = s$ on $I^2$. -/
def bivariateCoordY : C(unitInterval × unitInterval, ℝ) :=
  ⟨fun q ↦ (q.2 : ℝ), continuous_subtype_val.comp continuous_snd⟩

/-- Pointwise evaluation of `bivariateCoordY`. -/
@[simp]
lemma bivariateCoordY_apply (q : unitInterval × unitInterval) :
    bivariateCoordY q = (q.2 : ℝ) := rfl

/-- **Lemma 2(1)** (`\label{lemma3}`, Section 3, L348):
$K_{n, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2}(1) = 1$. -/
@[simp]
theorem bivariateFracKantorovichOp_one (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ 1 = 1 := by
  ext p
  have h1 : (1 : C(unitInterval × unitInterval, ℝ)) =
      ⟨fun q ↦ (1 : C(unitInterval, ℝ)) q.1 * (1 : C(unitInterval, ℝ)) q.2, by fun_prop⟩ := by
    ext q; simp
  rw [h1, bivariateFracKantorovichOp_tensor, fracAlphaBernsteinKantorovichOp_one,
    fracAlphaBernsteinKantorovichOp_one]
  simp

/-- **Lemma 2(2)** (`\label{lemma3}`, Section 3, L349):
$K_{n, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2}(e_{10}; x, y) =
\frac{n x}{n + 1} + \frac{1}{(n + 1)(\beta_1 + 1)}$. -/
theorem bivariateFracKantorovichOp_coordX (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (p : unitInterval × unitInterval) :
    bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
        bivariateCoordX p =
      (n : ℝ) * (p.1 : ℝ) / ((n : ℝ) + 1) + 1 / (((n : ℝ) + 1) * (β₁ + 1)) := by
  have heq : bivariateCoordX =
      ⟨fun q ↦ ContinuousMap.restrict unitInterval (.id ℝ) q.1 * (1 : C(unitInterval, ℝ)) q.2,
        by fun_prop⟩ := by
    ext q; simp [bivariateCoordX]
  rw [heq, bivariateFracKantorovichOp_tensor, fracAlphaBernsteinKantorovichOp_id,
    fracAlphaBernsteinKantorovichOp_one]
  simp

/-- **Lemma 2(3)** (`\label{lemma3}`, Section 3, L350):
$K_{n, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2}(e_{01}; x, y) =
\frac{m y}{m + 1} + \frac{1}{(m + 1)(\beta_2 + 1)}$. -/
theorem bivariateFracKantorovichOp_coordY (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (p : unitInterval × unitInterval) :
    bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
        bivariateCoordY p =
      (m : ℝ) * (p.2 : ℝ) / ((m : ℝ) + 1) + 1 / (((m : ℝ) + 1) * (β₂ + 1)) := by
  have heq : bivariateCoordY =
      ⟨fun q ↦ (1 : C(unitInterval, ℝ)) q.1 * ContinuousMap.restrict unitInterval (.id ℝ) q.2,
        by fun_prop⟩ := by
    ext q; simp [bivariateCoordY]
  rw [heq, bivariateFracKantorovichOp_tensor, fracAlphaBernsteinKantorovichOp_one,
    fracAlphaBernsteinKantorovichOp_id]
  simp

/-- **Lemma 2(4)** (`\label{lemma3}`, `main.tex:351-352`, with $n \ge 2$; see `README.md`
`## Formalization Notes` and `bivariateFracKantorovichOp_coordX_sq_counterexample_deg_one` for
$n = 1, \alpha_1 \ne 1$):
$K_{n, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2}(e_{20}; x, y)$. -/
theorem bivariateFracKantorovichOp_coordX_sq {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (p : unitInterval × unitInterval) :
    bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
        (bivariateCoordX ^ 2) p =
      (n : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2 *
          ((p.1 : ℝ) ^ 2 +
            ((n : ℝ) + 2 * (1 - α₁)) / (n : ℝ) ^ 2 * (p.1 : ℝ) * (1 - (p.1 : ℝ))) +
        2 * (n : ℝ) * (p.1 : ℝ) / ((β₁ + 1) * ((n : ℝ) + 1) ^ 2) +
        2 / (((n : ℝ) + 1) ^ 2 * (2 + β₁) * (1 + β₁)) := by
  have heq : bivariateCoordX ^ 2 =
      ⟨fun q ↦ (ContinuousMap.restrict unitInterval (.id ℝ) ^ 2) q.1 *
        (1 : C(unitInterval, ℝ)) q.2, by fun_prop⟩ := by
    ext q; simp [bivariateCoordX]
  rw [heq, bivariateFracKantorovichOp_tensor, fracAlphaBernsteinKantorovichOp_sq hn,
    fracAlphaBernsteinKantorovichOp_one]
  simp

/-- Degree-$1$ first-variable second moment $K_{1, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2}(e_{20};
x, y) = \frac{x}{4} + \frac{x}{2(\beta_1 + 1)} + \frac{1}{2(2 + \beta_1)(1 + \beta_1)}$. -/
theorem bivariateFracKantorovichOp_coordX_sq_deg_one (m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (p : unitInterval × unitInterval) :
    bivariateFracKantorovichOp 1 m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
        (bivariateCoordX ^ 2) p =
      (p.1 : ℝ) / 4 + (p.1 : ℝ) / (2 * (β₁ + 1)) + 1 / (2 * (2 + β₁) * (1 + β₁)) := by
  have heq : bivariateCoordX ^ 2 =
      ⟨fun q ↦ (ContinuousMap.restrict unitInterval (.id ℝ) ^ 2) q.1 *
        (1 : C(unitInterval, ℝ)) q.2, by fun_prop⟩ := by
    ext q; simp [bivariateCoordX]
  rw [heq, bivariateFracKantorovichOp_tensor, fracAlphaBernsteinKantorovichOp_sq_deg_one,
    fracAlphaBernsteinKantorovichOp_one]
  simp

/-- **Lemma 2(5)** (`\label{lemma3}`, `main.tex:353-354`, with $m \ge 2$; see `README.md`
`## Formalization Notes` and `bivariateFracKantorovichOp_coordY_sq_counterexample_deg_one` for
$m = 1, \alpha_2 \ne 1$):
$K_{n, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2}(e_{02}; x, y)$. -/
theorem bivariateFracKantorovichOp_coordY_sq (n : ℕ) {m : ℕ} (hm : 2 ≤ m) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (p : unitInterval × unitInterval) :
    bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
        (bivariateCoordY ^ 2) p =
      (m : ℝ) ^ 2 / ((m : ℝ) + 1) ^ 2 *
          ((p.2 : ℝ) ^ 2 +
            ((m : ℝ) + 2 * (1 - α₂)) / (m : ℝ) ^ 2 * (p.2 : ℝ) * (1 - (p.2 : ℝ))) +
        2 * (m : ℝ) * (p.2 : ℝ) / ((β₂ + 1) * ((m : ℝ) + 1) ^ 2) +
        2 / (((m : ℝ) + 1) ^ 2 * (2 + β₂) * (1 + β₂)) := by
  have heq : bivariateCoordY ^ 2 =
      ⟨fun q ↦ (1 : C(unitInterval, ℝ)) q.1 *
        (ContinuousMap.restrict unitInterval (.id ℝ) ^ 2) q.2, by fun_prop⟩ := by
    ext q; simp [bivariateCoordY]
  rw [heq, bivariateFracKantorovichOp_tensor, fracAlphaBernsteinKantorovichOp_one,
    fracAlphaBernsteinKantorovichOp_sq hm]
  simp

/-- Degree-$1$ second-variable second moment
$K_{n, 1, \alpha_1, \alpha_2}^{\beta_1, \beta_2}(e_{02}; x, y) = \frac{y}{4} +
\frac{y}{2(\beta_2 + 1)} + \frac{1}{2(2 + \beta_2)(1 + \beta_2)}$. -/
theorem bivariateFracKantorovichOp_coordY_sq_deg_one (n : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (p : unitInterval × unitInterval) :
    bivariateFracKantorovichOp n 1 α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
        (bivariateCoordY ^ 2) p =
      (p.2 : ℝ) / 4 + (p.2 : ℝ) / (2 * (β₂ + 1)) + 1 / (2 * (2 + β₂) * (1 + β₂)) := by
  have heq : bivariateCoordY ^ 2 =
      ⟨fun q ↦ (1 : C(unitInterval, ℝ)) q.1 *
        (ContinuousMap.restrict unitInterval (.id ℝ) ^ 2) q.2, by fun_prop⟩ := by
    ext q; simp [bivariateCoordY]
  rw [heq, bivariateFracKantorovichOp_tensor, fracAlphaBernsteinKantorovichOp_one,
    fracAlphaBernsteinKantorovichOp_sq_deg_one]
  simp

/-- Bivariate first-variable second central moment $\delta_{n, \alpha_1, \beta_1}^2(x) =
K_{n, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2}((t - x)^2; x, y)$ (Section 3, Theorem 3, L375). -/
noncomputable def bivariateDeltaSqX (n : ℕ) (α₁ β₁ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hβ₁ : 0 < β₁) (x : unitInterval) : ℝ :=
  (fracAlphaBernsteinKantorovichOp n α₁ β₁ hα₁0 hα₁1 hβ₁).centralMoment 2 x

/-- Definitional unfolding of `bivariateDeltaSqX`. -/
lemma bivariateDeltaSqX_def (n : ℕ) (α₁ β₁ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hβ₁ : 0 < β₁) (x : unitInterval) :
    bivariateDeltaSqX n α₁ β₁ hα₁0 hα₁1 hβ₁ x =
      (fracAlphaBernsteinKantorovichOp n α₁ β₁ hα₁0 hα₁1 hβ₁).centralMoment 2 x := rfl

/-- Bivariate second-variable second central moment $\delta_{m, \alpha_2, \beta_2}^2(y) =
K_{n, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2}((s - y)^2; x, y)$ (Section 3, Theorem 3, L375). -/
noncomputable def bivariateDeltaSqY (m : ℕ) (α₂ β₂ : ℝ)
    (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1) (hβ₂ : 0 < β₂) (y : unitInterval) : ℝ :=
  (fracAlphaBernsteinKantorovichOp m α₂ β₂ hα₂0 hα₂1 hβ₂).centralMoment 2 y

/-- Definitional unfolding of `bivariateDeltaSqY`. -/
lemma bivariateDeltaSqY_def (m : ℕ) (α₂ β₂ : ℝ)
    (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1) (hβ₂ : 0 < β₂) (y : unitInterval) :
    bivariateDeltaSqY m α₂ β₂ hα₂0 hα₂1 hβ₂ y =
      (fracAlphaBernsteinKantorovichOp m α₂ β₂ hα₂0 hα₂1 hβ₂).centralMoment 2 y := rfl

/-- Identity $K_{n, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2}((t - x)^2; x, y) =
\delta_{n, \alpha_1, \beta_1}^2(x)$. -/
theorem bivariateFracKantorovichOp_sub_coordX_sq (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (p : unitInterval × unitInterval) :
    bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
        ⟨fun q ↦ ((q.1 : ℝ) - (p.1 : ℝ)) ^ 2, by fun_prop⟩ p =
      bivariateDeltaSqX n α₁ β₁ hα₁0 hα₁1 hβ₁ p.1 := by
  have heq : (⟨fun q : unitInterval × unitInterval ↦ ((q.1 : ℝ) - (p.1 : ℝ)) ^ 2,
      by fun_prop⟩ : C(unitInterval × unitInterval, ℝ)) =
      ⟨fun q ↦ ((ContinuousMap.restrict unitInterval (.id ℝ) -
          ContinuousMap.const unitInterval (p.1 : ℝ)) ^ 2) q.1 *
        (1 : C(unitInterval, ℝ)) q.2, by fun_prop⟩ := by
    ext q; simp
  rw [heq, bivariateFracKantorovichOp_tensor, fracAlphaBernsteinKantorovichOp_one]
  simp [bivariateDeltaSqX, PositiveLinearMap.centralMoment_def]

/-- Identity $K_{n, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2}((s - y)^2; x, y) =
\delta_{m, \alpha_2, \beta_2}^2(y)$. -/
theorem bivariateFracKantorovichOp_sub_coordY_sq (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (p : unitInterval × unitInterval) :
    bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
        ⟨fun q ↦ ((q.2 : ℝ) - (p.2 : ℝ)) ^ 2, by fun_prop⟩ p =
      bivariateDeltaSqY m α₂ β₂ hα₂0 hα₂1 hβ₂ p.2 := by
  have heq : (⟨fun q : unitInterval × unitInterval ↦ ((q.2 : ℝ) - (p.2 : ℝ)) ^ 2,
      by fun_prop⟩ : C(unitInterval × unitInterval, ℝ)) =
      ⟨fun q ↦ (1 : C(unitInterval, ℝ)) q.1 *
        ((ContinuousMap.restrict unitInterval (.id ℝ) -
          ContinuousMap.const unitInterval (p.2 : ℝ)) ^ 2) q.2,
        by fun_prop⟩ := by
    ext q; simp
  rw [heq, bivariateFracKantorovichOp_tensor, fracAlphaBernsteinKantorovichOp_one]
  simp [bivariateDeltaSqY, PositiveLinearMap.centralMoment_def]

/-- Mixed central moment factorization
$K_{n, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2}((t - x)(s - y); x, y) =
\frac{(-x + 1/(\beta_1 + 1))(-y + 1/(\beta_2 + 1))}{(n + 1)(m + 1)}$. -/
theorem bivariateFracKantorovichOp_mixed_centralMoment (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (p : unitInterval × unitInterval) :
    bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
        ⟨fun q ↦ ((q.1 : ℝ) - (p.1 : ℝ)) * ((q.2 : ℝ) - (p.2 : ℝ)), by fun_prop⟩ p =
      ((-(p.1 : ℝ) + 1 / (β₁ + 1)) / ((n : ℝ) + 1)) *
        ((-(p.2 : ℝ) + 1 / (β₂ + 1)) / ((m : ℝ) + 1)) := by
  have heq : (⟨fun q : unitInterval × unitInterval ↦
      ((q.1 : ℝ) - (p.1 : ℝ)) * ((q.2 : ℝ) - (p.2 : ℝ)), by fun_prop⟩ :
      C(unitInterval × unitInterval, ℝ)) =
      ⟨fun q ↦ ((ContinuousMap.restrict unitInterval (.id ℝ) -
          ContinuousMap.const unitInterval (p.1 : ℝ)) ^ 1) q.1 *
        ((ContinuousMap.restrict unitInterval (.id ℝ) -
          ContinuousMap.const unitInterval (p.2 : ℝ)) ^ 1) q.2,
        by fun_prop⟩ := by
    ext q; simp
  rw [heq, bivariateFracKantorovichOp_tensor]
  rw [← PositiveLinearMap.centralMoment_def, ← PositiveLinearMap.centralMoment_def,
    fracAlphaBernsteinKantorovichOp_centralMoment_one,
    fracAlphaBernsteinKantorovichOp_centralMoment_one]

/-- Strict positivity $\delta_{n, \alpha, \beta}^2(x) > 0$ for every $n \in \mathbb{N}$,
$\alpha \in [0, 1]$, $\beta > 0$, and $x \in [0, 1]$ (since the fractional Beta distribution on
$(0, 1)$ has strictly positive variance $\frac{\beta}{(\beta + 1)^2 (\beta + 2)} > 0$ on every
cell). -/
theorem bivariateDeltaSqX_pos (n : ℕ) (α β : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (x : unitInterval) :
    0 < bivariateDeltaSqX n α β hα0 hα1 hβ0 x := by
  unfold bivariateDeltaSqX
  rw [PositiveLinearMap.centralMoment_def]
  have hf_eq : (ContinuousMap.restrict unitInterval (.id ℝ) - .const _ (x : ℝ)) ^ 2 =
      ⟨fun u ↦ ((u : ℝ) - (x : ℝ)) ^ 2, by fun_prop⟩ := by ext u; simp
  rw [hf_eq, fracAlphaBernsteinKantorovichOp_apply_ext n α β hα0 hα1 hβ0
    (fun u ↦ (u - (x : ℝ)) ^ 2) (by fun_prop) x]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hb1 : (0 : ℝ) < β + 1 := by linarith
  have hb2 : (0 : ℝ) < β + 2 := by linarith
  let v₀ : ℝ := β / (((n : ℝ) + 1) ^ 2 * (β + 1) ^ 2 * (β + 2))
  have hv₀ : 0 < v₀ := by positivity
  have hcell : ∀ k : ℕ,
      v₀ ≤ Real.Gamma (β + 1) / Real.Gamma β *
        ∫ t in (0 : ℝ)..1,
          (1 - t) ^ (β - 1) * (((k : ℝ) + t) / ((n : ℝ) + 1) - (x : ℝ)) ^ 2 := fun k ↦ by
    let d : ℝ := (k : ℝ) - ((n : ℝ) + 1) * (x : ℝ)
    have i0 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (β - 1)) volume 0 1 := by
      simpa [mul_one] using intervalIntegrable_one_sub_rpow_mul hβ0
        (g := fun _ ↦ 1) continuousOn_const
    have i1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (β - 1) * t) volume 0 1 :=
      intervalIntegrable_one_sub_rpow_mul hβ0 (g := fun t ↦ t) continuousOn_id
    have i2 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (β - 1) * t ^ 2) volume 0 1 :=
      intervalIntegrable_one_sub_rpow_mul hβ0 (g := fun t ↦ t ^ 2) (continuousOn_id.pow 2)
    have hsplit : (fun t : ℝ ↦
        (1 - t) ^ (β - 1) * (((k : ℝ) + t) / ((n : ℝ) + 1) - (x : ℝ)) ^ 2) =
        fun t ↦ ((d ^ 2 / ((n : ℝ) + 1) ^ 2) * (1 - t) ^ (β - 1) +
          (2 * d / ((n : ℝ) + 1) ^ 2) * ((1 - t) ^ (β - 1) * t)) +
          (1 / ((n : ℝ) + 1) ^ 2) * ((1 - t) ^ (β - 1) * t ^ 2) := by
      ext t
      have hnum : ((k : ℝ) + t) / ((n : ℝ) + 1) - (x : ℝ) = (d + t) / ((n : ℝ) + 1) := by
        dsimp [d]; field_simp [hn1.ne']; ring
      rw [hnum, div_pow]; ring
    rw [hsplit, intervalIntegral.integral_add ((i0.const_mul _).add (i1.const_mul _))
      (i2.const_mul _), intervalIntegral.integral_add (i0.const_mul _) (i1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have m0 := fracKernel_moment_zero hβ0
    have m1 := fracKernel_moment_one hβ0
    have m2 := fracKernel_moment_two hβ0
    have hval : Real.Gamma (β + 1) / Real.Gamma β *
        ((d ^ 2 / ((n : ℝ) + 1) ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1)) +
          (2 * d / ((n : ℝ) + 1) ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * t) +
          (1 / ((n : ℝ) + 1) ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * t ^ 2)) =
        (d + 1 / (β + 1)) ^ 2 / ((n : ℝ) + 1) ^ 2 + v₀ := by
      calc Real.Gamma (β + 1) / Real.Gamma β *
            ((d ^ 2 / ((n : ℝ) + 1) ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1)) +
              (2 * d / ((n : ℝ) + 1) ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * t) +
              (1 / ((n : ℝ) + 1) ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * t ^ 2))
          = d ^ 2 / ((n : ℝ) + 1) ^ 2 *
              (Real.Gamma (β + 1) / Real.Gamma β * ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1)) +
            2 * d / ((n : ℝ) + 1) ^ 2 *
              (Real.Gamma (β + 1) / Real.Gamma β * ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * t) +
            1 / ((n : ℝ) + 1) ^ 2 * (Real.Gamma (β + 1) / Real.Gamma β *
              ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * t ^ 2) := by ring
        _ = d ^ 2 / ((n : ℝ) + 1) ^ 2 * 1 +
              2 * d / ((n : ℝ) + 1) ^ 2 * (1 / (β + 1)) +
              1 / ((n : ℝ) + 1) ^ 2 * (2 / ((β + 1) * (β + 2))) := by rw [m0, m1, m2]
        _ = (d + 1 / (β + 1)) ^ 2 / ((n : ℝ) + 1) ^ 2 + v₀ := by
              dsimp [v₀]; field_simp [hn1.ne', hb1.ne', hb2.ne']; ring
    rw [hval]
    linarith [div_nonneg (sq_nonneg (d + 1 / (β + 1))) (sq_nonneg ((n : ℝ) + 1))]
  calc 0 < v₀ := hv₀
    _ = ∑ k ∈ Finset.range (n + 1), alphaBernsteinBasis n k α x * v₀ := by
          rw [← Finset.sum_mul, sum_alphaBernsteinBasis, one_mul]
    _ ≤ ∑ k ∈ Finset.range (n + 1), alphaBernsteinBasis n k α x *
          (Real.Gamma (β + 1) / Real.Gamma β *
            ∫ t in (0 : ℝ)..1,
              (1 - t) ^ (β - 1) * (((k : ℝ) + t) / ((n : ℝ) + 1) - (x : ℝ)) ^ 2) :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (hcell k) (alphaBernsteinBasis_nonneg n k hα0 hα1 x)

/-- Strict positivity $\delta_{m, \alpha_2, \beta_2}^2(y) > 0$ for every $m \in \mathbb{N}$,
$\alpha_2 \in [0, 1]$, $\beta_2 > 0$, and $y \in [0, 1]$. -/
theorem bivariateDeltaSqY_pos (m : ℕ) (α₂ β₂ : ℝ)
    (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1) (hβ₂ : 0 < β₂) (y : unitInterval) :
    0 < bivariateDeltaSqY m α₂ β₂ hα₂0 hα₂1 hβ₂ y :=
  bivariateDeltaSqX_pos m α₂ β₂ hα₂0 hα₂1 hβ₂ y

end BivariateKantorovich

end Papers.arxiv_2409_17594

