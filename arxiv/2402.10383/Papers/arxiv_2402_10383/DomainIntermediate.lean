module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Colombo, Peter Schlosser,
   "Interpolation between domains of powers of operators in quaternionic Banach spaces",
   arXiv:2402.10383, https://arxiv.org/abs/2402.10383, DOI: https://doi.org/10.1090/proc/17020.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10383.MinimalGrowthPowers
public import Papers.arxiv_2402_10383.Reiteration

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.MeanInequalities

/-!
# Intermediate Class Membership $J_\theta, K_\theta$ and Reiteration for Operator Power Domains

This module formalizes the intermediate-space theorems for domains of powers of minimal-growth
operators in right quaternionic Banach spaces from Section 3 of Fabrizio Colombo and Peter
Schlosser, *"Interpolation between domains of powers of operators in quaternionic Banach spaces"*
(`arXiv:2402.10383v1`), under standard Lean axioms:

1. **Operator power couples and intermediate embeddings**:
   compatible couple `domainPowCouple T n m` of $(D(T^n), D(T^m))$ in $X$, intermediate chain
   $D(T^n) \cap D(T^m) \hookrightarrow D(T^k) \hookrightarrow D(T^n) + D(T^m)$
   (`isQuatIntermediate_domainPowSpace`), and isomorphism `domainPowInterEquiv` identifying
   $D(T^n) \cap D(T^m)$ with $D(T^m)$.
2. **Class $J_{(k-n)/(m-n)}(D(T^n), D(T^m))$ membership**:
   weighted concavity `add_rpow_mul_rpow_le`, base-case resolvent ray interpolation for $m = k + 1$,
   inductive operator-power bound (`exists_norm_iteratedOp_le_rpow_mul_rpow`), graph-norm bound
   (`exists_norm_domainPowSpace_le_rpow_mul_rpow`), and `domainPowSpace_inClassJ`.
3. **Class $K_{(k-n)/(m-n)}(D(T^n), D(T^m))$ membership**:
   trinomial pseudo-$S$-resolvent decomposition establishing
   $K(t, x) \le C t^{(k-n)/(m-n)} \|x\|_{D(T^k)}$ (`exists_kFunctional_domainPowCouple_le`) and
   `domainPowSpace_inClassK`.
4. **Domain-power reiteration corollary and $\ell^2(\mathbb{N}, \mathbb{H})$ witness**:
   canonical isomorphism `(D(T^{k₀}), D(T^{k₁}))_{θ, p} ≃L[ℍᵐᵒᵖ] (D(T^n), D(T^m))_{(1-θ)θ₀+θθ₁, p}`
   (`domainPowReiterateEquiv`), instantiated on `diagMultOp`
   (`nonvacuity_domainIntermediate_diagMultOp`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.10383v1`), Section 3
(`\label{sec_Interpolation_of_operator_domains}`, lines 488–620):
- Lines 488–489: `domainPowCouple`, `domainPowInterToMid`, `domainPowMidToSum`,
  `isQuatIntermediate_domainPowSpace`, `domainPowInterEquiv`.
- Theorem 3.6 (`\label{thm_J_intermediate}`, lines 490–576): `add_rpow_mul_rpow_le`,
  `exists_norm_iteratedOp_le_rpow_mul_rpow`, `exists_norm_domainPowSpace_le_rpow_mul_rpow`,
  `domainPowSpace_inClassJ`.
- Theorem 3.7 (`\label{thm_K_intermediate}`, lines 578–620):
  `exists_kFunctional_domainPowCouple_le`, `domainPowSpace_inClassK`.
- Domain-power reiteration corollary (combining Theorem 2.11 with Theorems 3.6 and 3.7) and
  intended-domain witness: `domainPowSubCouple`, `domainPowReiterateEquiv`,
  `range_domainPowReiterate_eq`, `exists_norm_equiv_domainPowReiterateEquiv`,
  `nonvacuity_domainIntermediate_diagMultOp`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology
open scoped Quaternion RightActions ENNReal Papers.arxiv_2402_10383

namespace Papers.arxiv_2402_10383

/-! ### 1. Operator Power Couples and Intermediate Embeddings -/

section DomainPowCouple

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Module ℍᵐᵒᵖ X]
  [NormSMulClass ℍᵐᵒᵖ X] [IsScalarTower ℝ ℍᵐᵒᵖ X]

/-- The quaternionic compatible couple `(D(T^n), D(T^m))` embedded in `X` via
`DomainPowSpace.valCLM`. -/
def domainPowCouple (T : X →ₗ.[ℍᵐᵒᵖ] X) (n m : ℕ) :
    QuatCompatibleCouple (DomainPowSpace T n) (DomainPowSpace T m) X :=
  QuatCompatibleCouple.ofCLM (DomainPowSpace.valCLM T n) (DomainPowSpace.valCLM T m)
    (DomainSpace.valCLM_injective (T := iteratedOp T n))
    (DomainSpace.valCLM_injective (T := iteratedOp T m))

@[simp, grind =] theorem domainPowCouple_embed₀ (T : X →ₗ.[ℍᵐᵒᵖ] X) (n m : ℕ) :
    (domainPowCouple T n m).embed₀ = DomainPowSpace.valCLM T n :=
  QuatCompatibleCouple.embed₀_ofCLM _ _ _ _

@[simp, grind =] theorem domainPowCouple_embed₁ (T : X →ₗ.[ℍᵐᵒᵖ] X) (n m : ℕ) :
    (domainPowCouple T n m).embed₁ = DomainPowSpace.valCLM T m :=
  QuatCompatibleCouple.embed₁_ofCLM _ _ _ _

/-- Agreement of ambient values `(interFst z).val = (interSnd z).val` in `D(T^n) ∩ D(T^m)`. -/
theorem val_interFst_domainPowCouple_eq (T : X →ₗ.[ℍᵐᵒᵖ] X) (n m : ℕ)
    (z : (domainPowCouple T n m).InterSpace) :
    ((domainPowCouple T n m).interFst z).val = ((domainPowCouple T n m).interSnd z).val := by
  simpa using (domainPowCouple T n m).embed₀_interFst z

/-- Continuous right $\mathbb{H}$-linear inclusion $D(T^n) \cap D(T^m) \hookrightarrow D(T^k)$
for $k \le m$. -/
def domainPowInterToMid [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) (n : ℕ) {k m : ℕ} (hkm : k ≤ m) :
    (domainPowCouple T n m).InterSpace →L[ℍᵐᵒᵖ] DomainPowSpace T k :=
  (domainPowSpaceEmbedCLM T hT hkm).comp (domainPowCouple T n m).interSnd

@[simp, grind =] theorem domainPowInterToMid_apply [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) (n : ℕ) {k m : ℕ} (hkm : k ≤ m)
    (z : (domainPowCouple T n m).InterSpace) :
    domainPowInterToMid T hT n hkm z =
      domainPowSpaceEmbedCLM T hT hkm ((domainPowCouple T n m).interSnd z) := rfl

/-- Continuous right $\mathbb{H}$-linear inclusion $D(T^k) \hookrightarrow D(T^n) + D(T^m)$
for $n \le k$. -/
def domainPowMidToSum [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) (m : ℕ) {n k : ℕ} (hnk : n ≤ k) :
    DomainPowSpace T k →L[ℍᵐᵒᵖ] (domainPowCouple T n m).SumSpace :=
  (domainPowCouple T n m).fstToSum.comp (domainPowSpaceEmbedCLM T hT hnk)

@[simp, grind =] theorem domainPowMidToSum_apply [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) (m : ℕ) {n k : ℕ} (hnk : n ≤ k) (x : DomainPowSpace T k) :
    domainPowMidToSum T hT m hnk x =
      (domainPowCouple T n m).fstToSum (domainPowSpaceEmbedCLM T hT hnk x) := rfl

@[grind =] theorem sumSpaceEmbed_domainPowMidToSum [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X)
    {ω M : ℝ} (hT : IsMinimalGrowthOp T ω M) (m : ℕ) {n k : ℕ} (hnk : n ≤ k)
    (x : DomainPowSpace T k) :
    (domainPowCouple T n m).sumSpaceEmbed (domainPowMidToSum T hT m hnk x) = x.val := by
  rw [domainPowMidToSum_apply, (domainPowCouple T n m).sumSpaceEmbed_fstToSum,
    domainPowCouple_embed₀, DomainPowSpace.valCLM_apply, domainPowSpaceEmbedCLM_val]

/-- Injectivity of $D(T^k) \hookrightarrow D(T^n) + D(T^m)$ for $n \le k$. -/
theorem domainPowMidToSum_injective [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) (m : ℕ) {n k : ℕ} (hnk : n ≤ k) :
    Function.Injective (domainPowMidToSum T hT m hnk) := fun _ _ hxy ↦
  DomainSpace.ext_val <| by
    have hval := congrArg (domainPowCouple T n m).sumSpaceEmbed hxy
    rwa [sumSpaceEmbed_domainPowMidToSum, sumSpaceEmbed_domainPowMidToSum] at hval

/-- Intermediate embedding chain $D(T^n) \cap D(T^m) \hookrightarrow D(T^k) \hookrightarrow
D(T^n) + D(T^m)$ for $n \le k \le m$. -/
theorem isQuatIntermediate_domainPowSpace [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) {n k m : ℕ} (hnk : n ≤ k) (hkm : k ≤ m) :
    (domainPowCouple T n m).IsQuatIntermediate
      (domainPowInterToMid T hT n hkm) (domainPowMidToSum T hT m hnk) :=
  ⟨domainPowMidToSum_injective T hT m hnk, fun z ↦ by
    rw [domainPowMidToSum_apply, domainPowInterToMid_apply]
    exact congrArg _ (DomainSpace.ext_val (val_interFst_domainPowCouple_eq T n m z).symm)⟩

/-- Topological right $\mathbb{H}$-linear isomorphism $D(T^n) \cap D(T^m) \simeq D(T^m)$ for
$n \le m$. -/
def domainPowInterEquiv [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) {n m : ℕ} (hnm : n ≤ m) :
    (domainPowCouple T n m).InterSpace ≃L[ℍᵐᵒᵖ] DomainPowSpace T m :=
  let j := domainPowSpaceEmbedCLM T hT hnm
  let bwdₗ : DomainPowSpace T m →ₗ[ℝ] (domainPowCouple T n m).InterSpace :=
    { toFun := fun y ↦ ⟨(j y, y), by
        rw [TauCeti.CompatibleCouple.mem_inter_iff]
        change (domainPowCouple T n m).embed₀ (j y) = (domainPowCouple T n m).embed₁ y
        rw [domainPowCouple_embed₀, domainPowCouple_embed₁, DomainPowSpace.valCLM_apply,
          DomainPowSpace.valCLM_apply, domainPowSpaceEmbedCLM_val]⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let bwd : DomainPowSpace T m →L[ℝ] (domainPowCouple T n m).InterSpace :=
    bwdₗ.mkContinuous (max ‖toRealCLM j‖ 1) fun y ↦ by
      rw [(domainPowCouple T n m).realCouple.norm_inter (bwdₗ y)]
      change max ‖toRealCLM j y‖ ‖y‖ ≤ max ‖toRealCLM j‖ 1 * ‖y‖
      exact max_le
        ((toRealCLM j).le_opNorm y |>.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg y)))
        (by simpa using mul_le_mul_of_nonneg_right (le_max_right ‖toRealCLM j‖ 1) (norm_nonneg y))
  mkQuatCLE (X := (domainPowCouple T n m).InterSpace) (Y := DomainPowSpace T m)
    (ContinuousLinearEquiv.equivOfInverse (toRealCLM (domainPowCouple T n m).interSnd) bwd
      (fun z ↦ Subtype.ext <| Prod.ext
        (by
          change j ((domainPowCouple T n m).interSnd z) = z.1.1
          rw [← (domainPowCouple T n m).interFst_apply z]
          exact DomainSpace.ext_val (val_interFst_domainPowCouple_eq T n m z).symm)
        ((domainPowCouple T n m).interSnd_apply z))
      (fun y ↦ by
        change (domainPowCouple T n m).interSnd (bwd y) = y
        rw [(domainPowCouple T n m).interSnd_apply]; rfl))
    (fun z s ↦ ((domainPowCouple T n m).interSnd).map_smul (MulOpposite.op s) z)

@[simp, grind =] theorem domainPowInterEquiv_apply [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) {n m : ℕ} (hnm : n ≤ m)
    (z : (domainPowCouple T n m).InterSpace) :
    domainPowInterEquiv T hT hnm z = (domainPowCouple T n m).interSnd z := rfl

end DomainPowCouple

/-! ### 2. Class $J_{(k-n)/(m-n)}(D(T^n), D(T^m))$ Membership -/

section ClassJIntermediate

/-- Weighted concavity inequality $c + a^{1 - \theta} b^\theta \le (c + a)^{1 - \theta}
(c + b)^\theta$ for $a, b, c \ge 0$ and $\theta \in (0, 1)$. -/
theorem add_rpow_mul_rpow_le {a b c θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hθ : θ ∈ Ioo 0 1) : c + a ^ (1 - θ) * b ^ θ ≤ (c + a) ^ (1 - θ) * (c + b) ^ θ := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  rcases eq_or_lt_of_le (add_nonneg hc ha) with hca | hca
  · simp [show c = 0 by linarith, show a = 0 by linarith, Real.zero_rpow h1θ.ne']
  · rcases eq_or_lt_of_le (add_nonneg hc hb) with hcb | hcb
    · simp [show c = 0 by linarith, show b = 0 by linarith, Real.zero_rpow hθ.1.ne']
    · have h1 := Real.geom_mean_le_arith_mean2_weighted_div_mul hc hc hca hcb hθ.1.le hθ.2.le
      have h2 := Real.geom_mean_le_arith_mean2_weighted_div_mul ha hb hca hcb hθ.1.le hθ.2.le
      have hc_id : c ^ (1 - θ) * c ^ θ = c := by
        rcases eq_or_lt_of_le hc with rfl | hcpos
        · simp [Real.zero_rpow h1θ.ne']
        · rw [← Real.rpow_add hcpos, sub_add_cancel, Real.rpow_one]
      have hcoeff : ((1 - θ) * (c / (c + a)) + θ * (c / (c + b))) +
          ((1 - θ) * (a / (c + a)) + θ * (b / (c + b))) = 1 := by
        have ha' : c / (c + a) + a / (c + a) = 1 := by rw [← add_div, div_self hca.ne']
        have hb' : c / (c + b) + b / (c + b) = 1 := by rw [← add_div, div_self hcb.ne']
        linear_combination (1 - θ) * ha' + θ * hb'
      have hadd := add_le_add h1 h2
      rw [hc_id, ← add_mul, hcoeff, one_mul] at hadd; exact hadd

private lemma le_rpow_mul_rpow_of_forall_ray_bound {u A B : ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ r : ℝ, 0 < r → u ≤ A * r ^ d + ((d : ℝ) * B) / r) :
    u ≤ ((d : ℝ) + 1) * (A ^ ((1 : ℝ) / ((d : ℝ) + 1))) * (B ^ ((d : ℝ) / ((d : ℝ) + 1))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · have hu0 : u ≤ 0 := le_of_forall_pos_le_add fun ε hε ↦ by
      rcases eq_or_lt_of_le hA with rfl | hA_pos
      · have h1 := h 1 zero_lt_one; simp only [zero_mul, mul_zero, zero_div, add_zero] at h1
        linarith
      · set r : ℝ := min 1 ((ε / A) ^ ((1 : ℝ) / (d : ℝ)))
        have hr_pos : 0 < r := lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos hε hA_pos) _)
        have hr_pow : r ^ d ≤ ε / A :=
          (pow_le_pow_left₀ hr_pos.le (min_le_right _ _) d).trans_eq <| by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              one_div_mul_cancel hd_pos.ne', Real.rpow_one]
        have h1 := h r hr_pos; simp only [mul_zero, zero_div, add_zero] at h1
        have h2 := mul_le_mul_of_nonneg_left hr_pow hA; rw [mul_div_cancel₀ ε hA_pos.ne'] at h2
        linarith
    simpa [Real.zero_rpow (div_pos hd_pos hd1_pos).ne'] using hu0
  · rcases eq_or_lt_of_le hA with rfl | hA_pos
    · have hu0 : u ≤ 0 := le_of_forall_pos_le_add fun ε hε ↦ by
        have h1 := h (((d : ℝ) * B) / ε) (div_pos (mul_pos hd_pos hB_pos) hε)
        simp only [zero_mul, zero_add] at h1
        rw [div_div_cancel₀ (mul_pos hd_pos hB_pos).ne'] at h1; linarith
      rw [Real.zero_rpow (one_div_pos.mpr hd1_pos).ne', mul_zero, zero_mul]; exact hu0
    · set r : ℝ := (B / A) ^ ((1 : ℝ) / ((d : ℝ) + 1))
      have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hB_pos hA_pos) _
      have hr_d : r ^ d = (B / A) ^ ((d : ℝ) / ((d : ℝ) + 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hB hA)]; congr 1; ring
      have hr_inv : r⁻¹ = (A / B) ^ ((1 : ℝ) / ((d : ℝ) + 1)) := by
        rw [← Real.inv_rpow (div_nonneg hB hA), inv_div]
      have hterm1 : A * r ^ d =
          A ^ ((1 : ℝ) / ((d : ℝ) + 1)) * B ^ ((d : ℝ) / ((d : ℝ) + 1)) := by
        rw [hr_d, Real.div_rpow hB hA,
          show A * (B ^ ((d : ℝ) / ((d : ℝ) + 1)) / A ^ ((d : ℝ) / ((d : ℝ) + 1))) =
            (A * (A ^ ((d : ℝ) / ((d : ℝ) + 1)))⁻¹) * B ^ ((d : ℝ) / ((d : ℝ) + 1)) by ring]
        congr 1; rw [← Real.rpow_neg hA, ← Real.rpow_one_add' hA
          (by rw [show (1 : ℝ) + -((d : ℝ) / ((d : ℝ) + 1)) = 1 / ((d : ℝ) + 1) by
              field_simp [hd1_pos.ne']; ring]; exact (one_div_pos.mpr hd1_pos).ne' :
            (1 : ℝ) + -((d : ℝ) / ((d : ℝ) + 1)) ≠ 0)]
        congr 1; field_simp [hd1_pos.ne']; ring
      have hterm2 : ((d : ℝ) * B) / r =
          (d : ℝ) * (A ^ ((1 : ℝ) / ((d : ℝ) + 1)) * B ^ ((d : ℝ) / ((d : ℝ) + 1))) := by
        rw [div_eq_mul_inv, hr_inv, Real.div_rpow hA hB,
          show (d : ℝ) * B * (A ^ ((1 : ℝ) / ((d : ℝ) + 1)) / B ^ ((1 : ℝ) / ((d : ℝ) + 1))) =
            (d : ℝ) * (A ^ ((1 : ℝ) / ((d : ℝ) + 1)) *
              (B * (B ^ ((1 : ℝ) / ((d : ℝ) + 1)))⁻¹)) by ring]
        congr 2; rw [← Real.rpow_neg hB, ← Real.rpow_one_add' hB
          (by rw [show (1 : ℝ) + -((1 : ℝ) / ((d : ℝ) + 1)) = (d : ℝ) / ((d : ℝ) + 1) by
              field_simp [hd1_pos.ne']; ring]; exact (div_pos hd_pos hd1_pos).ne' :
            (1 : ℝ) + -((1 : ℝ) / ((d : ℝ) + 1)) ≠ 0)]
        congr 1; field_simp [hd1_pos.ne']; ring
      linarith [h r hr_pos]

section OperatorSection

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Module ℍᵐᵒᵖ X]
  [IsScalarTower ℝ ℍᵐᵒᵖ X]

private lemma norm_iteratedOp_succ_le_ray [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) {n k : ℕ} (hnk : n < k) (x : DomainPowSpace T (k + 1))
    {r : ℝ} (hr : 0 < r) :
    ‖(domainPowSpaceEmbedCLM T hT (Nat.le_succ k) x).evalOp‖ ≤
      r ^ (k - n) * (1 + 3 * M) ^ (k - n) *
        ‖(domainPowSpaceEmbedCLM T hT (by omega : n ≤ k + 1) x).evalOp‖ +
      (4 * ((k - n : ℕ) : ℝ) * (1 + 3 * M) ^ (k - n + 1) * ‖x.evalOp‖) / r := by
  let _ : CompleteSpace (DomainPowSpace T 1) := hT.closed
  set d : ℕ := k - n; have hd : 1 ≤ d := by omega
  set I₀ : ℍ := ⟨0, 1, 0, 0⟩; have hI₀ := Quaternion.imI_mem_imaginaryUnitSphere
  have hx_k1 : x.val ∈ T.domainPow (1 + k) := by simpa [Nat.add_comm] using x.mem_domainPow
  set xk := domainPowSpaceEmbedCLM T hT (Nat.le_succ k) x
  set xn := domainPowSpaceEmbedCLM T hT (by omega : n ≤ k + 1) x
  set y : X := xk.evalOp
  have hy1 : y ∈ T.domainPow 1 := (mem_domainPow_add (m := 1) (n := k)).mp hx_k1 |>.2
  have hTy_eq : iteratedOp T 1 ⟨y, mem_iteratedOp_domain hy1⟩ = x.evalOp :=
    ((iteratedOp_congr (Nat.add_comm k 1) rfl).trans (iteratedOp_add_apply T 1 k hx_k1)).symm
  have hx_dn : x.val ∈ T.domainPow (d + n) :=
    T.domainPow_antitone (by omega : d + n ≤ k + 1) x.mem_domainPow
  have hxn_d : xn.evalOp ∈ T.domainPow d := (mem_domainPow_add (m := d) (n := n)).mp hx_dn |>.2
  have hy_from_xn : iteratedOp T d ⟨xn.evalOp, mem_iteratedOp_domain hxn_d⟩ = y :=
    ((iteratedOp_congr (by omega : k = d + n) rfl).trans (iteratedOp_add_apply T d n hx_dn)).symm
  set g : ℝ → X := fun t ↦ (t ^ (2 * d)) • (((sResolventOp T (sRayPoint t ω I₀)) ^ d) y)
  set g' : ℝ → X := fun t ↦
    (2 * (d : ℝ) * t ^ (2 * d - 1)) •
      (iteratedMulSResolventOp T (sRayPoint t ω I₀) 2 (d + 1) y -
        (t * Real.cos ω) • iteratedMulSResolventOp T (sRayPoint t ω I₀) 1 (d + 1) y)
  have hg_deriv : ∀ t : ℝ, 0 < t → HasDerivAt g (g' t) t := fun t ht ↦ by
    simpa only [g, g', toRealCLM_pow_apply] using
      hasDerivAt_pow_smul_sResolventOp_pow_apply T hT hI₀ hd y ht
  set K : ℝ := 4 * (d : ℝ) * (1 + 3 * M) ^ (d + 1) * ‖x.evalOp‖
  have hM0 : 0 ≤ M := hT.const_nonneg
  have hg'_bound : ∀ t : ℝ, 0 < t → ‖g' t‖ ≤ K / t ^ 2 := fun t ht ↦ by
    set s := sRayPoint t ω I₀; have hs_ray : s ∈ sRay ω := sRayPoint_mem_sRay ht ω hI₀
    have hs_res := hT.ray_subset hs_ray; have hs_norm : ‖s‖ = t := norm_sRayPoint ht.le ω hI₀
    have hn2 : ‖iteratedMulSResolventOp T s 2 (d + 1) y‖ ≤
        ((1 + 3 * M) ^ (d + 1) / t ^ (2 * d + 1)) * ‖x.evalOp‖ := by
      rw [iteratedMulSResolventOp_apply_of_mem_domainPow hs_res (by omega : 1 ≤ 2)
        (by omega : 2 ≤ 2 * (d + 1)) hy1, hTy_eq]
      refine (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      simpa only [hs_norm, show 2 * (d + 1) - 1 = 2 * d + 1 by omega] using
        norm_iteratedMulSResolventOp_le T hT (by omega : 1 ≤ 2 * (d + 1)) hs_ray
    have hn1 : ‖(t * Real.cos ω) • iteratedMulSResolventOp T s 1 (d + 1) y‖ ≤
        ((1 + 3 * M) ^ (d + 1) / t ^ (2 * d + 1)) * ‖x.evalOp‖ := by
      rw [iteratedMulSResolventOp_apply_of_mem_domainPow hs_res (le_refl 1)
        (by omega : 1 ≤ 2 * (d + 1)) hy1, hTy_eq, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_pos ht]
      have hop : ‖iteratedMulSResolventOp T s 0 (d + 1) x.evalOp‖ ≤
          ((1 + 3 * M) ^ (d + 1) / t ^ (2 * (d + 1))) * ‖x.evalOp‖ := by
        refine (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        simpa only [hs_norm, Nat.sub_zero] using
          norm_iteratedMulSResolventOp_le T hT (Nat.zero_le _) hs_ray
      refine (mul_le_mul (mul_le_of_le_one_right ht.le (Real.abs_cos_le_one ω)) hop
        (norm_nonneg _) ht.le).trans_eq ?_
      rw [show 2 * (d + 1) = (2 * d + 1) + 1 by omega, pow_succ']; field_simp [ht.ne']; ring
    have hdiff : ‖iteratedMulSResolventOp T s 2 (d + 1) y -
        (t * Real.cos ω) • iteratedMulSResolventOp T s 1 (d + 1) y‖ ≤
        2 * (((1 + 3 * M) ^ (d + 1) / t ^ (2 * d + 1)) * ‖x.evalOp‖) := by
      linarith [norm_sub_le (iteratedMulSResolventOp T s 2 (d + 1) y)
        ((t * Real.cos ω) • iteratedMulSResolventOp T s 1 (d + 1) y)]
    dsimp only [g']; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq ?_
    dsimp only [K]
    rw [show 2 * d + 1 = (2 * d - 1) + 2 by omega, pow_add]; field_simp [ht.ne']; ring
  have hmvt : ∀ {R : ℝ}, r < R → ‖g r - g R‖ ≤ K * (r⁻¹ - R⁻¹) := fun {R} hR ↦ by
    have hR_pos : 0 < R := hr.trans hR
    set H : ℝ → X := fun u ↦ g u⁻¹; set H' : ℝ → X := fun u ↦ (-(u ^ 2)⁻¹) • g' u⁻¹
    have hH_deriv : ∀ u ∈ Icc R⁻¹ r⁻¹, HasDerivWithinAt H (H' u) (Icc R⁻¹ r⁻¹) u := fun u hu ↦
      have hu_pos : 0 < u := lt_of_lt_of_le (inv_pos.mpr hR_pos) hu.1
      ((hg_deriv u⁻¹ (inv_pos.mpr hu_pos)).scomp u (hasDerivAt_inv hu_pos.ne')).hasDerivWithinAt
    have hH'_bound : ∀ u ∈ Ico R⁻¹ r⁻¹, ‖H' u‖ ≤ K := fun u hu ↦ by
      have hu_pos : 0 < u := lt_of_lt_of_le (inv_pos.mpr hR_pos) hu.1
      dsimp only [H']
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg u))]
      exact (mul_le_mul_of_nonneg_left (hg'_bound u⁻¹ (inv_pos.mpr hu_pos))
        (inv_nonneg.mpr (sq_nonneg u))).trans_eq (by field_simp [hu_pos.ne'])
    simpa only [H, inv_inv] using norm_image_sub_le_of_norm_deriv_le_segment' hH_deriv hH'_bound
      r⁻¹ ⟨(inv_lt_inv₀ hR_pos hr).mpr hR |>.le, le_rfl⟩
  have hlim_bound : ‖g r - y‖ ≤ K / r := by
    have h_rhs : Tendsto (fun R : ℝ ↦ K * (r⁻¹ - R⁻¹)) atTop (𝓝 (K / r)) := by
      have h1 : Tendsto (fun R : ℝ ↦ K * (r⁻¹ - R⁻¹)) atTop (𝓝 (K * (r⁻¹ - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_inv_atTop_zero (𝕜 := ℝ)))
      simpa only [sub_zero, ← div_eq_mul_inv] using h1
    exact le_of_tendsto_of_tendsto
      (tendsto_const_nhds.sub (tendsto_pow_smul_sResolventOp_pow_atTop T hT hI₀ d hy1)).norm h_rhs
      (by filter_upwards [eventually_gt_atTop r] with R hR using hmvt hR)
  have hgr_bound : ‖g r‖ ≤ r ^ d * (1 + 3 * M) ^ d * ‖xn.evalOp‖ := by
    set sr := sRayPoint r ω I₀; have hsr_ray : sr ∈ sRay ω := sRayPoint_mem_sRay hr ω hI₀
    have hsr_res := hT.ray_subset hsr_ray; have hsr_norm : ‖sr‖ = r := norm_sRayPoint hr.le ω hI₀
    have hres_eq : ((sResolventOp T sr) ^ d) y = iteratedMulSResolventOp T sr d d xn.evalOp := by
      rw [← hy_from_xn, ← iteratedOp_sResolventOp_pow hsr_res d d hxn_d,
        iteratedMulSResolventOp_apply hsr_res (by omega : d ≤ 2 * d) xn.evalOp]
    dsimp only [g]; rw [hres_eq, norm_smul, Real.norm_of_nonneg (pow_nonneg hr.le _)]
    have hop : ‖iteratedMulSResolventOp T sr d d xn.evalOp‖ ≤
        ((1 + 3 * M) ^ d / r ^ d) * ‖xn.evalOp‖ := by
      refine (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have hnb := norm_iteratedMulSResolventOp_le T hT (by omega : d ≤ 2 * d) hsr_ray
      rwa [hsr_norm, show 2 * d - d = d by omega] at hnb
    refine (mul_le_mul_of_nonneg_left hop (pow_nonneg hr.le _)).trans_eq ?_
    rw [two_mul, pow_add]; field_simp [hr.ne']
  have hy_tri : ‖y‖ ≤ ‖g r‖ + ‖g r - y‖ := by
    simpa [sub_sub_cancel] using norm_sub_le (g r) (g r - y)
  linarith

private lemma exists_norm_iteratedOp_succ_le [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) {n k : ℕ} (hnk : n < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : DomainPowSpace T (k + 1),
      ‖(domainPowSpaceEmbedCLM T hT (Nat.le_succ k) x).evalOp‖ ≤
        C * ‖(domainPowSpaceEmbedCLM T hT (by omega : n ≤ k + 1) x).evalOp‖ ^
            ((1 : ℝ) / (((k + 1 - n : ℕ) : ℝ))) *
          ‖x.evalOp‖ ^ (((k - n : ℕ) : ℝ) / (((k + 1 - n : ℕ) : ℝ))) := by
  set d : ℕ := k - n; have hd : 1 ≤ d := by omega
  have hM0 : 0 ≤ M := hT.const_nonneg; have h13M : 0 ≤ 1 + 3 * M := by linarith
  have hd1_eq : ((k + 1 - n : ℕ) : ℝ) = (d : ℝ) + 1 := by
    rw [show k + 1 - n = d + 1 by omega, Nat.cast_add, Nat.cast_one]
  set C : ℝ := ((d : ℝ) + 1) * (((1 + 3 * M) ^ d) ^ ((1 : ℝ) / ((d : ℝ) + 1))) *
    ((4 * (1 + 3 * M) ^ (d + 1)) ^ ((d : ℝ) / ((d : ℝ) + 1)))
  refine ⟨C, by positivity, fun x ↦ ?_⟩
  set A : ℝ := (1 + 3 * M) ^ d *
    ‖(domainPowSpaceEmbedCLM T hT (by omega : n ≤ k + 1) x).evalOp‖
  set B : ℝ := 4 * (1 + 3 * M) ^ (d + 1) * ‖x.evalOp‖
  have hmin := le_rpow_mul_rpow_of_forall_ray_bound (A := A) (B := B) hd
    (by positivity) (by positivity) fun r hr ↦ by
      have hray := norm_iteratedOp_succ_le_ray T hT hnk x hr
      have h1 : r ^ d * (1 + 3 * M) ^ d *
          ‖(domainPowSpaceEmbedCLM T hT (by omega : n ≤ k + 1) x).evalOp‖ = A * r ^ d := by
        dsimp only [A]; ring
      have h2 : 4 * (d : ℝ) * (1 + 3 * M) ^ (d + 1) * ‖x.evalOp‖ = (d : ℝ) * B := by
        dsimp only [B]; ring
      simpa only [d, h1, h2] using hray
  rw [hd1_eq]; refine hmin.trans_eq ?_; dsimp only [A, B, C]
  rw [Real.mul_rpow (by positivity) (norm_nonneg _),
    Real.mul_rpow (by positivity) (norm_nonneg _)]; ring

/-- **Operator-power interpolation inequality**: for a minimal-growth operator $T$ and exponents
$n < k < m$, there exists $C \ge 0$ such that
$\|T^k x\| \le C \|T^n x\|^{(m-k)/(m-n)} \|T^m x\|^{(k-n)/(m-n)}$ for all $x \in D(T^m)$. -/
theorem exists_norm_iteratedOp_le_rpow_mul_rpow [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) {n k m : ℕ} (hnk : n < k) (hkm : k < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : DomainPowSpace T m,
      ‖(domainPowSpaceEmbedCLM T hT hkm.le x).evalOp‖ ≤
        C * ‖(domainPowSpaceEmbedCLM T hT (hnk.trans hkm).le x).evalOp‖ ^
            (((m - k : ℕ) : ℝ) / ((m - n : ℕ) : ℝ)) *
          ‖x.evalOp‖ ^ (((k - n : ℕ) : ℝ) / ((m - n : ℕ) : ℝ)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hkm) with rfl | hkm'
    · simpa [Nat.add_sub_cancel_left] using exists_norm_iteratedOp_succ_le T hT hnk
    · obtain ⟨C₁, hC₁, h1⟩ := ih hkm'
      obtain ⟨C₂, hC₂, h2⟩ := exists_norm_iteratedOp_succ_le T hT (hnk.trans hkm')
      have hmn_pos : (0 : ℝ) < ((m - n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm1n_pos : (0 : ℝ) < ((m + 1 - n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      set α : ℝ := ((k - n : ℕ) : ℝ) / ((m - n : ℕ) : ℝ)
      have hα_pos : 0 < α := div_pos (Nat.cast_pos.mpr (by omega)) hmn_pos
      refine ⟨C₁ * C₂ ^ α, by positivity, fun x ↦ ?_⟩
      set xm := domainPowSpaceEmbedCLM T hT (Nat.le_succ m) x
      set xk := domainPowSpaceEmbedCLM T hT hkm.le x
      set xn := domainPowSpaceEmbedCLM T hT (hnk.trans hkm).le x
      have hstep1 : ‖xk.evalOp‖ ≤
          C₁ * ‖xn.evalOp‖ ^ (((m - k : ℕ) : ℝ) / ((m - n : ℕ) : ℝ)) * ‖xm.evalOp‖ ^ α := by
        simpa only [show domainPowSpaceEmbedCLM T hT hkm'.le xm = xk from DomainSpace.ext_val rfl,
          show domainPowSpaceEmbedCLM T hT (hnk.trans hkm').le xm = xn from DomainSpace.ext_val rfl]
          using h1 xm
      have hstep2 : ‖xm.evalOp‖ ≤ C₂ * ‖xn.evalOp‖ ^ ((1 : ℝ) / ((m + 1 - n : ℕ) : ℝ)) *
          ‖x.evalOp‖ ^ (((m - n : ℕ) : ℝ) / ((m + 1 - n : ℕ) : ℝ)) := by
        simpa only [show domainPowSpaceEmbedCLM T hT (by omega : n ≤ m + 1) x = xn from
          DomainSpace.ext_val rfl] using h2 x
      have hstep2_pow := Real.rpow_le_rpow (norm_nonneg _) hstep2 hα_pos.le
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC₂ (by positivity),
        ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)] at hstep2_pow
      have hexp_x : (((m - n : ℕ) : ℝ) / ((m + 1 - n : ℕ) : ℝ)) * α =
          ((k - n : ℕ) : ℝ) / ((m + 1 - n : ℕ) : ℝ) := by
        dsimp only [α]; field_simp [hmn_pos.ne', hm1n_pos.ne']
      have hexp_n : ((m - k : ℕ) : ℝ) / ((m - n : ℕ) : ℝ) +
          ((1 : ℝ) / ((m + 1 - n : ℕ) : ℝ)) * α =
          ((m + 1 - k : ℕ) : ℝ) / ((m + 1 - n : ℕ) : ℝ) := by
        dsimp only [α]
        have h1' : ((m + 1 - k : ℕ) : ℝ) = ((m - k : ℕ) : ℝ) + 1 := by
          rw [show m + 1 - k = (m - k) + 1 by omega, Nat.cast_add, Nat.cast_one]
        have h2' : ((m + 1 - n : ℕ) : ℝ) = ((m - n : ℕ) : ℝ) + 1 := by
          rw [show m + 1 - n = (m - n) + 1 by omega, Nat.cast_add, Nat.cast_one]
        have h3' : ((m - k : ℕ) : ℝ) + ((k - n : ℕ) : ℝ) = ((m - n : ℕ) : ℝ) := by
          exact_mod_cast (by omega : (m - k) + (k - n) = m - n)
        rw [h1', h2']; have hden : ((m - n : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hmn_pos.ne', hden]; nlinarith [h3']
      have hxn_mul :
          ‖xn.evalOp‖ ^ (((m - k : ℕ) : ℝ) / ((m - n : ℕ) : ℝ)) *
              ‖xn.evalOp‖ ^ (((1 : ℝ) / ((m + 1 - n : ℕ) : ℝ)) * α) =
            ‖xn.evalOp‖ ^ (((m + 1 - k : ℕ) : ℝ) / ((m + 1 - n : ℕ) : ℝ)) := by
        rw [← Real.rpow_add' (norm_nonneg _), hexp_n]
        rw [hexp_n]; exact (div_pos (Nat.cast_pos.mpr (by omega)) hm1n_pos).ne'
      refine (hstep1.trans (mul_le_mul_of_nonneg_left hstep2_pow (by positivity))).trans_eq ?_
      rw [← hxn_mul, ← hexp_x]; ring

/-- **Graph-norm interpolation inequality on $D(T^m)$**: for a minimal-growth operator $T$ and
$n < k < m$, there exists $C \ge 0$ such that
$\|x\|_{D(T^k)} \le C \|x\|_{D(T^n)}^{(m-k)/(m-n)} \|x\|_{D(T^m)}^{(k-n)/(m-n)}$ for all
$x \in D(T^m)$. -/
theorem exists_norm_domainPowSpace_le_rpow_mul_rpow [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X)
    {ω M : ℝ} (hT : IsMinimalGrowthOp T ω M) {n k m : ℕ} (hnk : n < k) (hkm : k < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : DomainPowSpace T m,
      ‖domainPowSpaceEmbedCLM T hT hkm.le x‖ ≤
        C * ‖domainPowSpaceEmbedCLM T hT (hnk.trans hkm).le x‖ ^
            (((m - k : ℕ) : ℝ) / ((m - n : ℕ) : ℝ)) *
          ‖x‖ ^ (((k - n : ℕ) : ℝ) / ((m - n : ℕ) : ℝ)) := by
  obtain ⟨C₀, _, h0⟩ := exists_norm_iteratedOp_le_rpow_mul_rpow T hT hnk hkm
  set θ : ℝ := ((k - n : ℕ) : ℝ) / ((m - n : ℕ) : ℝ)
  have hmn_pos : (0 : ℝ) < ((m - n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ_mem : θ ∈ Ioo 0 1 := ⟨div_pos (Nat.cast_pos.mpr (by omega)) hmn_pos,
    (div_lt_one hmn_pos).mpr (by exact_mod_cast (by omega : k - n < m - n))⟩
  have h1θ : 1 - θ = ((m - k : ℕ) : ℝ) / ((m - n : ℕ) : ℝ) := by
    have hsum : ((m - k : ℕ) : ℝ) + ((k - n : ℕ) : ℝ) = ((m - n : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (m - k) + (k - n) = m - n)
    dsimp only [θ]; field_simp [hmn_pos.ne']; linarith
  refine ⟨max 1 C₀, le_trans zero_le_one (le_max_left _ _), fun x ↦ ?_⟩
  set xk := domainPowSpaceEmbedCLM T hT hkm.le x
  set xn := domainPowSpaceEmbedCLM T hT (hnk.trans hkm).le x
  have hadd := add_rpow_mul_rpow_le (norm_nonneg xn.evalOp) (norm_nonneg x.evalOp)
    (norm_nonneg x.val) hθ_mem
  rw [h1θ] at hadd
  calc ‖xk‖ = ‖x.val‖ + ‖xk.evalOp‖ := by rw [DomainSpace.norm_def]; rfl
    _ ≤ ‖x.val‖ + C₀ * ‖xn.evalOp‖ ^ (((m - k : ℕ) : ℝ) / ((m - n : ℕ) : ℝ)) *
          ‖x.evalOp‖ ^ θ := add_le_add le_rfl (h0 x)
    _ ≤ max 1 C₀ * (‖x.val‖ + ‖xn.evalOp‖ ^ (((m - k : ℕ) : ℝ) / ((m - n : ℕ) : ℝ)) *
          ‖x.evalOp‖ ^ θ) := by
        rw [mul_add, mul_assoc C₀]
        exact add_le_add (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
          (mul_le_mul_of_nonneg_right (le_max_right 1 C₀) (by positivity))
    _ ≤ max 1 C₀ * ((‖x.val‖ + ‖xn.evalOp‖) ^ (((m - k : ℕ) : ℝ) / ((m - n : ℕ) : ℝ)) *
          (‖x.val‖ + ‖x.evalOp‖) ^ θ) :=
        mul_le_mul_of_nonneg_left hadd (le_trans zero_le_one (le_max_left _ _))
    _ = max 1 C₀ * ‖xn‖ ^ (((m - k : ℕ) : ℝ) / ((m - n : ℕ) : ℝ)) * ‖x‖ ^ θ := by
        rw [← mul_assoc, DomainSpace.norm_def xn, DomainSpace.norm_def x]; rfl

end OperatorSection

/-- **Class $J_{(k-n)/(m-n)}$ membership of $D(T^k)$**: for a minimal-growth operator $T$ on a
right quaternionic Banach space $X$ and integers $n < k < m$,
$D(T^k) \in J_{(k-n)/(m-n)}(D(T^n), D(T^m))$. -/
theorem domainPowSpace_inClassJ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Module ℍᵐᵒᵖ X] [NormSMulClass ℍᵐᵒᵖ X] [IsScalarTower ℝ ℍᵐᵒᵖ X] [CompleteSpace X]
    (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ} (hT : IsMinimalGrowthOp T ω M)
    {n k m : ℕ} (hnk : n < k) (hkm : k < m) :
    (domainPowCouple T n m).InClassJ (((k - n : ℕ) : ℝ) / ((m - n : ℕ) : ℝ))
      (domainPowInterToMid T hT n hkm.le) (domainPowMidToSum T hT m hnk.le) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_domainPowSpace_le_rpow_mul_rpow T hT hnk hkm
  have hmn_pos : (0 : ℝ) < ((m - n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1θ : 1 - ((k - n : ℕ) : ℝ) / ((m - n : ℕ) : ℝ) =
      ((m - k : ℕ) : ℝ) / ((m - n : ℕ) : ℝ) := by
    have hsum : ((m - k : ℕ) : ℝ) + ((k - n : ℕ) : ℝ) = ((m - n : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (m - k) + (k - n) = m - n)
    field_simp [hmn_pos.ne']; linarith
  refine ⟨isQuatIntermediate_domainPowSpace T hT hnk.le hkm.le, C, hC, fun z ↦ ?_⟩
  rw [domainPowInterToMid_apply, h1θ]
  have hfst_eq : domainPowSpaceEmbedCLM T hT (hnk.trans hkm).le
      ((domainPowCouple T n m).interSnd z) = (domainPowCouple T n m).interFst z :=
    DomainSpace.ext_val (val_interFst_domainPowCouple_eq T n m z).symm
  simpa only [hfst_eq] using hbound ((domainPowCouple T n m).interSnd z)

end ClassJIntermediate

/-! ### 3. Class $K_{(k-n)/(m-n)}(D(T^n), D(T^m))$ Membership -/

section ClassKIntermediate

private lemma abs_re_le_norm_quat_aux (s : ℍ) : |s.re| ≤ ‖s‖ := by
  have h : s.re ^ 2 ≤ ‖s‖ ^ 2 := by
    rw [sq ‖s‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    nlinarith [sq_nonneg s.imI, sq_nonneg s.imJ, sq_nonneg s.imK]
  simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg s)] using Real.sqrt_le_sqrt h

private lemma trinomial_pow_cancel_neg {τ c : ℝ} (hτ : 0 < τ) {a b r : ℕ} (h : b = a + r) :
    τ ^ a * (c / τ ^ b) = c * τ ^ (-(r : ℝ)) := by
  rw [h, pow_add, Real.rpow_neg hτ.le, Real.rpow_natCast]; field_simp [hτ.ne']

private lemma trinomial_pow_cancel_pos {τ c : ℝ} (hτ : 0 < τ) {a b r : ℕ} (h : a = b + r) :
    τ ^ a * (c / τ ^ b) = c * τ ^ (r : ℝ) := by
  rw [h, pow_add, Real.rpow_natCast]; field_simp [hτ.ne']

private lemma norm_domainPowSpace_sum_trinomial_le {X : Type*} [NormedAddCommGroup X]
    [Module ℍᵐᵒᵖ X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {r m : ℕ} {S : Finset (ℕ × ℕ × ℕ)}
    (hS : S ⊆ trinomialIndices m) {f : ℕ × ℕ × ℕ → X} (hf : ∀ p ∈ S, f p ∈ T.domainPow r)
    {B : ℝ} (hB : 0 ≤ B)
    (hterm : ∀ p : {p // p ∈ S},
      ‖f p.1‖ + ‖iteratedOp T r ⟨f p.1, mem_iteratedOp_domain (hf p.1 p.2)⟩‖ ≤
        (trinomialCoeff p.1 : ℝ) * (2 : ℝ) ^ p.1.2.1 * B) :
    ‖DomainPowSpace.ofMem (∑ p ∈ S, f p) (Submodule.sum_mem _ hf)‖ ≤ (4 : ℝ) ^ m * B := by
  have hval : ‖∑ p ∈ S, f p‖ ≤ ∑ p ∈ S.attach, ‖f p.1‖ := by
    simpa only [Finset.sum_attach S (fun p ↦ ‖f p‖)] using norm_sum_le S f
  have heval : ‖iteratedOp T r ⟨∑ p ∈ S, f p, mem_iteratedOp_domain (Submodule.sum_mem _ hf)⟩‖ ≤
      ∑ p ∈ S.attach, ‖iteratedOp T r ⟨f p.1, mem_iteratedOp_domain (hf p.1 p.2)⟩‖ := by
    rw [iteratedOp_sum T r S f hf]; exact norm_sum_le _ _
  have hsum : (∑ p ∈ S, (trinomialCoeff p : ℝ) * (2 : ℝ) ^ p.2.1) ≤ (4 : ℝ) ^ m := by
    rw [← sum_trinomialCoeff_two_pow m]
    exact Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ ↦ by positivity
  calc ‖DomainPowSpace.ofMem (∑ p ∈ S, f p) (Submodule.sum_mem _ hf)‖
      = ‖∑ p ∈ S, f p‖ +
          ‖iteratedOp T r ⟨∑ p ∈ S, f p, mem_iteratedOp_domain (Submodule.sum_mem _ hf)⟩‖ := rfl
    _ ≤ ∑ p ∈ S.attach,
          (‖f p.1‖ + ‖iteratedOp T r ⟨f p.1, mem_iteratedOp_domain (hf p.1 p.2)⟩‖) := by
        rw [Finset.sum_add_distrib]; exact add_le_add hval heval
    _ ≤ ∑ p ∈ S.attach, (trinomialCoeff p.1 : ℝ) * (2 : ℝ) ^ p.1.2.1 * B :=
        Finset.sum_le_sum fun p _ ↦ hterm p
    _ = (∑ p ∈ S, (trinomialCoeff p : ℝ) * (2 : ℝ) ^ p.2.1) * B := by
        rw [← Finset.sum_mul, Finset.sum_attach S (fun p ↦ (trinomialCoeff p : ℝ) * 2 ^ p.2.1)]
    _ ≤ (4 : ℝ) ^ m * B := mul_le_mul_of_nonneg_right hsum hB

private lemma norm_iteratedOp_trinomial_term_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Module ℍᵐᵒᵖ X] [IsScalarTower ℝ ℍᵐᵒᵖ X] [CompleteSpace X]
    (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M τ : ℝ} (hT : IsMinimalGrowthOp T ω M) (hτ : 0 < τ) {k r m : ℕ}
    (x : DomainPowSpace T k) {α β γ : ℕ} (hm : α + β + γ = m) (hkr : k ≤ r + (2 * α + β))
    (hsub : r + (2 * α + β) - k ≤ 2 * m) :
    let s := rayPointCanonical τ ω
    let c := (trinomialCoeff (α, β, γ) : ℝ) * (-2 * s.re) ^ β * (‖s‖ ^ 2) ^ γ
    let v := c • iteratedMulSResolventOp T s (2 * α + β) m x.val
    ∃ hv : v ∈ T.domainPow r,
      ‖iteratedOp T r ⟨v, mem_iteratedOp_domain hv⟩‖ ≤
        (trinomialCoeff (α, β, γ) : ℝ) * (2 : ℝ) ^ β *
          ((τ ^ (β + 2 * γ) * ((1 + 3 * M) ^ m / τ ^ (2 * m - (r + (2 * α + β) - k)))) *
            ‖x.evalOp‖) := by
  let _ : CompleteSpace (DomainPowSpace T 1) := hT.closed
  have hM0 : 0 ≤ M := hT.const_nonneg; set s := rayPointCanonical τ ω
  have hs_ray : s ∈ sRay ω := rayPointCanonical_mem_sRay hτ ω
  have hs_res := hT.ray_subset hs_ray; have hs_norm : ‖s‖ = τ := norm_rayPointCanonical hτ.le ω
  set c : ℝ := (trinomialCoeff (α, β, γ) : ℝ) * (-2 * s.re) ^ β * (‖s‖ ^ 2) ^ γ
  have hRmx : ((sResolventOp T s) ^ m) x.val ∈ T.domainPow (r + (2 * α + β)) :=
    T.domainPow_antitone (by omega : r + (2 * α + β) ≤ k + 2 * m)
      (sResolventOp_pow_mem_domainPow_add hs_res m x.mem_domainPow)
  have hu_mem : iteratedMulSResolventOp T s (2 * α + β) m x.val ∈ T.domainPow r := by
    rw [iteratedMulSResolventOp_apply hs_res (by omega) x.val]
    exact (mem_domainPow_add (m := r) (n := 2 * α + β)).mp hRmx |>.2
  have hv_mem : c • iteratedMulSResolventOp T s (2 * α + β) m x.val ∈ T.domainPow r := by
    rw [← op_smul_coe_real]; exact Submodule.smul_mem _ _ hu_mem
  refine ⟨hv_mem, ?_⟩
  have hsmul : iteratedOp T r ⟨c • iteratedMulSResolventOp T s (2 * α + β) m x.val,
      mem_iteratedOp_domain hv_mem⟩ = c • iteratedOp T r ⟨_, mem_iteratedOp_domain hu_mem⟩ :=
    DomainPowSpace.evalOp_smul_real c (DomainPowSpace.ofMem _ hu_mem)
  have hiter : iteratedOp T r ⟨_, mem_iteratedOp_domain hu_mem⟩ =
      iteratedMulSResolventOp T s (r + (2 * α + β) - k) m x.evalOp :=
    ((iteratedOp_congr rfl (iteratedMulSResolventOp_apply hs_res (by omega) x.val)).trans
      (iteratedOp_add_apply T r (2 * α + β) hRmx).symm).trans
      (iteratedOp_sResolventOp_pow_eq_iteratedMul hs_res hkr hsub x.mem_domainPow)
  have hc_le : |c| ≤ (trinomialCoeff (α, β, γ) : ℝ) * (2 : ℝ) ^ β * τ ^ (β + 2 * γ) := by
    have hre : |-2 * s.re| ≤ 2 * τ := by
      rw [abs_mul, abs_neg, abs_of_pos zero_lt_two, ← hs_norm]
      exact mul_le_mul_of_nonneg_left (abs_re_le_norm_quat_aux s) zero_le_two
    dsimp only [c]
    rw [abs_mul, abs_mul, Nat.abs_cast, abs_pow, abs_pow, abs_of_nonneg (sq_nonneg ‖s‖), hs_norm]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (abs_nonneg _) hre β) (Nat.cast_nonneg _)) (by positivity)).trans_eq
      (by rw [mul_pow, ← pow_mul, pow_add]; ring)
  have hop : ‖iteratedMulSResolventOp T s (r + (2 * α + β) - k) m x.evalOp‖ ≤
      ((1 + 3 * M) ^ m / τ ^ (2 * m - (r + (2 * α + β) - k))) * ‖x.evalOp‖ := by
    have hnb := norm_iteratedMulSResolventOp_le T hT hsub hs_ray; rw [hs_norm] at hnb
    exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hnb (norm_nonneg _))
  rw [hsmul, norm_smul, Real.norm_eq_abs, hiter]
  exact (mul_le_mul hc_le hop (norm_nonneg _) (by positivity)).trans_eq (by ring)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Module ℍᵐᵒᵖ X]
  [NormSMulClass ℍᵐᵒᵖ X] [IsScalarTower ℝ ℍᵐᵒᵖ X]

/-- **$K$-functional decay estimate for $D(T^k)$**: for a minimal-growth operator $T$ and integers
$n < k < m$, there exists $C \ge 0$ such that
$K(t, x) \le C t^{(k-n)/(m-n)} \|x\|_{D(T^k)}$ for all $t > 0$ and $x \in D(T^k)$, where $K$ is the
Peetre $K$-functional of $(D(T^n), D(T^m))$. -/
theorem exists_kFunctional_domainPowCouple_le [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) {n k m : ℕ} (hnk : n < k) (hkm : k < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ x : DomainPowSpace T k,
      (domainPowCouple T n m).kFunctional t (domainPowMidToSum T hT m hnk.le x) ≤
        C * t ^ (((k - n : ℕ) : ℝ) / ((m - n : ℕ) : ℝ)) * ‖x‖ := by
  let _ : CompleteSpace (DomainPowSpace T 1) := hT.closed
  have hM0 : 0 ≤ M := hT.const_nonneg
  set θ : ℝ := ((k - n : ℕ) : ℝ) / ((m - n : ℕ) : ℝ)
  have hmn_pos : (0 : ℝ) < ((m - n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ_pos : 0 < θ := div_pos (Nat.cast_pos.mpr (by omega)) hmn_pos
  have hθ_le_one : θ ≤ 1 := by
    dsimp only [θ]; rw [div_le_one hmn_pos]; exact_mod_cast (by omega : k - n ≤ m - n)
  set jnk := domainPowSpaceEmbedCLM T hT hnk.le
  set C : ℝ := max ‖jnk‖ (3 * (4 + 12 * M) ^ m)
  refine ⟨C, le_trans (opNorm_nonneg jnk) (le_max_left _ _), fun t ht x ↦ ?_⟩
  rcases le_total 1 t with ht1 | ht1
  · have hk_le : (domainPowCouple T n m).kFunctional t (domainPowMidToSum T hT m hnk.le x) ≤
        ‖jnk x‖ := by
      rw [QuatCompatibleCouple.kFunctional_def, domainPowMidToSum_apply,
        QuatCompatibleCouple.fstToSum_apply]
      exact (domainPowCouple T n m).realCouple.kFunctional_fstToSum_le ht.le (jnk x)
    calc (domainPowCouple T n m).kFunctional t (domainPowMidToSum T hT m hnk.le x)
        ≤ ‖jnk x‖ := hk_le
      _ ≤ ‖jnk‖ * ‖x‖ := le_opNorm jnk x
      _ ≤ C * 1 * ‖x‖ := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x)
      _ ≤ C * t ^ θ * ‖x‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.one_le_rpow ht1 hθ_pos.le) (le_trans (opNorm_nonneg jnk) (le_max_left _ _)))
            (norm_nonneg x)
  · set τ : ℝ := t ^ (-(1 : ℝ) / ((m - n : ℕ) : ℝ))
    have hτ_ge1 : 1 ≤ τ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hmn_pos.le)
    have hτ_pos : 0 < τ := zero_lt_one.trans_le hτ_ge1
    set s : ℍ := rayPointCanonical τ ω
    have hs_res := hT.ray_subset (rayPointCanonical_mem_sRay hτ_pos ω)
    let f : ℕ × ℕ × ℕ → X := fun p ↦
      ((trinomialCoeff p : ℝ) * (-2 * s.re) ^ p.2.1 * (‖s‖ ^ 2) ^ p.2.2) •
        iteratedMulSResolventOp T s (2 * p.1 + p.2.1) m x.val
    set Sa := (trinomialIndices m).filter fun p ↦ k ≤ 2 * p.1 + p.2.1
    set Sb := (trinomialIndices m).filter fun p ↦ ¬ (k ≤ 2 * p.1 + p.2.1)
    have hsplit_x : ∑ p ∈ Sa, f p + ∑ p ∈ Sb, f p = x.val := by
      rw [Finset.sum_filter_add_sum_filter_not]
      exact (apply_eq_sum_trinomial_iteratedMulSResolventOp hs_res m x.val).symm
    have hf_mem_n : ∀ p ∈ Sa, f p ∈ T.domainPow n := fun ⟨α, β, γ⟩ hp ↦
      (norm_iteratedOp_trinomial_term_le T hT hτ_pos x
        (mem_trinomialIndices.mp (Finset.mem_filter.mp hp).1)
        (by have := (Finset.mem_filter.mp hp).2; omega)
        (by have := mem_trinomialIndices.mp (Finset.mem_filter.mp hp).1; omega)).1
    have hf_mem_m : ∀ p ∈ Sb, f p ∈ T.domainPow m := fun ⟨α, β, γ⟩ hp ↦
      (norm_iteratedOp_trinomial_term_le T hT hτ_pos x
        (mem_trinomialIndices.mp (Finset.mem_filter.mp hp).1)
        (by have := mem_trinomialIndices.mp (Finset.mem_filter.mp hp).1; omega)
        (by have := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2; omega)).1
    set a := DomainPowSpace.ofMem (∑ p ∈ Sa, f p) (Submodule.sum_mem _ hf_mem_n)
    set b := DomainPowSpace.ofMem (∑ p ∈ Sb, f p) (Submodule.sum_mem _ hf_mem_m)
    have hdecomp : (domainPowCouple T n m).fstToSum a + (domainPowCouple T n m).sndToSum b =
        domainPowMidToSum T hT m hnk.le x :=
      (domainPowCouple T n m).sumSpaceEmbed_injective <| by
        rw [map_add, (domainPowCouple T n m).sumSpaceEmbed_fstToSum,
          (domainPowCouple T n m).sumSpaceEmbed_sndToSum, sumSpaceEmbed_domainPowMidToSum,
          domainPowCouple_embed₀, domainPowCouple_embed₁, DomainPowSpace.valCLM_apply,
          DomainPowSpace.valCLM_apply, DomainPowSpace.val_ofMem, DomainPowSpace.val_ofMem, hsplit_x]
    have ha_norm : ‖a‖ ≤ 2 * (4 + 12 * M) ^ m * τ ^ (-((k - n : ℕ) : ℝ)) * ‖x.evalOp‖ := by
      have hkn_le : ((k - n : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k n
      have hτ_cmp : τ ^ (-(k : ℝ)) ≤ τ ^ (-((k - n : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hτ_ge1 (by linarith)
      have ha_base := norm_domainPowSpace_sum_trinomial_le T (Finset.filter_subset _ _) hf_mem_n
        (B := (1 + 3 * M) ^ m * (τ ^ (-(k : ℝ)) + τ ^ (-((k - n : ℕ) : ℝ))) * ‖x.evalOp‖)
        (by positivity) fun ⟨⟨α, β, γ⟩, hp⟩ ↦ by
          have hmem := Finset.mem_filter.mp hp
          have hm : α + β + γ = m := mem_trinomialIndices.mp hmem.1
          have hge : k ≤ 2 * α + β := hmem.2
          obtain ⟨_, hb0⟩ := norm_iteratedOp_trinomial_term_le T hT hτ_pos (r := 0) x hm
            (by omega) (by omega)
          obtain ⟨_, hbn⟩ := norm_iteratedOp_trinomial_term_le T hT hτ_pos (r := n) x hm
            (by omega) (by omega)
          rw [trinomial_pow_cancel_neg hτ_pos
            (by omega : 2 * m - (0 + (2 * α + β) - k) = β + 2 * γ + k)] at hb0
          rw [trinomial_pow_cancel_neg hτ_pos
            (by omega : 2 * m - (n + (2 * α + β) - k) = β + 2 * γ + (k - n))] at hbn
          have hb0' : ‖f (α, β, γ)‖ ≤ (trinomialCoeff (α, β, γ) : ℝ) * (2 : ℝ) ^ β *
              ((1 + 3 * M) ^ m * τ ^ (-(k : ℝ)) * ‖x.evalOp‖) := by
            simpa only [iteratedOp_zero_apply] using hb0
          linarith
      have h4 : (4 : ℝ) ^ m * (1 + 3 * M) ^ m = (4 + 12 * M) ^ m := by
        rw [← mul_pow]; congr 1; ring
      have ha_step : (4 : ℝ) ^ m * ((1 + 3 * M) ^ m * (τ ^ (-(k : ℝ)) + τ ^ (-((k - n : ℕ) : ℝ))) *
          ‖x.evalOp‖) ≤ 2 * (4 + 12 * M) ^ m * τ ^ (-((k - n : ℕ) : ℝ)) * ‖x.evalOp‖ := by
        calc (4 : ℝ) ^ m * ((1 + 3 * M) ^ m * (τ ^ (-(k : ℝ)) + τ ^ (-((k - n : ℕ) : ℝ))) *
              ‖x.evalOp‖)
            ≤ (4 : ℝ) ^ m * ((1 + 3 * M) ^ m * (τ ^ (-((k - n : ℕ) : ℝ)) +
                τ ^ (-((k - n : ℕ) : ℝ))) * ‖x.evalOp‖) := by gcongr
          _ = 2 * ((4 : ℝ) ^ m * (1 + 3 * M) ^ m) * τ ^ (-((k - n : ℕ) : ℝ)) * ‖x.evalOp‖ := by ring
          _ = 2 * (4 + 12 * M) ^ m * τ ^ (-((k - n : ℕ) : ℝ)) * ‖x.evalOp‖ := by rw [h4]
      exact ha_base.trans ha_step
    have hb_norm : ‖b‖ ≤ (4 + 12 * M) ^ m * (‖x.val‖ + τ ^ (((m - k : ℕ) : ℝ)) * ‖x.evalOp‖) := by
      have hb_base := norm_domainPowSpace_sum_trinomial_le T (Finset.filter_subset _ _) hf_mem_m
        (B := (1 + 3 * M) ^ m * (‖x.val‖ + τ ^ (((m - k : ℕ) : ℝ)) * ‖x.evalOp‖))
        (by positivity) fun ⟨⟨α, β, γ⟩, hp⟩ ↦ by
          have hmem := Finset.mem_filter.mp hp
          have hm : α + β + γ = m := mem_trinomialIndices.mp hmem.1
          have hlt : 2 * α + β < k := Nat.lt_of_not_ge hmem.2
          let x0 : DomainPowSpace T 0 := DomainPowSpace.ofMem x.val (by simp)
          obtain ⟨_, hb0⟩ := norm_iteratedOp_trinomial_term_le T hT hτ_pos (r := 0) x0 hm
            (by omega) (by omega)
          obtain ⟨_, hbm⟩ := norm_iteratedOp_trinomial_term_le T hT hτ_pos (r := m) x hm
            (by omega) (by omega)
          rw [show 2 * m - (0 + (2 * α + β) - 0) = β + 2 * γ by omega,
            mul_div_cancel₀ _ (pow_ne_zero _ hτ_pos.ne')] at hb0
          rw [trinomial_pow_cancel_pos hτ_pos
            (by omega : β + 2 * γ = (2 * m - (m + (2 * α + β) - k)) + (m - k))] at hbm
          have hb0' : ‖f (α, β, γ)‖ ≤ (trinomialCoeff (α, β, γ) : ℝ) * (2 : ℝ) ^ β *
              ((1 + 3 * M) ^ m * ‖x.val‖) := by
            have h0eq : x0.evalOp = x.val := rfl
            rw [h0eq] at hb0; exact hb0
          linarith
      exact hb_base.trans_eq (by rw [← mul_assoc, ← mul_pow]; congr 2; ring)
    have hτ_kn : τ ^ (-((k - n : ℕ) : ℝ)) = t ^ θ := by
      dsimp only [τ, θ]; rw [← Real.rpow_mul ht.le]; congr 1; ring
    have hτ_mk : t * τ ^ (((m - k : ℕ) : ℝ)) = t ^ θ := by
      have hsum : ((m - k : ℕ) : ℝ) + ((k - n : ℕ) : ℝ) = ((m - n : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (m - k) + (k - n) = m - n)
      have heq : 1 + -(1 : ℝ) / ((m - n : ℕ) : ℝ) * ((m - k : ℕ) : ℝ) =
          ((k - n : ℕ) : ℝ) / ((m - n : ℕ) : ℝ) := by field_simp [hmn_pos.ne']; linarith
      dsimp only [τ, θ]
      rw [← Real.rpow_mul ht.le, ← Real.rpow_one_add' ht.le (heq.symm ▸ hθ_pos.ne'), heq]
    have ht_le_tθ : t ≤ t ^ θ := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht ht1 hθ_le_one
    have hk_ab : (domainPowCouple T n m).kFunctional t (domainPowMidToSum T hT m hnk.le x) ≤
        ‖a‖ + t * ‖b‖ := by
      rw [QuatCompatibleCouple.kFunctional_def]
      exact (domainPowCouple T n m).realCouple.kFunctional_le ht.le hdecomp
    calc (domainPowCouple T n m).kFunctional t (domainPowMidToSum T hT m hnk.le x)
        ≤ ‖a‖ + t * ‖b‖ := hk_ab
      _ ≤ 2 * (4 + 12 * M) ^ m * τ ^ (-((k - n : ℕ) : ℝ)) * ‖x.evalOp‖ +
            t * ((4 + 12 * M) ^ m * (‖x.val‖ + τ ^ (((m - k : ℕ) : ℝ)) * ‖x.evalOp‖)) :=
          add_le_add ha_norm (mul_le_mul_of_nonneg_left hb_norm ht.le)
      _ = (4 + 12 * M) ^ m * (3 * t ^ θ * ‖x.evalOp‖ + t * ‖x.val‖) := by
          rw [hτ_kn]; linear_combination (4 + 12 * M) ^ m * ‖x.evalOp‖ * hτ_mk
      _ ≤ (4 + 12 * M) ^ m * (3 * t ^ θ * ‖x.evalOp‖ + 3 * t ^ θ * ‖x.val‖) := by
          gcongr; linarith [Real.rpow_nonneg ht.le θ]
      _ = 3 * (4 + 12 * M) ^ m * t ^ θ * ‖x‖ := by
          rw [DomainSpace.norm_def x]
          change _ = 3 * (4 + 12 * M) ^ m * t ^ θ * (‖x.val‖ + ‖x.evalOp‖); ring
      _ ≤ C * t ^ θ * ‖x‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht.le _))
            (norm_nonneg x)

/-- **Class $K_{(k-n)/(m-n)}$ membership of $D(T^k)$**: for a minimal-growth operator $T$ on a
right quaternionic Banach space $X$ and integers $n < k < m$,
$D(T^k) \in K_{(k-n)/(m-n)}(D(T^n), D(T^m))$. -/
theorem domainPowSpace_inClassK [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) {n k m : ℕ} (hnk : n < k) (hkm : k < m) :
    (domainPowCouple T n m).InClassK (((k - n : ℕ) : ℝ) / ((m - n : ℕ) : ℝ))
      (domainPowInterToMid T hT n hkm.le) (domainPowMidToSum T hT m hnk.le) :=
  ⟨isQuatIntermediate_domainPowSpace T hT hnk.le hkm.le,
    exists_kFunctional_domainPowCouple_le T hT hnk hkm⟩

end ClassKIntermediate

/-! ### 4. Domain-Power Reiteration Corollary and $\ell^2(\mathbb{N}, \mathbb{H})$ Witness -/

section DomainPowReiteration

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Module ℍᵐᵒᵖ X]
  [NormSMulClass ℍᵐᵒᵖ X] [IsScalarTower ℝ ℍᵐᵒᵖ X]

/-- The quaternionic compatible couple `(D(T^{k₀}), D(T^{k₁}))` embedded into `D(T^n) + D(T^m)`. -/
def domainPowSubCouple [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) {n m k₀ k₁ : ℕ} (hnk₀ : n ≤ k₀) (hnk₁ : n ≤ k₁) :
    QuatCompatibleCouple (DomainPowSpace T k₀) (DomainPowSpace T k₁)
      (domainPowCouple T n m).SumSpace :=
  QuatCompatibleCouple.ofCLM (domainPowMidToSum T hT m hnk₀) (domainPowMidToSum T hT m hnk₁)
    (domainPowMidToSum_injective T hT m hnk₀) (domainPowMidToSum_injective T hT m hnk₁)

@[simp, grind =] theorem domainPowSubCouple_embed₀ [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) {n m k₀ k₁ : ℕ} (hnk₀ : n ≤ k₀) (hnk₁ : n ≤ k₁) :
    (domainPowSubCouple T hT (m := m) hnk₀ hnk₁).embed₀ = domainPowMidToSum T hT m hnk₀ :=
  QuatCompatibleCouple.embed₀_ofCLM _ _ _ _

@[simp, grind =] theorem domainPowSubCouple_embed₁ [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) {n m k₀ k₁ : ℕ} (hnk₀ : n ≤ k₀) (hnk₁ : n ≤ k₁) :
    (domainPowSubCouple T hT (m := m) hnk₀ hnk₁).embed₁ = domainPowMidToSum T hT m hnk₁ :=
  QuatCompatibleCouple.embed₁_ofCLM _ _ _ _

/-- **Domain-power reiteration isomorphism**: combining intermediate-space reiteration with the
$J$- and $K$-class memberships of $D(T^{k_0})$ and $D(T^{k_1})$ between $D(T^n)$ and $D(T^m)$
($n < k_0, k_1 < m$, $k_0 \neq k_1$), we obtain a canonical topological right $\mathbb{H}$-linear
isomorphism
`(D(T^{k₀}), D(T^{k₁}))_{θ, p} ≃L[ℍᵐᵒᵖ] (D(T^n), D(T^m))_{(1 - θ)θ₀ + θθ₁, p}`
with $\theta_i = (k_i - n) / (m - n)$, preserving underlying elements in $D(T^n) + D(T^m)$. -/
def domainPowReiterateEquiv [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) {n m k₀ k₁ : ℕ} (hnk₀ : n < k₀) (hk₀m : k₀ < m)
    (hnk₁ : n < k₁) (hk₁m : k₁ < m) (hne : k₀ ≠ k₁) {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (domainPowSubCouple T hT (m := m) hnk₀.le hnk₁.le).InterpSpace θ p ≃L[ℍᵐᵒᵖ]
      (domainPowCouple T n m).InterpSpace
        ((1 - θ) * (((k₀ - n : ℕ) : ℝ) / ((m - n : ℕ) : ℝ)) +
          θ * (((k₁ - n : ℕ) : ℝ) / ((m - n : ℕ) : ℝ))) p :=
  let _ : CompleteSpace (DomainPowSpace T k₀) := completeSpace_domainPowSpace T hT k₀
  let _ : CompleteSpace (DomainPowSpace T k₁) := completeSpace_domainPowSpace T hT k₁
  have hmn : (0 : ℝ) < ((m - n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ₀ : (((k₀ - n : ℕ) : ℝ) / ((m - n : ℕ) : ℝ)) ∈ Ioo 0 1 :=
    ⟨div_pos (Nat.cast_pos.mpr (by omega)) hmn,
      (div_lt_one hmn).mpr (by exact_mod_cast (by omega : k₀ - n < m - n))⟩
  have hθ₁ : (((k₁ - n : ℕ) : ℝ) / ((m - n : ℕ) : ℝ)) ∈ Ioo 0 1 :=
    ⟨div_pos (Nat.cast_pos.mpr (by omega)) hmn,
      (div_lt_one hmn).mpr (by exact_mod_cast (by omega : k₁ - n < m - n))⟩
  have hθne : (((k₀ - n : ℕ) : ℝ) / ((m - n : ℕ) : ℝ)) ≠
      (((k₁ - n : ℕ) : ℝ) / ((m - n : ℕ) : ℝ)) := fun h ↦ by
    have hnum : ((k₀ - n : ℕ) : ℝ) = ((k₁ - n : ℕ) : ℝ) := by
      have := congrArg (· * ((m - n : ℕ) : ℝ)) h
      rwa [div_mul_cancel₀ _ hmn.ne', div_mul_cancel₀ _ hmn.ne'] at this
    have hnat : k₀ - n = k₁ - n := by exact_mod_cast hnum
    omega
  (domainPowCouple T n m).reiterateInterpEquiv (domainPowSubCouple T hT (m := m) hnk₀.le hnk₁.le)
    hθ₀ hθ₁ hθne hθ p
    (j₀ := domainPowInterToMid T hT n hk₀m.le) (j₁ := domainPowInterToMid T hT n hk₁m.le)
    (by
      rw [domainPowSubCouple_embed₀]
      exact ⟨domainPowSpace_inClassJ T hT hnk₀ hk₀m, domainPowSpace_inClassK T hT hnk₀ hk₀m⟩)
    (by
      rw [domainPowSubCouple_embed₁]
      exact ⟨domainPowSpace_inClassJ T hT hnk₁ hk₁m, domainPowSpace_inClassK T hT hnk₁ hk₁m⟩)

/-- `domainPowReiterateEquiv` commutes with the canonical inclusions into `D(T^n) + D(T^m)`. -/
@[simp, grind =] theorem toSum_domainPowReiterateEquiv [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X)
    {ω M : ℝ} (hT : IsMinimalGrowthOp T ω M) {n m k₀ k₁ : ℕ} (hnk₀ : n < k₀) (hk₀m : k₀ < m)
    (hnk₁ : n < k₁) (hk₁m : k₁ < m) (hne : k₀ ≠ k₁) {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (w : (domainPowSubCouple T hT (m := m) hnk₀.le hnk₁.le).InterpSpace θ p) :
    (domainPowCouple T n m).toSum
        ((1 - θ) * (((k₀ - n : ℕ) : ℝ) / ((m - n : ℕ) : ℝ)) +
          θ * (((k₁ - n : ℕ) : ℝ) / ((m - n : ℕ) : ℝ))) p
        (domainPowReiterateEquiv T hT hnk₀ hk₀m hnk₁ hk₁m hne hθ p w) =
      (domainPowSubCouple T hT (m := m) hnk₀.le hnk₁.le).sumSpaceEmbed
        ((domainPowSubCouple T hT (m := m) hnk₀.le hnk₁.le).toSum θ p w) := by
  let _ : CompleteSpace (DomainPowSpace T k₀) := completeSpace_domainPowSpace T hT k₀
  let _ : CompleteSpace (DomainPowSpace T k₁) := completeSpace_domainPowSpace T hT k₁
  exact (domainPowCouple T n m).toSum_reiterateInterpEquiv
    (domainPowSubCouple T hT (m := m) hnk₀.le hnk₁.le) _ _ _ hθ p
    (j₀ := domainPowInterToMid T hT n hk₀m.le) (j₁ := domainPowInterToMid T hT n hk₁m.le) _ _ w

/-- Set equality in $D(T^n) + D(T^m)$ between $(D(T^{k_0}), D(T^{k_1}))_{\theta, p}$ and
$(D(T^n), D(T^m))_{(1 - \theta)\theta_0 + \theta\theta_1, p}$. -/
theorem range_domainPowReiterate_eq [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) {n m k₀ k₁ : ℕ} (hnk₀ : n < k₀) (hk₀m : k₀ < m)
    (hnk₁ : n < k₁) (hk₁m : k₁ < m) (hne : k₀ ≠ k₁) {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Set.range ((domainPowSubCouple T hT (m := m) hnk₀.le hnk₁.le).sumSpaceEmbed ∘
        (domainPowSubCouple T hT (m := m) hnk₀.le hnk₁.le).toSum θ p) =
      Set.range ((domainPowCouple T n m).toSum
        ((1 - θ) * (((k₀ - n : ℕ) : ℝ) / ((m - n : ℕ) : ℝ)) +
          θ * (((k₁ - n : ℕ) : ℝ) / ((m - n : ℕ) : ℝ))) p) := by
  set e := domainPowReiterateEquiv T hT hnk₀ hk₀m hnk₁ hk₁m hne hθ p
  ext u
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨e w,
      (toSum_domainPowReiterateEquiv T hT hnk₀ hk₀m hnk₁ hk₁m hne hθ p w).trans hw⟩,
    fun ⟨v, hv⟩ ↦ ⟨e.symm v, ?_⟩⟩
  change (domainPowSubCouple T hT (m := m) hnk₀.le hnk₁.le).sumSpaceEmbed
      ((domainPowSubCouple T hT (m := m) hnk₀.le hnk₁.le).toSum θ p (e.symm v)) = u
  rw [← toSum_domainPowReiterateEquiv T hT hnk₀ hk₀m hnk₁ hk₁m hne hθ p (e.symm v),
    e.apply_symm_apply, hv]

/-- Two-sided norm equivalence for `domainPowReiterateEquiv`. -/
theorem exists_norm_equiv_domainPowReiterateEquiv [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X)
    {ω M : ℝ} (hT : IsMinimalGrowthOp T ω M) {n m k₀ k₁ : ℕ} (hnk₀ : n < k₀) (hk₀m : k₀ < m)
    (hnk₁ : n < k₁) (hk₁m : k₁ < m) (hne : k₀ ≠ k₁) {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ c₁ > 0, ∃ c₂ > 0,
      ∀ w : (domainPowSubCouple T hT (m := m) hnk₀.le hnk₁.le).InterpSpace θ p,
        c₁ * ‖w‖ ≤ ‖domainPowReiterateEquiv T hT hnk₀ hk₀m hnk₁ hk₁m hne hθ p w‖ ∧
        ‖domainPowReiterateEquiv T hT hnk₀ hk₀m hnk₁ hk₁m hne hθ p w‖ ≤ c₂ * ‖w‖ := by
  set e := domainPowReiterateEquiv T hT hnk₀ hk₀m hnk₁ hk₁m hne hθ p
  let f := toRealCLM e.toContinuousLinearMap; let g := toRealCLM e.symm.toContinuousLinearMap
  refine ⟨(‖g‖ + 1)⁻¹, by positivity, ‖f‖ + 1, by positivity, fun w ↦ ⟨?_, ?_⟩⟩
  · rw [inv_mul_le_iff₀ (by positivity)]
    calc ‖w‖ = ‖g (e w)‖ := by change ‖w‖ = ‖e.symm (e w)‖; rw [e.symm_apply_apply]
      _ ≤ ‖g‖ * ‖e w‖ := g.le_opNorm (e w)
      _ ≤ (‖g‖ + 1) * ‖e w‖ := by nlinarith [norm_nonneg (e w)]
  · exact (f.le_opNorm w).trans (by nlinarith [norm_nonneg w])

end DomainPowReiteration

section IntendedDomainWitness

private def diagZeroBasis : QuatSeqL2 :=
  lp.single (E := fun _ : ℕ ↦ ℍ) (2 : ℝ≥0∞) (0 : ℕ) (1 : ℍ)

private lemma diagZeroBasis_apply (j : ℕ) :
    diagZeroBasis j = if j = 0 then (1 : ℍ) else 0 := by
  by_cases hj : j = 0 <;> simp [diagZeroBasis, lp.single_apply, hj]

private lemma diagMultOp_diagZeroBasis_mem (r : ℕ) : diagZeroBasis ∈ diagMultOp.domainPow r := by
  induction r with
  | zero => exact (by simp : diagZeroBasis ∈ diagMultOp.domainPow 0)
  | succ r ih =>
    have hmem1 : diagZeroBasis ∈ diagMultOp.domain := by
      rw [mem_diagMultOp_domain]
      have hfun : (fun j : ℕ ↦ ((j : ℝ) + 1) • diagZeroBasis j) = fun j : ℕ ↦ diagZeroBasis j := by
        funext j; rw [diagZeroBasis_apply]; split_ifs with hj <;> simp_all
      exact hfun ▸ lp.memℓp diagZeroBasis
    have hfix : diagMultOp ⟨diagZeroBasis, hmem1⟩ = diagZeroBasis := by
      apply lp.ext; funext j; rw [diagMultOp_apply, diagZeroBasis_apply]
      split_ifs with hj <;> simp_all
    exact LinearPMap.mem_domainPow_succ.mpr ⟨hmem1, by rw [hfix]; exact ih⟩

private lemma diagMultOp_domainPowReiterate_ne_zero :
    ∃ w : (domainPowSubCouple diagMultOp isMinimalGrowthOp_diagMultOp (m := 3)
        (by decide : 0 ≤ 1) (by decide : 0 ≤ 2)).InterpSpace (1 / 2) 2,
      w ≠ 0 ∧ domainPowReiterateEquiv diagMultOp isMinimalGrowthOp_diagMultOp
        (by decide : 0 < 1) (by decide : 1 < 3) (by decide : 0 < 2) (by decide : 2 < 3)
        (by decide : (1 : ℕ) ≠ 2) ⟨by norm_num, by norm_num⟩ 2 w ≠ 0 := by
  have hT := isMinimalGrowthOp_diagMultOp
  have hθ : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  let x3 := DomainPowSpace.ofMem (T := diagMultOp) (n := 3) diagZeroBasis
    (diagMultOp_diagZeroBasis_mem 3)
  let x1 := domainPowSpaceEmbedCLM diagMultOp hT (by decide : 1 ≤ 3) x3
  let x2 := domainPowSpaceEmbedCLM diagMultOp hT (by decide : 2 ≤ 3) x3
  let D := domainPowSubCouple diagMultOp hT (m := 3) (by decide : 0 ≤ 1) (by decide : 0 ≤ 2)
  have hD_inter : (x1, x2) ∈ D.realCouple.inter := by
    rw [TauCeti.CompatibleCouple.mem_inter_iff]; change D.embed₀ x1 = D.embed₁ x2
    rw [domainPowSubCouple_embed₀, domainPowSubCouple_embed₁]
    refine (domainPowCouple diagMultOp 0 3).sumSpaceEmbed_injective ?_
    rw [sumSpaceEmbed_domainPowMidToSum, sumSpaceEmbed_domainPowMidToSum]; rfl
  let w : D.InterpSpace (1 / 2) 2 := D.ofInter (1 / 2) 2 hθ ⟨(x1, x2), hD_inter⟩
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have h1' : D.fstToSum x1 = 0 := by
      have hof := D.toSum_ofInter hθ (p := 2) ⟨(x1, x2), hD_inter⟩
      rw [D.interFst_apply] at hof
      exact hof.symm.trans ((congrArg (D.toSum (1 / 2) 2) hw0).trans (map_zero _))
    have h2 : D.sumSpaceEmbed (D.fstToSum x1) = 0 := by rw [h1', map_zero]
    rw [D.sumSpaceEmbed_fstToSum, domainPowSubCouple_embed₀] at h2
    have h3 : (domainPowCouple diagMultOp 0 3).sumSpaceEmbed
        (domainPowMidToSum diagMultOp hT 3 (by decide : 0 ≤ 1) x1) = 0 := by rw [h2, map_zero]
    rw [sumSpaceEmbed_domainPowMidToSum] at h3
    have hval := congr_fun (congrArg Subtype.val h3) 0; simp [x1, x3, diagZeroBasis_apply] at hval
  exact ⟨w, hw_ne, fun h0 ↦ hw_ne <| (domainPowReiterateEquiv diagMultOp hT (by decide : 0 < 1)
    (by decide : 1 < 3) (by decide : 0 < 2) (by decide : 2 < 3) (by decide : (1 : ℕ) ≠ 2) hθ 2)
    |>.injective (h0.trans (map_zero _).symm)⟩

/-- **Intended-domain specialization on `diagMultOp`**: instantiates $J$- and $K$-class membership
and `domainPowReiterateEquiv` on the unbounded diagonal multiplication operator `diagMultOp` on
$\ell^2(\mathbb{N}, \mathbb{H})$ at $n = 0 < k_0 = 1 < k_1 = 2 < m = 3$, $\theta = 1/2$, $p = 2$,
exhibiting a concrete nonzero element $x \in D(T^3)$ with non-commuting right quaternionic scalar
actions and nonzero image under the reiteration isomorphism. -/
theorem nonvacuity_domainIntermediate_diagMultOp :
    (domainPowCouple diagMultOp 0 3).InClassJ (((1 - 0 : ℕ) : ℝ) / ((3 - 0 : ℕ) : ℝ))
        (domainPowInterToMid diagMultOp isMinimalGrowthOp_diagMultOp 0 (by decide : 1 ≤ 3))
        (domainPowMidToSum diagMultOp isMinimalGrowthOp_diagMultOp 3 (by decide : 0 ≤ 1)) ∧
      (domainPowCouple diagMultOp 0 3).InClassK (((1 - 0 : ℕ) : ℝ) / ((3 - 0 : ℕ) : ℝ))
        (domainPowInterToMid diagMultOp isMinimalGrowthOp_diagMultOp 0 (by decide : 1 ≤ 3))
        (domainPowMidToSum diagMultOp isMinimalGrowthOp_diagMultOp 3 (by decide : 0 ≤ 1)) ∧
      (domainPowCouple diagMultOp 0 3).InClassJ (((2 - 0 : ℕ) : ℝ) / ((3 - 0 : ℕ) : ℝ))
        (domainPowInterToMid diagMultOp isMinimalGrowthOp_diagMultOp 0 (by decide : 2 ≤ 3))
        (domainPowMidToSum diagMultOp isMinimalGrowthOp_diagMultOp 3 (by decide : 0 ≤ 2)) ∧
      (domainPowCouple diagMultOp 0 3).InClassK (((2 - 0 : ℕ) : ℝ) / ((3 - 0 : ℕ) : ℝ))
        (domainPowInterToMid diagMultOp isMinimalGrowthOp_diagMultOp 0 (by decide : 2 ≤ 3))
        (domainPowMidToSum diagMultOp isMinimalGrowthOp_diagMultOp 3 (by decide : 0 ≤ 2)) ∧
      (∃ x : DomainPowSpace diagMultOp 3,
        x ≠ 0 ∧ (x <• (⟨0, 1, 0, 0⟩ : ℍ)) <• (⟨0, 0, 1, 0⟩ : ℍ) ≠
          (x <• (⟨0, 0, 1, 0⟩ : ℍ)) <• (⟨0, 1, 0, 0⟩ : ℍ)) ∧
      (∃ w : (domainPowSubCouple diagMultOp isMinimalGrowthOp_diagMultOp (m := 3)
          (by decide : 0 ≤ 1) (by decide : 0 ≤ 2)).InterpSpace (1 / 2) 2,
        w ≠ 0 ∧ domainPowReiterateEquiv diagMultOp isMinimalGrowthOp_diagMultOp
          (by decide : 0 < 1) (by decide : 1 < 3) (by decide : 0 < 2) (by decide : 2 < 3)
          (by decide : (1 : ℕ) ≠ 2) ⟨by norm_num, by norm_num⟩ 2 w ≠ 0) := by
  have hT := isMinimalGrowthOp_diagMultOp
  let x3 : DomainPowSpace diagMultOp 3 :=
    DomainPowSpace.ofMem diagZeroBasis (diagMultOp_diagZeroBasis_mem 3)
  have hx3_ne : x3 ≠ 0 := fun h0 ↦ by
    have hv : diagZeroBasis = 0 := congrArg DomainSpace.val h0
    have h0' := congr_fun (congrArg Subtype.val hv) 0; simp [diagZeroBasis_apply] at h0'
  have hx3_noncomm : (x3 <• (⟨0, 1, 0, 0⟩ : ℍ)) <• (⟨0, 0, 1, 0⟩ : ℍ) ≠
      (x3 <• (⟨0, 0, 1, 0⟩ : ℍ)) <• (⟨0, 1, 0, 0⟩ : ℍ) := fun hcomm ↦ by
    have hv := congrArg DomainSpace.val hcomm
    rw [DomainSpace.val_op_smul, DomainSpace.val_op_smul,
      DomainSpace.val_op_smul, DomainSpace.val_op_smul] at hv
    have hval := congr_fun (congrArg Subtype.val hv) 0
    change ((diagZeroBasis 0) <• (⟨0, 1, 0, 0⟩ : ℍ)) <• (⟨0, 0, 1, 0⟩ : ℍ) =
      ((diagZeroBasis 0) <• (⟨0, 0, 1, 0⟩ : ℍ)) <• (⟨0, 1, 0, 0⟩ : ℍ) at hval
    rw [diagZeroBasis_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hval
    have hk := congrArg QuaternionAlgebra.imK
      (hval : ((1 : ℍ) * ⟨0, 1, 0, 0⟩) * ⟨0, 0, 1, 0⟩ = ((1 : ℍ) * ⟨0, 0, 1, 0⟩) * ⟨0, 1, 0, 0⟩)
    norm_num at hk
  exact ⟨domainPowSpace_inClassJ diagMultOp hT (by decide : 0 < 1) (by decide : 1 < 3),
    domainPowSpace_inClassK diagMultOp hT (by decide : 0 < 1) (by decide : 1 < 3),
    domainPowSpace_inClassJ diagMultOp hT (by decide : 0 < 2) (by decide : 2 < 3),
    domainPowSpace_inClassK diagMultOp hT (by decide : 0 < 2) (by decide : 2 < 3),
    ⟨x3, hx3_ne, hx3_noncomm⟩, diagMultOp_domainPowReiterate_ne_zero⟩

end IntendedDomainWitness

end Papers.arxiv_2402_10383
