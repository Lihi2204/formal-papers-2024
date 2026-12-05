module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Tachi, "A Proper Definition of
   Higher Order Rigidity", arXiv:2410.15541, https://arxiv.org/abs/2410.15541. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15541.Defs

import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Order Rigidity Hierarchy, Classic Flex Sufficiency, and Arclength Scaling

Core mathematical results for Tomohiro Tachi's *A Proper Definition of Higher Order Rigidity*
(`arXiv:2410.15541`, `v1`), Sections 2 and 3:

* **Section 2 (Properness and Elongation Equivalence)**:
  - Positive arclength eventually on `(0, ∞)` for admissible pinned paths, monotonicity of
    `IsPinnedOrderFlexible` and `IsPinnedOrderRigid` (Theorem *Proper*: `n`-th order rigidity
    implies `(n + 1)`-th order rigidity and finite rigidity).
  - `edgeSqElongation` is `=Θ[𝓝[>] 0]` to `edgeElongation` whenever initial bar length is
    nonzero.
* **Section 3 (Taylor Expansion, Arclength Scaling, and Classic Sufficiency)**:
  - General Leibniz formula `iteratedDeriv_inner` for `iteratedDeriv k (fun t ↦ ⟪f t, g t⟫_ℝ)`
    and Taylor expansion of `edgeSqElongation` along smooth paths.
  - Asymptotic arclength `s(t) = Θ(t^m)` when `X` has first nonzero derivative at order `m ≥ 1`
    (`HasFiniteOrderAt`).
  - Sufficiency of classic `n`-th order flexes (`1 ≤ n`, `ξ 1 ≠ 0`) for proposed `n`-th order
    flexibility (Theorem *Classic `n`-th Order Flexibility is Sufficient*, using the intended
    hypothesis `ξ 1 ≠ 0` in place of the source typo `\vec X^{(0)} \neq \vec 0`).

## Main declarations

* `Papers.arxiv_2410_15541.isPinnedOrderFlexible_mono`,
  `Papers.arxiv_2410_15541.isPinnedOrderRigid_succ_of_isPinnedOrderRigid`,
  `Papers.arxiv_2410_15541.isPinnedFinitelyRigid_of_isPinnedOrderRigid`
* `Papers.arxiv_2410_15541.edgeSqElongation_isTheta_edgeElongation`
* `Papers.arxiv_2410_15541.iteratedDeriv_inner`,
  `Papers.arxiv_2410_15541.edgeSqElongation_taylor_isLittleO`,
  `Papers.arxiv_2410_15541.HasFiniteOrderAt`,
  `Papers.arxiv_2410_15541.HasFiniteOrderAt.arcLength_isTheta_pow`,
  `Papers.arxiv_2410_15541.isPinnedOrderFlexible_of_isClassicOrderFlex`

## Source correspondence

* Section 2 (`high-order-flexibility.tex` lines 138--157):
  - Eq. `D_e = \Theta(d_e)`: `edgeSqElongation_isTheta_edgeElongation`.
  - Theorem `Proper`: `isPinnedOrderRigid_succ_of_isPinnedOrderRigid`,
    `isPinnedFinitelyRigid_of_isPinnedOrderRigid`.
* Section 3 (`high-order-flexibility.tex` lines 163--187):
  - Eq. `\label{eq:expansion}`: `edgeSqElongation_taylor_isLittleO`.
  - Theorem `Classic n-th Order Flexibility is Sufficient`:
    `isPinnedOrderFlexible_of_isClassicOrderFlex`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2410_15541/RigidityErrata.lean` for
explicit counterexamples to the literal `\vec X^{(0)} \neq \vec 0` wording in Theorem `Classic`
and to the necessity direction of Theorem `First and Second Order` on flat spiraling `C^∞` paths.
-/

@[expose] public section

open scoped ContDiff EuclideanGeometry InnerProductSpace Topology
open Asymptotics Filter MeasureTheory

namespace Papers.arxiv_2410_15541

section HierarchyAndElongation

variable {V : Type*} [Fintype V] {d : ℕ}

/-- Every admissible pinned path has strictly positive arclength on sufficiently small positive
times `t > 0`. -/
theorem eventually_arcLength_pos_of_isAdmissiblePinnedPath
    {x₀ : V → EuclideanSpace ℝ (Fin d)} {P : Set V}
    {X : ℝ → V → EuclideanSpace ℝ (Fin d)} (hX : IsAdmissiblePinnedPath x₀ P X) :
    ∀ᶠ t in 𝓝[>] 0, 0 < arcLength X t := by
  filter_upwards [hX.2.2.2, self_mem_nhdsWithin] with t ht_ne ht_pos
  have hnonneg : 0 ≤ arcLength X t := arcLength_nonneg hX.1 ht_pos.le
  refine lt_of_le_of_ne hnonneg fun heq ↦ ht_ne ?_
  have hs_zero : ∀ τ ∈ Set.Icc (0 : ℝ) t, arcLength X τ = 0 := fun τ hτ ↦
    le_antisymm ((arcLength_mono hX.1 hτ.2).trans heq.symm.le) (arcLength_nonneg hX.1 hτ.1)
  have hspeed_Ioo : ∀ τ ∈ Set.Ioo (0 : ℝ) t, configNorm (deriv X τ) = 0 := fun τ hτ ↦ by
    have hEq : arcLength X =ᶠ[𝓝 τ] 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hτ] with s hs
      exact hs_zero s ⟨hs.1.le, hs.2.le⟩
    have hderiv := (hasDerivAt_arcLength hX.1 τ).deriv
    rw [hEq.deriv_eq, Pi.zero_def, deriv_const] at hderiv
    exact hderiv.symm
  have hspeed_zero : configNorm (deriv X 0) = 0 := by
    have hlim : Tendsto (fun τ ↦ configNorm (deriv X τ)) (𝓝[>] 0)
        (𝓝 (configNorm (deriv X 0))) :=
      (continuous_configNorm_deriv hX.1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ τ in 𝓝[>] 0, configNorm (deriv X τ) = 0 := by
      filter_upwards [Ioo_mem_nhdsGT ht_pos] with τ hτ
      exact hspeed_Ioo τ hτ
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  have hderiv_zero : ∀ τ ∈ Set.Ico (0 : ℝ) t, HasDerivWithinAt X 0 (Set.Ici τ) τ := by
    intro τ hτ
    have hdiff : DifferentiableAt ℝ X τ :=
      (hX.1.differentiable (by simp)).differentiableAt
    have hcn : configNorm (deriv X τ) = 0 := by
      rcases eq_or_lt_of_le hτ.1 with rfl | hpos
      · exact hspeed_zero
      · exact hspeed_Ioo τ ⟨hpos, hτ.2⟩
    have hd : deriv X τ = 0 := configNorm_eq_zero_iff.mp hcn
    exact (hd ▸ hdiff.hasDerivAt).hasDerivWithinAt
  have hconst := constant_of_has_deriv_right_zero
    (hX.1.continuous.continuousOn) hderiv_zero t ⟨ht_pos.le, le_rfl⟩
  exact hconst.trans hX.2.1

/-- Monotonicity of proposed `n`-th order flexibility: if `m ≤ n`, then `n`-th order
flexibility implies `m`-th order flexibility. -/
theorem isPinnedOrderFlexible_mono {G : SimpleGraph V} {x₀ : V → EuclideanSpace ℝ (Fin d)}
    {P : Set V} {m n : ℕ} (hmn : m ≤ n) (hflex : IsPinnedOrderFlexible G x₀ P n) :
    IsPinnedOrderFlexible G x₀ P m := by
  obtain ⟨X, hX, he⟩ := hflex
  refine ⟨X, hX, fun u v huv ↦ (he huv).trans_isBigO ?_⟩
  refine IsBigO.of_bound 1 ?_
  have hle1 : ∀ᶠ t in 𝓝[>] 0, arcLength X t ≤ 1 :=
    (tendsto_arcLength_nhdsGT_zero hX.1).eventually (Iic_mem_nhds zero_lt_one)
  filter_upwards [hle1, self_mem_nhdsWithin] with t ht1 ht_pos
  have ht0 : 0 ≤ arcLength X t := arcLength_nonneg hX.1 ht_pos.le
  rw [Real.norm_of_nonneg (pow_nonneg ht0 n), Real.norm_of_nonneg (pow_nonneg ht0 m), one_mul]
  exact pow_le_pow_of_le_one ht0 ht1 hmn

/-- Contrapositive of Theorem *Proper*: `(n + 1)`-th order flexibility implies `n`-th order
flexibility. -/
theorem isPinnedOrderFlexible_of_succ {G : SimpleGraph V} {x₀ : V → EuclideanSpace ℝ (Fin d)}
    {P : Set V} {n : ℕ} (h : IsPinnedOrderFlexible G x₀ P (n + 1)) :
    IsPinnedOrderFlexible G x₀ P n :=
  isPinnedOrderFlexible_mono (Nat.le_succ n) h

/-- Theorem *Proper* (part 1): `n`-th order rigidity implies `(n + 1)`-th order rigidity. -/
theorem isPinnedOrderRigid_succ_of_isPinnedOrderRigid {G : SimpleGraph V}
    {x₀ : V → EuclideanSpace ℝ (Fin d)} {P : Set V} {n : ℕ}
    (hrig : IsPinnedOrderRigid G x₀ P n) :
    IsPinnedOrderRigid G x₀ P (n + 1) :=
  fun h ↦ hrig (isPinnedOrderFlexible_of_succ h)

/-- Monotonicity of `IsPinnedOrderRigid` in the order `n`. -/
theorem isPinnedOrderRigid_mono {G : SimpleGraph V} {x₀ : V → EuclideanSpace ℝ (Fin d)}
    {P : Set V} {m n : ℕ} (hmn : m ≤ n) (hrig : IsPinnedOrderRigid G x₀ P m) :
    IsPinnedOrderRigid G x₀ P n :=
  fun h ↦ hrig (isPinnedOrderFlexible_mono hmn h)

/-- Contrapositive of Theorem *Proper* (part 2): finite flexibility implies `n`-th order
flexibility for every `n : ℕ`. -/
theorem isPinnedOrderFlexible_of_isPinnedFinitelyFlexible {G : SimpleGraph V}
    {x₀ : V → EuclideanSpace ℝ (Fin d)} {P : Set V}
    (hflex : IsPinnedFinitelyFlexible G x₀ P) (n : ℕ) :
    IsPinnedOrderFlexible G x₀ P n := by
  obtain ⟨X, hX, he⟩ := hflex
  refine ⟨X, hX, fun u v huv ↦ ?_⟩
  refine (Asymptotics.isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl
  filter_upwards [he] with t ht
  exact (ht huv).symm

/-- Theorem *Proper* (part 2): `n`-th order rigidity implies finite rigidity. -/
theorem isPinnedFinitelyRigid_of_isPinnedOrderRigid {G : SimpleGraph V}
    {x₀ : V → EuclideanSpace ℝ (Fin d)} {P : Set V} {n : ℕ}
    (hrig : IsPinnedOrderRigid G x₀ P n) :
    IsPinnedFinitelyRigid G x₀ P :=
  fun h ↦ hrig (isPinnedOrderFlexible_of_isPinnedFinitelyFlexible h n)

omit [Fintype V] in
/-- Along any continuous path through `x₀` and any bar with nonzero initial length `x₀ u ≠ x₀ v`,
squared elongation `D_e` and actual elongation `d_e` have the same asymptotic order `D_e = Θ(d_e)`
as `t → 0⁺`. -/
theorem edgeSqElongation_isTheta_edgeElongation {x₀ : V → EuclideanSpace ℝ (Fin d)}
    {X : ℝ → V → EuclideanSpace ℝ (Fin d)} (hcont : ContinuousAt X 0) (h0 : X 0 = x₀)
    {u v : V} (huv : x₀ u ≠ x₀ v) :
    (fun t ↦ edgeSqElongation x₀ u v (X t)) =Θ[𝓝[>] 0]
      fun t ↦ edgeElongation x₀ u v (X t) := by
  let c : ℝ := ‖x₀ u - x₀ v‖
  have hc : 0 < c := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
  have hlim : Tendsto (fun t ↦ ‖X t u - X t v‖ + c) (𝓝[>] 0) (𝓝 (2 * c)) := by
    have hXcont : ContinuousAt (fun t ↦ ‖X t u - X t v‖ + c) 0 :=
      ((((continuousAt_pi.mp hcont u).sub (continuousAt_pi.mp hcont v)).norm).add
        continuousAt_const)
    have hval : ‖X 0 u - X 0 v‖ + c = 2 * c := by rw [h0]; ring
    exact hval ▸ hXcont.tendsto.mono_left nhdsWithin_le_nhds
  have hbd : ∀ᶠ t in 𝓝[>] 0, ‖X t u - X t v‖ + c ∈ Set.Icc c (3 * c) :=
    hlim.eventually (Icc_mem_nhds (by linarith) (by linarith))
  refine ⟨IsBigO.of_bound (3 * c) ?_, IsBigO.of_bound c⁻¹ ?_⟩
  · filter_upwards [hbd] with t ht
    rw [edgeSqElongation_eq_mul_edgeElongation, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (hc.le.trans ht.1)]
    exact mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
  · filter_upwards [hbd] with t ht
    rw [Real.norm_eq_abs]
    have h1 : c * |edgeElongation x₀ u v (X t)| ≤
        (‖X t u - X t v‖ + c) * |edgeElongation x₀ u v (X t)| :=
      mul_le_mul_of_nonneg_right ht.1 (abs_nonneg _)
    calc |edgeElongation x₀ u v (X t)|
        = c⁻¹ * (c * |edgeElongation x₀ u v (X t)|) := by
            rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      _ ≤ c⁻¹ * ((‖X t u - X t v‖ + c) * |edgeElongation x₀ u v (X t)|) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
      _ = c⁻¹ * ‖edgeSqElongation x₀ u v (X t)‖ := by
          rw [edgeSqElongation_eq_mul_edgeElongation, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (hc.le.trans ht.1)]

end HierarchyAndElongation

section TaylorAndClassicComparison

variable {V : Type*} [Fintype V] {d : ℕ}

/-- General `k`-th derivative Leibniz rule for the real inner product `t ↦ ⟪f t, g t⟫_ℝ`. -/
theorem iteratedDeriv_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {f g : ℝ → E} (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) (x : ℝ) :
    iteratedDeriv k (fun t ↦ ⟪f t, g t⟫_ℝ) x =
      ∑ a ∈ Finset.range (k + 1),
        (k.choose a : ℝ) * ⟪iteratedDeriv a f x, iteratedDeriv (k - a) g x⟫_ℝ := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hfk : ContDiff ℝ k f := hf.of_le (by norm_cast; omega)
    have hgk : ContDiff ℝ k g := hg.of_le (by norm_cast; omega)
    have hfun : iteratedDeriv k (fun t ↦ ⟪f t, g t⟫_ℝ) = fun t ↦
        ∑ a ∈ Finset.range (k + 1),
          (k.choose a : ℝ) * ⟪iteratedDeriv a f t, iteratedDeriv (k - a) g t⟫_ℝ :=
      funext fun t ↦ ih hfk hgk t
    rw [iteratedDeriv_succ, hfun]
    have hterm : ∀ a ∈ Finset.range (k + 1), HasDerivAt
        (fun t ↦ (k.choose a : ℝ) * ⟪iteratedDeriv a f t, iteratedDeriv (k - a) g t⟫_ℝ)
        ((k.choose a : ℝ) *
          (⟪iteratedDeriv a f x, iteratedDeriv (k - a + 1) g x⟫_ℝ +
            ⟪iteratedDeriv (a + 1) f x, iteratedDeriv (k - a) g x⟫_ℝ)) x := by
      intro a ha
      have ha_le : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hda : DifferentiableAt ℝ (iteratedDeriv a f) x :=
        ((hf.differentiable_iteratedDeriv a (by norm_cast; omega)).differentiableAt)
      have hdk : DifferentiableAt ℝ (iteratedDeriv (k - a) g) x :=
        ((hg.differentiable_iteratedDeriv (k - a) (by norm_cast; omega)).differentiableAt)
      have hfa : HasDerivAt (iteratedDeriv a f) (iteratedDeriv (a + 1) f x) x := by
        rw [iteratedDeriv_succ]; exact hda.hasDerivAt
      have hga : HasDerivAt (iteratedDeriv (k - a) g) (iteratedDeriv (k - a + 1) g x) x := by
        rw [iteratedDeriv_succ]; exact hdk.hasDerivAt
      exact (HasDerivAt.inner ℝ hfa hga).const_mul (k.choose a : ℝ)
    have hsum : HasDerivAt (fun t ↦ ∑ a ∈ Finset.range (k + 1),
        (k.choose a : ℝ) * ⟪iteratedDeriv a f t, iteratedDeriv (k - a) g t⟫_ℝ)
        (∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) *
          (⟪iteratedDeriv a f x, iteratedDeriv (k - a + 1) g x⟫_ℝ +
            ⟪iteratedDeriv (a + 1) f x, iteratedDeriv (k - a) g x⟫_ℝ)) x := by
      convert HasDerivAt.sum hterm using 1
      ext t
      simp [Finset.sum_apply]
    rw [hsum.deriv]
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hshift :
        (∑ a ∈ Finset.range (k + 1),
          (k.choose a : ℝ) * ⟪iteratedDeriv (a + 1) f x, iteratedDeriv (k - a) g x⟫_ℝ) +
        (∑ a ∈ Finset.range (k + 1),
          (k.choose a : ℝ) * ⟪iteratedDeriv a f x, iteratedDeriv (k - a + 1) g x⟫_ℝ) =
        ∑ a ∈ Finset.range (k + 2),
          ((k + 1).choose a : ℝ) * ⟪iteratedDeriv a f x, iteratedDeriv (k + 1 - a) g x⟫_ℝ := by
      have hleft :
          ∑ a ∈ Finset.range (k + 1),
            (k.choose a : ℝ) * ⟪iteratedDeriv (a + 1) f x, iteratedDeriv (k - a) g x⟫_ℝ =
          ∑ a ∈ Finset.range (k + 1),
            (k.choose a : ℝ) *
              ⟪iteratedDeriv (a + 1) f x, iteratedDeriv (k + 1 - (a + 1)) g x⟫_ℝ :=
        Finset.sum_congr rfl fun a _ ↦ by rw [Nat.succ_sub_succ]
      have hright :
          ∑ a ∈ Finset.range (k + 1),
            (k.choose a : ℝ) * ⟪iteratedDeriv a f x, iteratedDeriv (k - a + 1) g x⟫_ℝ =
          ∑ a ∈ Finset.range (k + 1),
            (k.choose a : ℝ) * ⟪iteratedDeriv a f x, iteratedDeriv (k + 1 - a) g x⟫_ℝ :=
        Finset.sum_congr rfl fun a ha ↦ by
          have ha_le : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          rw [Nat.sub_add_comm ha_le]
      rw [hleft, hright]
      let F : ℕ → ℝ := fun a ↦
        (k.choose (a - 1) : ℝ) * ⟪iteratedDeriv a f x, iteratedDeriv (k + 1 - a) g x⟫_ℝ
      have h1 : ∑ a ∈ Finset.range (k + 1),
          (k.choose a : ℝ) *
            ⟪iteratedDeriv (a + 1) f x, iteratedDeriv (k + 1 - (a + 1)) g x⟫_ℝ =
          ∑ a ∈ Finset.range (k + 2), (if a = 0 then 0 else F a) := by
        symm
        rw [Finset.sum_range_succ']
        simp [F]
      have h2 : ∑ a ∈ Finset.range (k + 1),
          (k.choose a : ℝ) * ⟪iteratedDeriv a f x, iteratedDeriv (k + 1 - a) g x⟫_ℝ =
          ∑ a ∈ Finset.range (k + 2),
            (if a = k + 1 then 0 else
              (k.choose a : ℝ) * ⟪iteratedDeriv a f x, iteratedDeriv (k + 1 - a) g x⟫_ℝ) := by
        conv_rhs =>
          rw [Finset.sum_range_succ, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), add_zero]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have hne : a ≠ k + 1 := (Finset.mem_range.mp ha).ne
        simp [hne]
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rcases a with _ | a
      · simp
      · have ha_le : a ≤ k := Nat.lt_succ_iff.mp (Nat.succ_lt_succ_iff.mp (Finset.mem_range.mp ha))
        rcases eq_or_lt_of_le ha_le with rfl | hlt
        · simp [F]
        · have hne : a + 1 ≠ k + 1 := by omega
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hne, F,
            Nat.add_sub_cancel]
          rw [Nat.choose_succ_succ k a, Nat.cast_add, add_mul, add_comm]
    linarith

/-- Iterated derivatives of a continuous linear map composed with a smooth curve. -/
private lemma continuousLinearMap_iteratedDeriv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t ↦ L (f t)) x = L (iteratedDeriv k f x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hfun : iteratedDeriv k (fun t ↦ L (f t)) = fun t ↦ L (iteratedDeriv k f t) :=
      funext ih
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hfun]
    have hdiff : DifferentiableAt ℝ (iteratedDeriv k f) x :=
      (hf.differentiable_iteratedDeriv k
        (by exact_mod_cast ENat.natCast_lt_top k)).differentiableAt
    exact (L.hasFDerivAt.comp_hasDerivAt x hdiff.hasDerivAt).deriv

/-- `k`-th derivative at `0` of `t ↦ edgeSqElongation x₀ u v (X t)` for `k ≥ 1`. -/
theorem iteratedDeriv_edgeSqElongation_zero {x₀ : V → EuclideanSpace ℝ (Fin d)}
    {X : ℝ → V → EuclideanSpace ℝ (Fin d)} (hX : ContDiff ℝ ∞ X)
    (u v : V) {k : ℕ} (hk : 1 ≤ k) :
    iteratedDeriv k (fun t ↦ edgeSqElongation x₀ u v (X t)) 0 =
      ∑ a ∈ Finset.range (k + 1),
        (k.choose a : ℝ) *
          ⟪iteratedDeriv a X 0 u - iteratedDeriv a X 0 v,
            iteratedDeriv (k - a) X 0 u - iteratedDeriv (k - a) X 0 v⟫_ℝ := by
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ X t u - X t v
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_pi.mp hX u).sub (contDiff_pi.mp hX v)
  have hfun : (fun t ↦ edgeSqElongation x₀ u v (X t)) =
      fun t ↦ ⟪g t, g t⟫_ℝ - ‖x₀ u - x₀ v‖ ^ 2 := by
    ext t; simp [edgeSqElongation_def, g]
  have hgk_inf : ContDiff ℝ ∞ (fun t ↦ ⟪g t, g t⟫_ℝ) := ContDiff.inner ℝ hg hg
  have hconst_deriv : iteratedDeriv k (fun t ↦ ⟪g t, g t⟫_ℝ - ‖x₀ u - x₀ v‖ ^ 2) 0 =
      iteratedDeriv k (fun t ↦ ⟪g t, g t⟫_ℝ) 0 := by
    have hgk : ContDiff ℝ k (fun t ↦ ⟪g t, g t⟫_ℝ) := hgk_inf.of_le (by simp)
    change iteratedDeriv k ((fun t ↦ ⟪g t, g t⟫_ℝ) - fun _ ↦ ‖x₀ u - x₀ v‖ ^ 2) 0 = _
    rw [iteratedDeriv_sub hgk.contDiffAt contDiffAt_const, iteratedDeriv_const]
    simp [show k ≠ 0 by omega]
  rw [hfun, hconst_deriv, iteratedDeriv_inner (hg.of_le (by simp)) (hg.of_le (by simp)) 0]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have heval : ∀ m : ℕ, iteratedDeriv m g 0 = iteratedDeriv m X 0 u - iteratedDeriv m X 0 v := by
    intro m
    let evalU : (V → EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin d)) u
    let evalV : (V → EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin d)) v
    have hm1 : ContDiff ℝ m (fun t ↦ evalU (X t)) := (evalU.contDiff.comp hX).of_le (by simp)
    have hm2 : ContDiff ℝ m (fun t ↦ evalV (X t)) := (evalV.contDiff.comp hX).of_le (by simp)
    change iteratedDeriv m ((fun t ↦ evalU (X t)) - (fun t ↦ evalV (X t))) 0 = _
    rw [iteratedDeriv_sub hm1.contDiffAt hm2.contDiffAt,
      continuousLinearMap_iteratedDeriv evalU hX m 0,
      continuousLinearMap_iteratedDeriv evalV hX m 0]
    rfl
  rw [heval a, heval (k - a)]

/-- Equation (1): Taylor expansion of `edgeSqElongation x₀ u v (X t)` to
order `n` around `t = 0`. -/
theorem edgeSqElongation_taylor_isLittleO {x₀ : V → EuclideanSpace ℝ (Fin d)}
    {X : ℝ → V → EuclideanSpace ℝ (Fin d)} (hX : ContDiff ℝ ∞ X) (h0 : X 0 = x₀)
    (u v : V) (n : ℕ) :
    (fun t ↦ edgeSqElongation x₀ u v (X t) -
      ∑ k ∈ Finset.Icc 1 n,
        (((Nat.factorial k : ℝ)⁻¹ *
          ∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) *
            ⟪iteratedDeriv a X 0 u - iteratedDeriv a X 0 v,
              iteratedDeriv (k - a) X 0 u - iteratedDeriv (k - a) X 0 v⟫_ℝ)) * t ^ k)
      =o[𝓝 0] (fun t ↦ t ^ n) := by
  let f : ℝ → ℝ := fun t ↦ edgeSqElongation x₀ u v (X t)
  have hf : ContDiff ℝ n f := by
    have hgn : ContDiff ℝ ∞ (fun t ↦ ‖X t u - X t v‖ ^ 2 - ‖x₀ u - x₀ v‖ ^ 2) :=
      (((contDiff_pi.mp hX u).sub (contDiff_pi.mp hX v)).norm_sq ℝ).sub contDiff_const
    exact hgn.of_le (by simp)
  have hstay := taylor_isLittleO_univ (f := f) (x₀ := (0 : ℝ)) (n := n) hf
  have htay : ∀ t : ℝ, taylorWithinEval f n Set.univ 0 t =
      ∑ k ∈ Finset.Icc 1 n,
        (((Nat.factorial k : ℝ)⁻¹ *
          ∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) *
            ⟪iteratedDeriv a X 0 u - iteratedDeriv a X 0 v,
              iteratedDeriv (k - a) X 0 u - iteratedDeriv (k - a) X 0 v⟫_ℝ)) * t ^ k := by
    intro t
    rw [taylor_within_apply]
    simp_rw [sub_zero, iteratedDerivWithin_univ, smul_eq_mul]
    rw [Finset.range_eq_Ico]
    have h0' : f 0 = 0 := by simp [f, h0]
    rw [Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, iteratedDeriv_zero,
      h0', mul_zero, zero_add]
    have hIco : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by
      ext k
      simp
    rw [hIco]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [iteratedDeriv_edgeSqElongation_zero hX u v hk1]
    ring
  simpa [htay, f] using hstay

/-- A curve `X` has finite vanishing order `m ≥ 1` at `0` when `iteratedDeriv k X 0 = 0` for
`1 ≤ k < m` and `iteratedDeriv m X 0 ≠ 0`. -/
def HasFiniteOrderAt (X : ℝ → V → EuclideanSpace ℝ (Fin d)) (m : ℕ) : Prop :=
  1 ≤ m ∧ (∀ k ∈ Finset.Ico 1 m, iteratedDeriv k X 0 = 0) ∧ iteratedDeriv m X 0 ≠ 0

/-- Definitional unfolding of `HasFiniteOrderAt`. -/
theorem hasFiniteOrderAt_def (X : ℝ → V → EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    HasFiniteOrderAt X m =
      (1 ≤ m ∧ (∀ k ∈ Finset.Ico 1 m, iteratedDeriv k X 0 = 0) ∧
        iteratedDeriv m X 0 ≠ 0) := rfl

/-- Unfolding characterization of `HasFiniteOrderAt`. -/
@[simp, grind =]
theorem hasFiniteOrderAt_iff {X : ℝ → V → EuclideanSpace ℝ (Fin d)} {m : ℕ} :
    HasFiniteOrderAt X m ↔
      1 ≤ m ∧ (∀ k ∈ Finset.Ico 1 m, iteratedDeriv k X 0 = 0) ∧
        iteratedDeriv m X 0 ≠ 0 := Iff.rfl

private noncomputable def configToLp (V : Type*) (d : ℕ) :
    (V → EuclideanSpace ℝ (Fin d)) →L[ℝ] PiLp 2 (fun _ : V ↦ EuclideanSpace ℝ (Fin d)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : V ↦ EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap

private lemma norm_configToLp (x : V → EuclideanSpace ℝ (Fin d)) :
    ‖configToLp V d x‖ = configNorm x := rfl

/-- If `X` is smooth with first nonzero derivative at order `m ≥ 1`, then `arcLength X t = Θ(t^m)`
as `t → 0⁺`. -/
theorem HasFiniteOrderAt.arcLength_isTheta_pow {X : ℝ → V → EuclideanSpace ℝ (Fin d)}
    (hX : ContDiff ℝ ∞ X) {m : ℕ} (hm : HasFiniteOrderAt X m) :
    arcLength X =Θ[𝓝[>] 0] fun t ↦ t ^ m := by
  let L := configToLp V d
  let Y : ℝ → PiLp 2 (fun _ : V ↦ EuclideanSpace ℝ (Fin d)) := fun t ↦ L (X t)
  have hY : ContDiff ℝ ∞ Y := L.contDiff.comp hX
  have hdY : ContDiff ℝ ∞ (deriv Y) :=
    (hY.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hderiv_k : ∀ k < m - 1, iteratedDeriv k (deriv Y) 0 = 0 := fun k hk ↦ by
    rw [← iteratedDeriv_succ', continuousLinearMap_iteratedDeriv L hX (k + 1) 0,
      hm.2.1 (k + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), map_zero]
  have hderiv_top : iteratedDeriv (m - 1) (deriv Y) 0 = L (iteratedDeriv m X 0) := by
    rw [← iteratedDeriv_succ', Nat.sub_add_cancel hm.1,
      continuousLinearMap_iteratedDeriv L hX m 0]
  have htay := taylor_isLittleO_univ (f := deriv Y) (x₀ := 0) (n := m - 1) (hdY.of_le (by simp))
  have heval : ∀ τ : ℝ, taylorWithinEval (deriv Y) (m - 1) Set.univ 0 τ =
      ((Nat.factorial (m - 1) : ℝ)⁻¹ * τ ^ (m - 1)) • L (iteratedDeriv m X 0) := fun τ ↦ by
    rw [taylor_within_apply]
    simp_rw [sub_zero, iteratedDerivWithin_univ]
    rw [Finset.sum_eq_single (m - 1)]
    · rw [hderiv_top]
    · intro k hk hne
      have hk' : k < m - 1 := by
        have := Finset.mem_range.mp hk
        omega
      rw [hderiv_k k hk', smul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
  simp_rw [heval] at htay
  let c : ℝ := (Nat.factorial (m - 1) : ℝ)⁻¹ * configNorm (iteratedDeriv m X 0)
  have hc : 0 < c := mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _)))
    (lt_of_le_of_ne (configNorm_nonneg _)
      (Ne.symm (mt configNorm_eq_zero_iff.mp hm.2.2)))
  have hbound : ∀ᶠ τ in 𝓝[>] 0,
      (c / 2) * τ ^ (m - 1) ≤ configNorm (deriv X τ) ∧
        configNorm (deriv X τ) ≤ (3 * c / 2) * τ ^ (m - 1) := by
    have heps : ∀ᶠ τ in 𝓝[>] 0,
        ‖deriv Y τ - ((Nat.factorial (m - 1) : ℝ)⁻¹ * τ ^ (m - 1)) • L (iteratedDeriv m X 0)‖ ≤
          c / 2 * ‖(τ - 0) ^ (m - 1)‖ :=
      (htay.bound (half_pos hc)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
    filter_upwards [heps, self_mem_nhdsWithin] with τ hτ hτ_pos
    have hτn : 0 ≤ τ ^ (m - 1) := pow_nonneg hτ_pos.le _
    rw [sub_zero, Real.norm_of_nonneg hτn] at hτ
    have hnorm_lead : ‖((Nat.factorial (m - 1) : ℝ)⁻¹ * τ ^ (m - 1)) • L (iteratedDeriv m X 0)‖ =
        c * τ ^ (m - 1) := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hτn),
        norm_configToLp]
      simp [c, mul_assoc, mul_comm]
    have hderiv_eq : deriv Y τ = L (deriv X τ) := by
      have hdx : DifferentiableAt ℝ X τ := (hX.differentiable (by simp)).differentiableAt
      exact (L.hasFDerivAt.comp_hasDerivAt τ hdx.hasDerivAt).deriv
    have hnorm_dY : ‖deriv Y τ‖ = configNorm (deriv X τ) := by
      rw [hderiv_eq, norm_configToLp]
    have h1 : c * τ ^ (m - 1) - configNorm (deriv X τ) ≤ (c / 2) * τ ^ (m - 1) := by
      calc c * τ ^ (m - 1) - configNorm (deriv X τ)
          = ‖((Nat.factorial (m - 1) : ℝ)⁻¹ * τ ^ (m - 1)) • L (iteratedDeriv m X 0)‖ -
              ‖deriv Y τ‖ := by
              rw [hnorm_lead, hnorm_dY]
        _ ≤ ‖deriv Y τ - ((Nat.factorial (m - 1) : ℝ)⁻¹ * τ ^ (m - 1)) •
              L (iteratedDeriv m X 0)‖ := by
              simpa [norm_sub_rev] using
                norm_sub_norm_le
                  (((Nat.factorial (m - 1) : ℝ)⁻¹ * τ ^ (m - 1)) • L (iteratedDeriv m X 0))
                  (deriv Y τ)
        _ ≤ (c / 2) * τ ^ (m - 1) := hτ
    have h2 : configNorm (deriv X τ) - c * τ ^ (m - 1) ≤ (c / 2) * τ ^ (m - 1) := by
      calc configNorm (deriv X τ) - c * τ ^ (m - 1)
          = ‖deriv Y τ‖ -
              ‖((Nat.factorial (m - 1) : ℝ)⁻¹ * τ ^ (m - 1)) • L (iteratedDeriv m X 0)‖ := by
              rw [hnorm_lead, hnorm_dY]
        _ ≤ ‖deriv Y τ - ((Nat.factorial (m - 1) : ℝ)⁻¹ * τ ^ (m - 1)) •
              L (iteratedDeriv m X 0)‖ :=
              norm_sub_norm_le _ _
        _ ≤ (c / 2) * τ ^ (m - 1) := hτ
    exact ⟨by linarith, by linarith⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hbound
  have hm_ne : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm.1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm.1
  have hδ_int : ∀ t : ℝ, 0 < t → t < δ →
      (c / (2 * m)) * t ^ m ≤ arcLength X t ∧ arcLength X t ≤ (3 * c / (2 * m)) * t ^ m := by
    intro t ht_pos ht_lt
    have hcont_speed := continuous_configNorm_deriv hX
    have hint_speed : IntervalIntegrable (fun τ ↦ configNorm (deriv X τ)) volume 0 t :=
      hcont_speed.intervalIntegrable 0 t
    have hpow_int : ∀ α : ℝ, IntervalIntegrable (fun τ : ℝ ↦ α * τ ^ (m - 1)) volume 0 t :=
      fun α ↦ (continuous_const.mul (continuous_pow (m - 1))).intervalIntegrable 0 t
    have hpow_val : ∀ α : ℝ, ∫ τ in (0 : ℝ)..t, α * τ ^ (m - 1) = (α / m) * t ^ m := fun α ↦ by
      have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun s : ℝ ↦ (α / m) * s ^ m) (α * τ ^ (m - 1)) τ := fun τ _ ↦ by
        convert (hasDerivAt_pow m τ).const_mul (α / m) using 1
        field_simp [hm_pos.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hpow_int α),
        zero_pow hm_ne, mul_zero, sub_zero]
    have hle_low : ∀ τ ∈ Set.Icc (0 : ℝ) t,
        (c / 2) * τ ^ (m - 1) ≤ configNorm (deriv X τ) := by
      intro τ hτ
      rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
      · by_cases hm1 : m = 1
        · subst hm1
          have hlim_l : Tendsto (fun s : ℝ ↦ (c / 2) * s ^ (1 - 1)) (𝓝[>] 0) (𝓝 (c / 2)) := by
            simp
          have hlim_r : Tendsto (fun s ↦ configNorm (deriv X s)) (𝓝[>] 0)
              (𝓝 (configNorm (deriv X 0))) :=
            hcont_speed.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have hle_ev : ∀ᶠ s in 𝓝[>] 0, (c / 2) * s ^ (1 - 1) ≤ configNorm (deriv X s) := by
            filter_upwards [Ioo_mem_nhdsGT hδ_pos] with s hs
            exact (hδ hs).1
          have := tendsto_le_of_eventuallyLE hlim_l hlim_r hle_ev
          simpa using this
        · have hm_lt : 0 < m - 1 := Nat.sub_pos_of_lt (lt_of_le_of_ne hm.1 (Ne.symm hm1))
          simp [zero_pow hm_lt.ne', configNorm_nonneg]
      · exact (hδ ⟨hτ_pos, hτ.2.trans_lt ht_lt⟩).1
    have hle_hi : ∀ τ ∈ Set.Icc (0 : ℝ) t,
        configNorm (deriv X τ) ≤ (3 * c / 2) * τ ^ (m - 1) := by
      intro τ hτ
      rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
      · by_cases hm1 : m = 1
        · subst hm1
          have hlim_l : Tendsto (fun s ↦ configNorm (deriv X s)) (𝓝[>] 0)
              (𝓝 (configNorm (deriv X 0))) :=
            hcont_speed.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have hlim_r : Tendsto (fun s : ℝ ↦ (3 * c / 2) * s ^ (1 - 1)) (𝓝[>] 0)
              (𝓝 (3 * c / 2)) := by
            simp
          have hle_ev : ∀ᶠ s in 𝓝[>] 0, configNorm (deriv X s) ≤ (3 * c / 2) * s ^ (1 - 1) := by
            filter_upwards [Ioo_mem_nhdsGT hδ_pos] with s hs
            exact (hδ hs).2
          have := tendsto_le_of_eventuallyLE hlim_l hlim_r hle_ev
          simpa using this
        · have hm_lt : 0 < m - 1 := Nat.sub_pos_of_lt (lt_of_le_of_ne hm.1 (Ne.symm hm1))
          rw [zero_pow hm_lt.ne', mul_zero]
          have hlim_r : Tendsto (fun s : ℝ ↦ (3 * c / 2) * s ^ (m - 1)) (𝓝[>] 0) (𝓝 0) := by
            have h0 : Tendsto (fun s : ℝ ↦ (3 * c / 2) * s ^ (m - 1)) (𝓝[>] 0)
                (𝓝 ((3 * c / 2) * (0 : ℝ) ^ (m - 1))) :=
              (tendsto_const_nhds.mul (continuous_pow (m - 1)).continuousAt.tendsto).mono_left
                nhdsWithin_le_nhds
            simpa [hm_lt.ne'] using h0
          have hlim_l : Tendsto (fun s ↦ configNorm (deriv X s)) (𝓝[>] 0)
              (𝓝 (configNorm (deriv X 0))) :=
            hcont_speed.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have hle_ev : ∀ᶠ s in 𝓝[>] 0, configNorm (deriv X s) ≤ (3 * c / 2) * s ^ (m - 1) := by
            filter_upwards [Ioo_mem_nhdsGT hδ_pos] with s hs
            exact (hδ hs).2
          exact tendsto_le_of_eventuallyLE hlim_l hlim_r hle_ev
      · exact (hδ ⟨hτ_pos, hτ.2.trans_lt ht_lt⟩).2
    have hlow_int := intervalIntegral.integral_mono_on ht_pos.le (hpow_int (c / 2)) hint_speed
      hle_low
    have hhi_int := intervalIntegral.integral_mono_on ht_pos.le hint_speed (hpow_int (3 * c / 2))
      hle_hi
    rw [hpow_val] at hlow_int hhi_int
    rw [arcLength_def]
    have hdiv1 : (c / 2) / (m : ℝ) * t ^ m = c / (2 * (m : ℝ)) * t ^ m := by ring
    have hdiv2 : (3 * c / 2) / (m : ℝ) * t ^ m = 3 * c / (2 * (m : ℝ)) * t ^ m := by ring
    rw [hdiv1] at hlow_int
    rw [hdiv2] at hhi_int
    exact ⟨hlow_int, hhi_int⟩
  refine ⟨IsBigO.of_bound (3 * c / (2 * m)) ?_, IsBigO.of_bound (2 * m / c) ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ht
    have hb := (hδ_int t ht.1 ht.2).2
    rw [Real.norm_of_nonneg (arcLength_nonneg hX ht.1.le),
      Real.norm_of_nonneg (pow_nonneg ht.1.le m)]
    exact hb
  · filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ht
    have hb := (hδ_int t ht.1 ht.2).1
    rw [Real.norm_of_nonneg (pow_nonneg ht.1.le m),
      Real.norm_of_nonneg (arcLength_nonneg hX ht.1.le)]
    have hmul : (2 * m / c) * (c / (2 * m)) = 1 := by field_simp [hc.ne', hm_pos.ne']
    calc t ^ m = (2 * m / c) * ((c / (2 * m)) * t ^ m) := by rw [← mul_assoc, hmul, one_mul]
      _ ≤ (2 * m / c) * arcLength X t :=
          mul_le_mul_of_nonneg_left hb (by positivity)

/-- Theorem *Classic `n`-th Order Flexibility is Sufficient* (Section 3, lines 179--187): for
`1 ≤ n`, if there exists a classic `n`-th order flex `ξ` with nontrivial first-order flex
`ξ 1 ≠ 0` (correcting the source typo `\vec X^{(0)} \neq \vec 0`), then the framework is
`n`-th order infinitesimally flexible in the proposed definition. -/
theorem isPinnedOrderFlexible_of_isClassicOrderFlex {G : SimpleGraph V}
    {x₀ : V → EuclideanSpace ℝ (Fin d)} {P : Set V} {n : ℕ} (hn : 1 ≤ n)
    {ξ : ℕ → V → EuclideanSpace ℝ (Fin d)} (hflex : IsClassicOrderFlex G x₀ P n ξ)
    (h1 : ξ 1 ≠ 0) :
    IsPinnedOrderFlexible G x₀ P n := by
  let X : ℝ → V → EuclideanSpace ℝ (Fin d) := fun t u ↦
    x₀ u + ∑ k ∈ Finset.Icc 1 n, (t ^ k / (Nat.factorial k : ℝ)) • ξ k u
  have hX_smooth : ContDiff ℝ ∞ X := by
    rw [contDiff_pi]
    intro u
    refine contDiff_const.add (ContDiff.sum fun k _ ↦ ?_)
    exact (((contDiff_id.pow k).div_const (Nat.factorial k : ℝ)).smul contDiff_const)
  have hX_0 : X 0 = x₀ := by
    ext u
    simp only [X]
    rw [Finset.sum_eq_zero]
    · simp
    · intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      simp [zero_pow (by omega : k ≠ 0)]
  have hX_P : ∀ u ∈ P, ∀ t : ℝ, X t u = x₀ u := by
    intro u hu t
    simp only [X]
    rw [Finset.sum_eq_zero]
    · simp
    · intro k hk
      rw [hflex.2.1 k hk u hu, smul_zero]
  have hX_deriv : ∀ m : ℕ, m ≤ n → iteratedDeriv m X 0 = ξ m := by
    intro m hm
    funext u
    let evalU : (V → EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin d)) u
    change evalU (iteratedDeriv m X 0) = ξ m u
    rw [← continuousLinearMap_iteratedDeriv evalU hX_smooth m 0]
    let g : ℕ → ℝ → EuclideanSpace ℝ (Fin d) := fun k t ↦
      (t ^ k / (Nat.factorial k : ℝ)) • ξ k u
    have hg : ∀ k : ℕ, ContDiffAt ℝ m (g k) 0 := fun k ↦
      (((contDiffAt_id (𝕜 := ℝ)).pow k).div_const (Nat.factorial k : ℝ)).smul contDiffAt_const
    have hsum_cd : ContDiffAt ℝ m (∑ k ∈ Finset.Icc 1 n, g k) 0 := by
      have h1 := ContDiffAt.sum (s := Finset.Icc 1 n) (f := g) fun k _ ↦ hg k
      rwa [show (fun x ↦ ∑ k ∈ Finset.Icc 1 n, g k x) = ∑ k ∈ Finset.Icc 1 n, g k from by
        funext t; simp [Finset.sum_apply]] at h1
    have hfun_u : (fun t ↦ evalU (X t)) = (fun _ ↦ x₀ u) + ∑ k ∈ Finset.Icc 1 n, g k := by
      funext t; simp [X, evalU, g, Finset.sum_apply]
    rw [hfun_u, iteratedDeriv_add contDiffAt_const hsum_cd,
      iteratedDeriv_sum fun k _ ↦ hg k]
    have hterm : ∀ k : ℕ, iteratedDeriv m (g k) 0 = if m = k then ξ k u else 0 := fun k ↦ by
      have hsmul : g k = (Nat.factorial k : ℝ)⁻¹ • fun t : ℝ ↦ t ^ k • ξ k u := by
        funext t
        simp only [g, div_eq_mul_inv, mul_smul]
        rw [smul_comm]
        rfl
      rw [hsmul, iteratedDeriv_const_smul
        ((contDiffAt_id.pow k).smul contDiffAt_const) (Nat.factorial k : ℝ)⁻¹]
      have hpow : (fun t : ℝ ↦ t ^ k • ξ k u) = fun t : ℝ ↦ (fun s : ℝ ↦ s ^ k) t • ξ k u := rfl
      rw [hpow, iteratedDeriv_smul_const (contDiffAt_id.pow k) (ξ k u),
        iteratedDeriv_fun_pow_zero]
      split_ifs with hmk
      · subst hmk
        rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), one_smul]
      · simp
    simp_rw [hterm]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [iteratedDeriv_zero, hflex.1]
      rw [Finset.sum_eq_zero, add_zero]
      intro k hk
      have hk1 := (Finset.mem_Icc.mp hk).1
      simp [show 0 ≠ k by omega]
    · have h0m : iteratedDeriv m (fun _ : ℝ ↦ x₀ u) 0 = 0 := by
        simp [iteratedDeriv_const, hm_pos.ne']
      have hm1 : 1 ≤ m := hm_pos
      rw [h0m, zero_add, Finset.sum_ite_eq]
      simp [hm1, hm]
  have hfin : HasFiniteOrderAt X 1 :=
    ⟨le_rfl, fun k hk ↦ absurd (Finset.mem_Ico.mp hk) (by omega),
      by rw [hX_deriv 1 hn]; exact h1⟩
  have hne : ∀ᶠ t in 𝓝[>] 0, X t ≠ x₀ := by
    have hdx : deriv X 0 = ξ 1 := by rw [← iteratedDeriv_one, hX_deriv 1 hn]
    have htay := taylor_isLittleO_univ (f := X) (x₀ := 0) (n := 1) (hX_smooth.of_le (by simp))
    have htay1 : ∀ t : ℝ, taylorWithinEval X 1 Set.univ 0 t = x₀ + t • ξ 1 := fun t ↦ by
      rw [taylorWithinEval_succ, taylor_within_zero_eval, hX_0,
        iteratedDerivWithin_univ, iteratedDeriv_one, hdx]
      simp
    simp_rw [htay1] at htay
    have hpos_norm : 0 < ‖ξ 1‖ := norm_pos_iff.mpr h1
    have hev : ∀ᶠ t in 𝓝[>] 0, ‖X t - (x₀ + t • ξ 1)‖ ≤ ‖ξ 1‖ / 2 * ‖(t - 0) ^ 1‖ :=
      (htay.bound (half_pos hpos_norm)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
    filter_upwards [hev, self_mem_nhdsWithin] with t ht ht_pos
    intro heq
    rw [heq, sub_zero, pow_one, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg,
      Real.norm_of_nonneg ht_pos.le, norm_smul, Real.norm_of_nonneg ht_pos.le,
      mul_comm (‖ξ 1‖ / 2) t] at ht
    have hle_xi : ‖ξ 1‖ ≤ ‖ξ 1‖ / 2 := le_of_mul_le_mul_left ht ht_pos
    linarith
  refine ⟨X, ⟨hX_smooth, hX_0, hX_P, hne⟩, fun u v huv ↦ ?_⟩
  have he_t : (fun t ↦ edgeSqElongation x₀ u v (X t)) =o[𝓝[>] 0] fun t ↦ t ^ n := by
    have ht := (edgeSqElongation_taylor_isLittleO hX_smooth hX_0 u v n).mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hzero : ∀ k ∈ Finset.Icc 1 n,
        ∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) *
          ⟪iteratedDeriv a X 0 u - iteratedDeriv a X 0 v,
            iteratedDeriv (k - a) X 0 u - iteratedDeriv (k - a) X 0 v⟫_ℝ = 0 := by
      intro k hk
      have hk_le := (Finset.mem_Icc.mp hk).2
      have hterm : ∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) *
          ⟪iteratedDeriv a X 0 u - iteratedDeriv a X 0 v,
            iteratedDeriv (k - a) X 0 u - iteratedDeriv (k - a) X 0 v⟫_ℝ =
          ∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) *
            ⟪ξ a u - ξ a v, ξ (k - a) u - ξ (k - a) v⟫_ℝ := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ha_le : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        rw [hX_deriv a (ha_le.trans hk_le), hX_deriv (k - a) ((Nat.sub_le k a).trans hk_le)]
      rw [hterm]
      exact hflex.2.2 k hk huv
    have hsum_zero : ∀ t : ℝ, ∑ k ∈ Finset.Icc 1 n,
        (((Nat.factorial k : ℝ)⁻¹ *
          ∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) *
            ⟪iteratedDeriv a X 0 u - iteratedDeriv a X 0 v,
              iteratedDeriv (k - a) X 0 u - iteratedDeriv (k - a) X 0 v⟫_ℝ)) * t ^ k = 0 :=
      fun t ↦ Finset.sum_eq_zero fun k hk ↦ by rw [hzero k hk, mul_zero, zero_mul]
    simpa [hsum_zero] using ht
  have harc : (fun t ↦ t ^ n) =O[𝓝[>] 0] fun t ↦ (arcLength X t) ^ n := by
    have := hfin.arcLength_isTheta_pow hX_smooth
    simpa only [pow_one] using this.2.pow n
  exact he_t.trans_isBigO harc

end TaylorAndClassicComparison

end Papers.arxiv_2410_15541
