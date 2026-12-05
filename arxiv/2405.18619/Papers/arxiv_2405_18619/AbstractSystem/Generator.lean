module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Vilmos Komornik, Mauricio
   Sepúlveda, Octavio Vera, "Stability of the Rao-Nakra sandwich beam with a dissipation of
   fractional derivative type: theoretical and numerical study", arXiv:2405.18619v1,
   https://arxiv.org/abs/2405.18619, DOI: https://doi.org/10.1002/mma.10707. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18619.AbstractSystem.Space
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear

/-!
# Augmented Generator and Dissipativity for the Abstract Fractional System

Constructs the domain and infinitesimal generator `fractionalDampedGenerator` for the abstract
fractional damped system `\eqref{abstract}` in Section 3 of Ammari, Komornik, Sepúlveda, and Vera
(`arXiv:2405.18619v1`), together with the exact energy dissipation identity and dissipativity for
`η ≥ 0`.

## Main declarations

- `Papers.arxiv_2405_18619.integrable_mbodjeWeight_smul_of_memLp_mul`: automatic weighted
  frequency integrability.
- `Papers.arxiv_2405_18619.fractionalDampedDomain`,
  `Papers.arxiv_2405_18619.fractionalDampedGenerator`: domain and generator `𝒜`.
- `Papers.arxiv_2405_18619.re_inner_fractionalDampedGenerator_self`,
  `Papers.arxiv_2405_18619.isDissipative_fractionalDampedGenerator`: exact dissipation
  identity and dissipativity.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped NNReal Topology InnerProductSpace

namespace Papers.arxiv_2405_18619

open TauCeti.Semigroups

/-! ### Section 2: Diffusive $L^1$/$L^2$ lemmas and the augmented generator $\mathcal{A}$ -/

section DiffusiveIntegrability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Automatic weighted integrability**: if `Φ ∈ L²(ℝ; H)` and `ξ ↦ ξ • Φ ξ` lies in `L²(ℝ; H)`,
then `ξ ↦ mbodjeWeight α ξ • Φ ξ` is Bochner integrable on `ℝ` for every `0 < α < 1`. -/
theorem integrable_mbodjeWeight_smul_of_memLp_mul {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Φ : Lp H 2 (volume : Measure ℝ)} (hξΦ : MemLp (fun ξ : ℝ ↦ ξ • Φ ξ) 2 volume) :
    Integrable (fun ξ : ℝ ↦ mbodjeWeight α ξ • Φ ξ) volume := by
  have haes := (aestronglyMeasurable_mbodjeWeight α).smul (Lp.aestronglyMeasurable Φ)
  have h1 := integrable_mbodjeWeight_sq_div_sq_add hα0 hα1 zero_lt_one
  have h2 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable Φ)).mp (Lp.memLp Φ)
  have h3 := (memLp_two_iff_integrable_sq_norm hξΦ.aestronglyMeasurable).mp hξΦ
  refine ((h1.add (h2.add h3)).const_mul (1 / 2 : ℝ)).mono' haes (ae_of_all _ fun ξ ↦ ?_)
  have hpos : 0 < ξ ^ 2 + 1 := by positivity
  have hsq : ‖ξ • Φ ξ‖ ^ 2 = ξ ^ 2 * ‖Φ ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hprod : ‖mbodjeWeight α ξ • Φ ξ‖ =
      (mbodjeWeight α ξ / Real.sqrt (ξ ^ 2 + 1)) * (Real.sqrt (ξ ^ 2 + 1) * ‖Φ ξ‖) := by
    rw [norm_smul, Real.norm_of_nonneg (mbodjeWeight_nonneg _ _)]
    field_simp [(Real.sqrt_pos.mpr hpos).ne']
  rw [hprod]; refine (show ∀ a b : ℝ, a * b ≤ (1 / 2 : ℝ) * (a ^ 2 + b ^ 2) from
    fun a b ↦ by nlinarith [sq_nonneg (a - b)]) _ _ |>.trans_eq ?_
  change (1 / 2 : ℝ) * ((mbodjeWeight α ξ / Real.sqrt (ξ ^ 2 + 1)) ^ 2 +
      (Real.sqrt (ξ ^ 2 + 1) * ‖Φ ξ‖) ^ 2) =
    (1 / 2 : ℝ) * ((mbodjeWeight α ξ) ^ 2 / (ξ ^ 2 + 1) + (‖Φ ξ‖ ^ 2 + ‖ξ • Φ ξ‖ ^ 2))
  rw [div_pow, mul_pow, Real.sq_sqrt hpos.le, hsq]; ring

private lemma integrable_sq_add_eta_mul_norm_sq_of_memLp_mul (η : ℝ)
    {Φ : Lp H 2 (volume : Measure ℝ)} (hξΦ : MemLp (fun ξ : ℝ ↦ ξ • Φ ξ) 2 volume) :
    Integrable (fun ξ : ℝ ↦ (ξ ^ 2 + η) * ‖Φ ξ‖ ^ 2) volume := by
  have hΦ2 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable Φ)).mp (Lp.memLp Φ)
  have hξ2 := (memLp_two_iff_integrable_sq_norm hξΦ.aestronglyMeasurable).mp hξΦ
  refine (hξ2.add (hΦ2.const_mul η)).congr (ae_of_all _ fun ξ ↦ ?_)
  change ‖ξ • Φ ξ‖ ^ 2 + η * ‖Φ ξ‖ ^ 2 = (ξ ^ 2 + η) * ‖Φ ξ‖ ^ 2
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring

lemma memLp_div_one_add_sq_add_eta {η : ℝ} (hη : 0 ≤ η) (h : Lp H 2 (volume : Measure ℝ)) :
    MemLp (fun ξ : ℝ ↦ ((1 + ξ ^ 2 + η : ℝ) : ℂ)⁻¹ • h ξ) 2 volume ∧
      MemLp (fun ξ : ℝ ↦ ξ • (((1 + ξ ^ 2 + η : ℝ) : ℂ)⁻¹ • h ξ)) 2 volume := by
  have hm1 : AEStronglyMeasurable (fun ξ : ℝ ↦ ((1 + ξ ^ 2 + η : ℝ) : ℂ)⁻¹ • h ξ) volume :=
    ((Complex.continuous_ofReal.measurable.comp
      ((measurable_const.add (measurable_id.pow_const 2)).add_const η)).inv
      |>.aestronglyMeasurable).smul (Lp.aestronglyMeasurable h)
  refine ⟨(Lp.memLp h).mono hm1 (ae_of_all _ fun ξ ↦ ?_),
    (Lp.memLp h).mono (measurable_id.aestronglyMeasurable.smul hm1) (ae_of_all _ fun ξ ↦ ?_)⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ξ]))
  · rw [norm_smul, Real.norm_eq_abs, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ← mul_assoc]
    exact mul_le_of_le_one_left (norm_nonneg _) (by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]; nlinarith [sq_nonneg (|ξ| - 1), sq_abs ξ])

lemma memLp_mul_mbodjeResolvent_one {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 ≤ η)
    (u : H) :
    MemLp (fun ξ : ℝ ↦ ξ • ((((mbodjeWeight α ξ : ℝ) : ℂ) /
      ((1 : ℂ) + ((ξ ^ 2 + η : ℝ) : ℂ))) • u)) 2 volume := by
  have hbase := memLp_mbodjeResolvent_smul (η := η) (z := (1 : ℂ)) hα0 hα1
    (Or.inl (by simp; linarith)) u
  have hm : AEStronglyMeasurable (fun ξ : ℝ ↦ ξ • ((((mbodjeWeight α ξ : ℝ) : ℂ) /
      ((1 : ℂ) + ((ξ ^ 2 + η : ℝ) : ℂ))) • u)) volume :=
    measurable_id.aestronglyMeasurable.smul hbase.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine ((integrable_mbodjeWeight_sq_div_sq_add hα0 hα1 zero_lt_one).const_mul (‖u‖ ^ 2)).mono'
    (hm.norm.pow 2) (ae_of_all _ fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs, norm_smul, norm_div,
    Complex.norm_real, Real.norm_of_nonneg (mbodjeWeight_nonneg _ _),
    show ((1 : ℂ) + ((ξ ^ 2 + η : ℝ) : ℂ)) = ((1 + ξ ^ 2 + η : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, div_pow, sq_abs]
  have hfrac : ξ ^ 2 / (1 + ξ ^ 2 + η) ^ 2 ≤ 1 / (ξ ^ 2 + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg ξ]
  calc ξ ^ 2 * ((mbodjeWeight α ξ) ^ 2 / (1 + ξ ^ 2 + η) ^ 2 * ‖u‖ ^ 2)
      = ‖u‖ ^ 2 * ((mbodjeWeight α ξ) ^ 2 * (ξ ^ 2 / (1 + ξ ^ 2 + η) ^ 2)) := by ring
    _ ≤ ‖u‖ ^ 2 * ((mbodjeWeight α ξ) ^ 2 * (1 / (ξ ^ 2 + 1))) := by gcongr
    _ = ‖u‖ ^ 2 * ((mbodjeWeight α ξ) ^ 2 / (ξ ^ 2 + 1)) := by ring

end DiffusiveIntegrability

section GeneratorDefinition

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The domain `D(𝒜)` of the augmented fractional damped second-order generator on
`FractionalDampedSpace V H α hα0 hα1`. -/
@[expose]
def fractionalDampedDomain (j : V →L[ℂ] H) (L : V →ₗ.[ℂ] H)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (η : ℝ) :
    Submodule ℂ (FractionalDampedSpace V H α hα0 hα1) where
  carrier := {X | X.pos ∈ L.domain ∧ X.vel ∈ LinearMap.range j.toLinearMap ∧
    MemLp (fun ξ : ℝ ↦ ξ • X.diff ξ) 2 volume ∧
    MemLp (fun ξ : ℝ ↦
      -((ξ ^ 2 + η : ℝ) : ℂ) • X.diff ξ + (mbodjeWeight α ξ : ℝ) • X.vel) 2 volume}
  zero_mem' := ⟨L.domain.zero_mem, Submodule.zero_mem _,
    (MemLp.zero (p := 2) (μ := volume)).ae_eq ((Lp.coeFn_zero H 2 volume).mono fun _ hξ ↦ by
      change (0 : H) = _ • (0 : Lp H 2 volume) _; rw [hξ, Pi.zero_apply, smul_zero]),
    (MemLp.zero (p := 2) (μ := volume)).ae_eq ((Lp.coeFn_zero H 2 volume).mono fun ξ hξ ↦ by
      change (0 : H) = -((ξ ^ 2 + η : ℝ) : ℂ) • (0 : Lp H 2 volume) ξ +
        (mbodjeWeight α ξ : ℝ) • (0 : H)
      rw [hξ, Pi.zero_apply, smul_zero, smul_zero, add_zero])⟩
  add_mem' {X Y} hX hY := ⟨L.domain.add_mem hX.1 hY.1, Submodule.add_mem _ hX.2.1 hY.2.1,
    (hX.2.2.1.add hY.2.2.1).ae_eq ((Lp.coeFn_add X.diff Y.diff).mono fun ξ hξ ↦ by
      change ξ • X.diff ξ + ξ • Y.diff ξ = ξ • (X.diff + Y.diff) ξ
      rw [hξ, Pi.add_apply, smul_add]),
    (hX.2.2.2.add hY.2.2.2).ae_eq ((Lp.coeFn_add X.diff Y.diff).mono fun ξ hξ ↦ by
      change (-((ξ ^ 2 + η : ℝ) : ℂ) • X.diff ξ + (mbodjeWeight α ξ : ℝ) • X.vel) +
          (-((ξ ^ 2 + η : ℝ) : ℂ) • Y.diff ξ + (mbodjeWeight α ξ : ℝ) • Y.vel) =
        -((ξ ^ 2 + η : ℝ) : ℂ) • (X.diff + Y.diff) ξ +
          (mbodjeWeight α ξ : ℝ) • (X.vel + Y.vel)
      rw [hξ, Pi.add_apply, smul_add, smul_add]; abel)⟩
  smul_mem' c X hX := ⟨L.domain.smul_mem c hX.1, Submodule.smul_mem _ c hX.2.1,
    (hX.2.2.1.const_smul c).ae_eq ((Lp.coeFn_smul c X.diff).mono fun ξ hξ ↦ by
      change c • (ξ • X.diff ξ) = ξ • (c • X.diff) ξ; rw [hξ, Pi.smul_apply, smul_comm]),
    (hX.2.2.2.const_smul c).ae_eq ((Lp.coeFn_smul c X.diff).mono fun ξ hξ ↦ by
      change c • (-((ξ ^ 2 + η : ℝ) : ℂ) • X.diff ξ + (mbodjeWeight α ξ : ℝ) • X.vel) =
        -((ξ ^ 2 + η : ℝ) : ℂ) • (c • X.diff) ξ + (mbodjeWeight α ξ : ℝ) • (c • X.vel)
      rw [hξ, Pi.smul_apply, smul_add, smul_comm c (-((ξ ^ 2 + η : ℝ) : ℂ)),
        smul_comm c (mbodjeWeight α ξ)])⟩

/-- Membership characterization for `fractionalDampedDomain`. -/
@[simp, grind =]
theorem mem_fractionalDampedDomain_iff (j : V →L[ℂ] H) (L : V →ₗ.[ℂ] H)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (η : ℝ) (X : FractionalDampedSpace V H α hα0 hα1) :
    X ∈ fractionalDampedDomain j L hα0 hα1 η ↔
      X.pos ∈ L.domain ∧ X.vel ∈ LinearMap.range j.toLinearMap ∧
        MemLp (fun ξ : ℝ ↦ ξ • X.diff ξ) 2 volume ∧
        MemLp (fun ξ : ℝ ↦
          -((ξ ^ 2 + η : ℝ) : ℂ) • X.diff ξ + (mbodjeWeight α ξ : ℝ) • X.vel) 2 volume :=
  Iff.rfl

/-- The augmented fractional damped second-order generator
`𝒜 : FractionalDampedSpace V H α hα0 hα1 →ₗ.[ℂ] FractionalDampedSpace V H α hα0 hα1`,
mapping `(u, j v, Φ)` to `(v, -L u - μ(α) ∫ w_α Φ, -(ξ² + η) Φ + w_α j v)`. -/
def fractionalDampedGenerator {j : V →L[ℂ] H} (hj : Function.Injective j)
    (L : V →ₗ.[ℂ] H) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (η : ℝ) :
    FractionalDampedSpace V H α hα0 hα1 →ₗ.[ℂ] FractionalDampedSpace V H α hα0 hα1 where
  domain := fractionalDampedDomain j L hα0 hα1 η
  toFun :=
    { toFun := fun X ↦
        ⟨(LinearEquiv.ofInjective j.toLinearMap hj).symm ⟨X.1.vel, X.2.2.1⟩,
          -L ⟨X.1.pos, X.2.1⟩ -
            (mbodjeConstant α : ℝ) • ∫ ξ : ℝ, mbodjeWeight α ξ • X.1.diff ξ,
          X.2.2.2.2.toLp _⟩
      map_add' := fun X Y ↦ FractionalDampedSpace.ext
        (by
          change ((LinearEquiv.ofInjective j.toLinearMap hj).symm
            (⟨X.1.vel, X.2.2.1⟩ + ⟨Y.1.vel, Y.2.2.1⟩) : V) = _; rw [map_add]; rfl)
        (by
          have hint_eq : (∫ ξ : ℝ, mbodjeWeight α ξ • (X.1.diff + Y.1.diff) ξ) =
              (∫ ξ : ℝ, mbodjeWeight α ξ • X.1.diff ξ) +
                ∫ ξ : ℝ, mbodjeWeight α ξ • Y.1.diff ξ := by
            rw [← integral_add (integrable_mbodjeWeight_smul_of_memLp_mul hα0 hα1 X.2.2.2.1)
              (integrable_mbodjeWeight_smul_of_memLp_mul hα0 hα1 Y.2.2.2.1)]
            exact integral_congr_ae ((Lp.coeFn_add X.1.diff Y.1.diff).mono fun ξ hξ ↦ by
              change mbodjeWeight α ξ • (X.1.diff + Y.1.diff) ξ = _
              rw [hξ, Pi.add_apply, smul_add])
          change -L.toFun (⟨X.1.pos, X.2.1⟩ + ⟨Y.1.pos, Y.2.1⟩) -
              (mbodjeConstant α : ℝ) • ∫ ξ : ℝ, mbodjeWeight α ξ • (X.1.diff + Y.1.diff) ξ =
            (-L.toFun ⟨X.1.pos, X.2.1⟩ -
              (mbodjeConstant α : ℝ) • ∫ ξ : ℝ, mbodjeWeight α ξ • X.1.diff ξ) +
            (-L.toFun ⟨Y.1.pos, Y.2.1⟩ -
              (mbodjeConstant α : ℝ) • ∫ ξ : ℝ, mbodjeWeight α ξ • Y.1.diff ξ)
          rw [map_add, hint_eq, smul_add]; abel)
        (by
          apply Lp.ext
          filter_upwards [(X + Y).2.2.2.2.coeFn_toLp, X.2.2.2.2.coeFn_toLp, Y.2.2.2.2.coeFn_toLp,
            Lp.coeFn_add (X.2.2.2.2.toLp _) (Y.2.2.2.2.toLp _),
            Lp.coeFn_add X.1.diff Y.1.diff] with ξ hXY hX hY hadd hdiff
          change (((X + Y).2.2.2.2.toLp _) ξ) = ((X.2.2.2.2.toLp _ + Y.2.2.2.2.toLp _) ξ)
          rw [hXY, hadd, Pi.add_apply, hX, hY]
          change -((ξ ^ 2 + η : ℝ) : ℂ) • (X.1.diff + Y.1.diff) ξ +
              (mbodjeWeight α ξ : ℝ) • (X.1.vel + Y.1.vel) = _
          rw [hdiff, Pi.add_apply, smul_add, smul_add]; abel)
      map_smul' := fun c X ↦ FractionalDampedSpace.ext
        (by
          change ((LinearEquiv.ofInjective j.toLinearMap hj).symm
            (c • ⟨X.1.vel, X.2.2.1⟩) : V) = _; rw [map_smul]; rfl)
        (by
          have hint_eq : (∫ ξ : ℝ, mbodjeWeight α ξ • (c • X.1.diff) ξ) =
              c • ∫ ξ : ℝ, mbodjeWeight α ξ • X.1.diff ξ := by
            rw [← integral_smul]
            exact integral_congr_ae ((Lp.coeFn_smul c X.1.diff).mono fun ξ hξ ↦ by
              change mbodjeWeight α ξ • (c • X.1.diff) ξ = _; rw [hξ, Pi.smul_apply, smul_comm])
          change -L.toFun (c • ⟨X.1.pos, X.2.1⟩) -
              (mbodjeConstant α : ℝ) • ∫ ξ : ℝ, mbodjeWeight α ξ • (c • X.1.diff) ξ =
            c • (-L.toFun ⟨X.1.pos, X.2.1⟩ -
              (mbodjeConstant α : ℝ) • ∫ ξ : ℝ, mbodjeWeight α ξ • X.1.diff ξ)
          rw [map_smul, hint_eq, smul_comm (mbodjeConstant α : ℝ) c, smul_sub, smul_neg])
        (by
          apply Lp.ext
          filter_upwards [(c • X).2.2.2.2.coeFn_toLp, X.2.2.2.2.coeFn_toLp,
            Lp.coeFn_smul c (X.2.2.2.2.toLp _), Lp.coeFn_smul c X.1.diff] with ξ hcX hX hsm hdiff
          change (((c • X).2.2.2.2.toLp _) ξ) = (c • (X.2.2.2.2.toLp _)) ξ
          rw [hcX, hsm, Pi.smul_apply, hX]
          change -((ξ ^ 2 + η : ℝ) : ℂ) • (c • X.1.diff) ξ +
              (mbodjeWeight α ξ : ℝ) • (c • X.1.vel) = _
          rw [hdiff, Pi.smul_apply, smul_add, smul_comm c (-((ξ ^ 2 + η : ℝ) : ℂ)),
            smul_comm c (mbodjeWeight α ξ)]) }

/-- Domain of `fractionalDampedGenerator`. -/
@[simp, grind =]
theorem fractionalDampedGenerator_domain {j : V →L[ℂ] H} (hj : Function.Injective j)
    (L : V →ₗ.[ℂ] H) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (η : ℝ) :
    (fractionalDampedGenerator hj L hα0 hα1 η).domain = fractionalDampedDomain j L hα0 hα1 η :=
  (rfl)

/-- Membership in the domain of `fractionalDampedGenerator`. -/
@[grind =]
theorem mem_fractionalDampedGenerator_domain_iff {j : V →L[ℂ] H} (hj : Function.Injective j)
    (L : V →ₗ.[ℂ] H) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (η : ℝ)
    (X : FractionalDampedSpace V H α hα0 hα1) :
    X ∈ (fractionalDampedGenerator hj L hα0 hα1 η).domain ↔
      X.pos ∈ L.domain ∧ X.vel ∈ LinearMap.range j.toLinearMap ∧
        MemLp (fun ξ : ℝ ↦ ξ • X.diff ξ) 2 volume ∧
        MemLp (fun ξ : ℝ ↦
          -((ξ ^ 2 + η : ℝ) : ℂ) • X.diff ξ + (mbodjeWeight α ξ : ℝ) • X.vel) 2 volume :=
  (Iff.rfl)

/-- Definitional evaluation formula for `fractionalDampedGenerator`. -/
theorem fractionalDampedGenerator_def {j : V →L[ℂ] H} (hj : Function.Injective j)
    (L : V →ₗ.[ℂ] H) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (η : ℝ)
    (X : (fractionalDampedGenerator hj L hα0 hα1 η).domain) :
    fractionalDampedGenerator hj L hα0 hα1 η X =
      ⟨(LinearEquiv.ofInjective j.toLinearMap hj).symm
          ⟨X.1.vel, ((mem_fractionalDampedGenerator_domain_iff hj L hα0 hα1 η X.1).mp X.2).2.1⟩,
        -L ⟨X.1.pos, ((mem_fractionalDampedGenerator_domain_iff hj L hα0 hα1 η X.1).mp X.2).1⟩ -
          (mbodjeConstant α : ℝ) • ∫ ξ : ℝ, mbodjeWeight α ξ • X.1.diff ξ,
        ((mem_fractionalDampedGenerator_domain_iff hj L hα0 hα1 η X.1).mp X.2).2.2.2.toLp _⟩ :=
  (rfl)

/-- A triple `(u, j v, Φ)` satisfying the diffusive `L²` conditions lies in the domain of
`fractionalDampedGenerator`. -/
theorem mk_mem_fractionalDampedGenerator_domain {j : V →L[ℂ] H} (hj : Function.Injective j)
    (L : V →ₗ.[ℂ] H) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (η : ℝ)
    (u : L.domain) (v : V) (Φ : Lp H 2 (volume : Measure ℝ))
    (hξΦ : MemLp (fun ξ : ℝ ↦ ξ • Φ ξ) 2 volume)
    (hdiff : MemLp (fun ξ : ℝ ↦
      -((ξ ^ 2 + η : ℝ) : ℂ) • Φ ξ + (mbodjeWeight α ξ : ℝ) • j v) 2 volume) :
    (⟨(u : V), j v, Φ⟩ : FractionalDampedSpace V H α hα0 hα1) ∈
      (fractionalDampedGenerator hj L hα0 hα1 η).domain :=
  (mem_fractionalDampedGenerator_domain_iff hj L hα0 hα1 η _).mpr ⟨u.2, ⟨v, rfl⟩, hξΦ, hdiff⟩

/-- Explicit component characterization of `fractionalDampedGenerator` on `(u, j v, Φ)`. -/
theorem fractionalDampedGenerator_apply_mk {j : V →L[ℂ] H} (hj : Function.Injective j)
    (L : V →ₗ.[ℂ] H) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (η : ℝ)
    (u : L.domain) (v : V) (Φ : Lp H 2 (volume : Measure ℝ))
    (hξΦ : MemLp (fun ξ : ℝ ↦ ξ • Φ ξ) 2 volume)
    (hdiff : MemLp (fun ξ : ℝ ↦
      -((ξ ^ 2 + η : ℝ) : ℂ) • Φ ξ + (mbodjeWeight α ξ : ℝ) • j v) 2 volume) :
    fractionalDampedGenerator hj L hα0 hα1 η
        ⟨⟨(u : V), j v, Φ⟩,
          mk_mem_fractionalDampedGenerator_domain hj L hα0 hα1 η u v Φ hξΦ hdiff⟩ =
      ⟨v, -L u - (mbodjeConstant α : ℝ) • ∫ ξ : ℝ, mbodjeWeight α ξ • Φ ξ, hdiff.toLp _⟩ := by
  rw [fractionalDampedGenerator_def]
  exact FractionalDampedSpace.ext
    ((LinearEquiv.ofInjective j.toLinearMap hj).symm_apply_apply v) rfl rfl

/-- Decomposition of any domain element `X ∈ D(𝒜)` into a triple `(u, j v, Φ)` together with
componentwise evaluation of `𝒜 X`. -/
theorem exists_triple_of_mem_fractionalDampedGenerator_domain
    {j : V →L[ℂ] H} (hj : Function.Injective j) (L : V →ₗ.[ℂ] H)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (η : ℝ)
    (X : (fractionalDampedGenerator hj L hα0 hα1 η).domain) :
    ∃ (u : L.domain) (v : V) (Φ : Lp H 2 (volume : Measure ℝ)),
      (X : FractionalDampedSpace V H α hα0 hα1) = ⟨(u : V), j v, Φ⟩ ∧
        MemLp (fun ξ : ℝ ↦ ξ • Φ ξ) 2 volume ∧
        (fractionalDampedGenerator hj L hα0 hα1 η X).pos = v ∧
        (fractionalDampedGenerator hj L hα0 hα1 η X).vel =
          -L u - (mbodjeConstant α : ℝ) • ∫ ξ : ℝ, mbodjeWeight α ξ • Φ ξ ∧
        ∀ᵐ ξ ∂volume, (fractionalDampedGenerator hj L hα0 hα1 η X).diff ξ =
          -((ξ ^ 2 + η : ℝ) : ℂ) • Φ ξ + (mbodjeWeight α ξ : ℝ) • j v := by
  have hmem := (mem_fractionalDampedGenerator_domain_iff hj L hα0 hα1 η X.1).mp X.2
  let u : L.domain := ⟨X.1.pos, hmem.1⟩; obtain ⟨v, hv⟩ := hmem.2.1
  refine ⟨u, v, X.1.diff, FractionalDampedSpace.ext rfl hv.symm rfl, hmem.2.2.1, ?_, ?_, ?_⟩
  · rw [fractionalDampedGenerator_def]
    have hsub : (⟨X.1.vel, hmem.2.1⟩ : LinearMap.range j.toLinearMap) = ⟨j v, ⟨v, rfl⟩⟩ :=
      Subtype.ext hv.symm
    change ((LinearEquiv.ofInjective j.toLinearMap hj).symm ⟨X.1.vel, hmem.2.1⟩ : V) = v
    rw [hsub]; exact (LinearEquiv.ofInjective j.toLinearMap hj).symm_apply_apply v
  · rw [fractionalDampedGenerator_def]
  · rw [fractionalDampedGenerator_def]
    exact hmem.2.2.2.coeFn_toLp.mono fun ξ hξ ↦ by
      have hvel : j v = X.1.vel := hv; simpa only [hvel] using hξ

/-- **Exact dissipation identity**: for every `X ∈ D(𝒜)`,
`Re ⟪𝒜 X, X⟫_ℂ = -μ(α) ∫ (ξ² + η) ‖X.diff ξ‖² dξ`. -/
theorem re_inner_fractionalDampedGenerator_self [CompleteSpace H]
    {j : V →L[ℂ] H} (hj : Function.Injective j)
    {L : V →ₗ.[ℂ] H} (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (η : ℝ)
    (X : (fractionalDampedGenerator hj L hα0 hα1 η).domain) :
    (⟪fractionalDampedGenerator hj L hα0 hα1 η X,
        (X : FractionalDampedSpace V H α hα0 hα1)⟫_ℂ).re =
      -mbodjeConstant α *
        ∫ ξ : ℝ, (ξ ^ 2 + η) * ‖(X : FractionalDampedSpace V H α hα0 hα1).diff ξ‖ ^ 2 := by
  obtain ⟨u, v, Φ, hX_eq, hξΦ, hpos, hvel, hdiff_ae⟩ :=
    exists_triple_of_mem_fractionalDampedGenerator_domain hj L hα0 hα1 η X
  rw [FractionalDampedSpace.inner_apply, hpos, hvel, hX_eq]
  simp only [inner_sub_left, inner_neg_left, Complex.add_re, Complex.sub_re, Complex.neg_re,
    Complex.re_ofReal_mul]
  have hLre : (⟪v, (u : V)⟫_ℂ).re - (⟪L u, j v⟫_ℂ).re = 0 := by
    rw [show ⟪L u, j v⟫_ℂ = ⟪(u : V), v⟫_ℂ by rw [← inner_conj_symm, hL_symm u v, inner_conj_symm],
      ← inner_conj_symm v (u : V), Complex.conj_re, sub_self]
  have hint_wΦ := integrable_mbodjeWeight_smul_of_memLp_mul hα0 hα1 hξΦ
  have hsmul_int : (⟪(mbodjeConstant α : ℝ) • ∫ ξ : ℝ, mbodjeWeight α ξ • Φ ξ, j v⟫_ℂ).re =
      mbodjeConstant α * (∫ ξ : ℝ, ⟪mbodjeWeight α ξ • Φ ξ, j v⟫_ℂ).re := by
    have hcomm : ⟪∫ ξ : ℝ, mbodjeWeight α ξ • Φ ξ, j v⟫_ℂ =
        ∫ ξ : ℝ, ⟪mbodjeWeight α ξ • Φ ξ, j v⟫_ℂ := by
      rw [← inner_conj_symm (∫ ξ : ℝ, mbodjeWeight α ξ • Φ ξ) (j v),
        ← integral_inner hint_wΦ (j v), ← integral_conj]
      exact integral_congr_ae (ae_of_all _ fun ξ ↦ inner_conj_symm _ _)
    rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, hcomm]
  have hint_inner_w : Integrable (fun ξ : ℝ ↦ ⟪mbodjeWeight α ξ • j v, Φ ξ⟫_ℂ) volume :=
    ((innerSL ℂ (j v)).integrable_comp hint_wΦ).congr (ae_of_all _ fun ξ ↦ by
      change ⟪j v, mbodjeWeight α ξ • Φ ξ⟫_ℂ = ⟪mbodjeWeight α ξ • j v, Φ ξ⟫_ℂ
      rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal])
  have hint_sq : Integrable (fun ξ : ℝ ↦ (-(((ξ ^ 2 + η) * ‖Φ ξ‖ ^ 2 : ℝ) : ℂ))) volume :=
    (Complex.ofRealCLM.integrable_comp (integrable_sq_add_eta_mul_norm_sq_of_memLp_mul η hξΦ)).neg
  have hdiff_inner : ⟪(fractionalDampedGenerator hj L hα0 hα1 η X).diff, Φ⟫_ℂ =
      (∫ ξ : ℝ, (-(((ξ ^ 2 + η) * ‖Φ ξ‖ ^ 2 : ℝ) : ℂ))) +
        ∫ ξ : ℝ, ⟪mbodjeWeight α ξ • j v, Φ ξ⟫_ℂ := by
    rw [L2.inner_def, ← integral_add hint_sq hint_inner_w]
    exact integral_congr_ae (hdiff_ae.mono fun ξ hξ ↦ by
      dsimp only
      rw [hξ, inner_add_left, inner_smul_left, map_neg, Complex.conj_ofReal,
        inner_self_eq_norm_sq_to_K, Complex.ofReal_mul, Complex.ofReal_pow, neg_mul]; rfl)
  have hdiff_re : (⟪(fractionalDampedGenerator hj L hα0 hα1 η X).diff, Φ⟫_ℂ).re =
      -(∫ ξ : ℝ, (ξ ^ 2 + η) * ‖Φ ξ‖ ^ 2) + (∫ ξ : ℝ, ⟪mbodjeWeight α ξ • Φ ξ, j v⟫_ℂ).re := by
    rw [hdiff_inner, Complex.add_re, integral_neg, integral_complex_ofReal, Complex.neg_re,
      Complex.ofReal_re, show (∫ ξ : ℝ, ⟪mbodjeWeight α ξ • j v, Φ ξ⟫_ℂ) =
        starRingEnd ℂ (∫ ξ : ℝ, ⟪mbodjeWeight α ξ • Φ ξ, j v⟫_ℂ) by
          rw [← integral_conj]
          exact integral_congr_ae (ae_of_all _ fun ξ ↦ by
            dsimp only; rw [inner_conj_symm, ← Complex.coe_smul, ← Complex.coe_smul,
              inner_smul_left, inner_smul_right, Complex.conj_ofReal]), Complex.conj_re]
  rw [hsmul_int, hdiff_re]; linarith

/-- The real restriction of `fractionalDampedGenerator` is dissipative for all `η ≥ 0`. -/
theorem isDissipative_fractionalDampedGenerator [CompleteSpace H]
    {j : V →L[ℂ] H} (hj : Function.Injective j)
    {L : V →ₗ.[ℂ] H} (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 ≤ η) :
    IsDissipative ((fractionalDampedGenerator hj L hα0 hα1 η).restrictScalars ℝ) := by
  intro t ht X
  have hX_mem := (LinearPMap.mem_restrictScalars_domain ℝ _).mp X.2
  set x := (X : FractionalDampedSpace V H α hα0 hα1)
  set y := fractionalDampedGenerator hj L hα0 hα1 η ⟨x, hX_mem⟩
  rw [(fractionalDampedGenerator hj L hα0 hα1 η).restrictScalars_apply ℝ X]
  have hyx_nonpos : (⟪y, x⟫_ℂ).re ≤ 0 := by
    rw [re_inner_fractionalDampedGenerator_self hj hL_symm hα0 hα1 η ⟨x, hX_mem⟩]
    have hμ := (mbodjeConstant_pos hα0 hα1).le
    have hint_nn : 0 ≤ ∫ ξ : ℝ, (ξ ^ 2 + η) * ‖x.diff ξ‖ ^ 2 :=
      integral_nonneg fun ξ ↦ mul_nonneg (by positivity) (sq_nonneg _)
    nlinarith
  have hsq : (t * ‖x‖) ^ 2 ≤ ‖t • x - y‖ ^ 2 := by
    have h1 : ‖t • x - y‖ ^ 2 = (⟪t • x - y, t • x - y⟫_ℂ).re := by
      simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) (t • x - y)).symm
    have hx : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) x
    have hy : (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) y
    have htsmul : t • x = (t : ℂ) • x := FractionalDampedSpace.ext
      (Complex.coe_smul t x.pos).symm (Complex.coe_smul t x.vel).symm
      (Complex.coe_smul t x.diff).symm
    rw [h1, htsmul, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
      inner_smul_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.sub_re,
      Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, hx, hy, ← inner_conj_symm x y, Complex.conj_re]
    nlinarith [sq_nonneg ‖y‖]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

end GeneratorDefinition

end Papers.arxiv_2405_18619

end
