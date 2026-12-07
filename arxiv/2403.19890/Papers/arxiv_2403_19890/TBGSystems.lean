module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin D. Stubbs, Simon Becker, Lin Lin, "On
   the Hartree-Fock Ground State Manifold in Magic Angle Twisted Graphene Systems",
   arXiv:2403.19890 (v1), https://arxiv.org/abs/2403.19890. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19890.JacobiTheta
public import Papers.arxiv_2403_19890.TorusFourier

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chiral TBG-2 Bloch Wavefunctions, Multi-Component Models, and Grid Connectivity

Constructs continuous periodic Bloch wavefunctions of magic-angle chiral twisted bilayer graphene
(TBG-2) on `Torus2` from `TBG2ZeroMode` and `tbgFactor`, constructs `exampleTBG2ZeroMode`, builds
the spinless (`M = 1`), valleyful (`M = 2`), and valley+spin (`M = 4`) `ContinuousBlochSystem`s
with their pair products, diagonal form factors, and sum rule (`eq:sum-rule`), proves
`GridAssumption` for fine grids, and defines `exampleCoulombPotential` (`arXiv:2403.19890v1`).
-/

public section

open MeasureTheory AddCircle
open scoped ComplexOrder InnerProductSpace Matrix BigOperators

namespace Papers.arxiv_2403_19890

local notation "AC1" => AddCircle (1 : ℝ)
local notation "toLp2" => ContinuousMap.toLp 2 torus2Measure ℂ
local notation "τ₂(" a ", " b ")" => (((a : ℝ) : AC1), ((b : ℝ) : AC1))
local notation "ζω(" a ", " b ")" => ((a : ℂ) + (b : ℂ) * omega)
local notation "twoPiI" => (2 * Real.pi * Complex.I : ℂ)
local notation "Eucl(" d ")" => EuclideanSpace ℂ (Fin d)
local notation "CSpinor" => C(Torus2, Eucl(2))
local notation "sqNormC(" v ")" => ((‖v‖ ^ 2 : ℝ) : ℂ)

/-- Chiral TBG-2 zero-mode spinor `u_0 ∈ C(Torus2, ℂ²)` at `k = 0` with unique simple zero at
`r = 0` (residue `res0 ≠ 0`) and `ℒ`-symmetry norm invariance `‖u_0(-r)‖ = ‖u_0(r)‖`. -/
structure TBG2ZeroMode where
  /-- Continuous Γ-periodic zero mode `u_0(r)` at `k = 0`. -/ u0 : CSpinor
  /-- Unique zero at `r = 0` per unit cell. -/ u0_zero_iff : ∀ r : Torus2, u0 r = 0 ↔ r = 0
  /-- Reflection-norm symmetry. -/ u0_norm_neg : ∀ r : Torus2, ‖u0 (-r)‖ = ‖u0 r‖
  /-- Nonzero limit `lim_{(t₁, t₂) → 0} u_0(t₁, t₂) / θ₁(t₁ + t₂ ω)`. -/ res0 : Eucl(2)
  /-- Nonvanishing of `res0`. -/ res0_ne_zero : res0 ≠ 0
  /-- Punctured limit of `θ₁(t₁ + t₂ ω)⁻¹ • u_0(t₁, t₂)` at `0`. -/
  tendsto_div_theta1 : Filter.Tendsto (fun p : ℝ × ℝ ↦ (theta1 ζω(p.1, p.2))⁻¹ • u0 τ₂(p.1, p.2))
    (nhdsWithin 0 {0}ᶜ) (nhds res0)

private lemma two_pi_I_ne_zero : twoPiI ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero
private noncomputable def exampleF1 : C(Torus2, ℂ) where
  toFun r := ((fourier 1 r.1 - 1) + omega * (fourier 1 r.2 - 1)) / twoPiI
  continuous_toFun := Continuous.div_const
    ((((fourier 1).continuous.comp continuous_fst).sub continuous_const).add
      (continuous_const.mul (((fourier 1).continuous.comp continuous_snd).sub continuous_const))) _
private lemma fourier_one_eq_one_iff (x : AC1) : fourier 1 x = 1 ↔ x = 0 := by
  induction x using QuotientAddGroup.induction_on with | H t =>
  rw [fourier_coe_apply]; push_cast; rw [div_one, show twoPiI * 1 * (t : ℂ) = (t : ℂ) * twoPiI by
    ring, Complex.exp_eq_one_iff, AddCircle.coe_eq_zero_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩, fun ⟨n, hn⟩ ↦ ⟨n, by simp [show t = n by simpa using hn.symm]⟩⟩
  simp [show t = n from
    Complex.ofReal_injective (by simpa using mul_right_cancel₀ two_pi_I_ne_zero hn)]
private lemma exampleF1_both_zero_iff (r : Torus2) :
    exampleF1 r = 0 ∧ exampleF1 (-r) = 0 ↔ r = 0 := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, by rintro rfl; simp [exampleF1]⟩
  simp only [exampleF1, ContinuousMap.coe_mk, div_eq_zero_iff, two_pi_I_ne_zero, or_false] at h1 h2
  have hneg (x : AC1) : fourier 1 (-x) = star (fourier 1 x) := by
    rw [fourier_apply, smul_neg, fourier_neg', RCLike.star_def]
  rw [Prod.fst_neg, Prod.snd_neg, hneg, hneg] at h2
  have h2c : (fourier 1 r.1 - 1) + star omega * (fourier 1 r.2 - 1) = 0 := by
    simpa using congrArg star h2
  have hsub : (omega - star omega) * (fourier 1 r.2 - 1) = 0 := by linear_combination h1 - h2c
  have hω : omega - star omega ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im, omega_im] at him
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have hz2 : fourier 1 r.2 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hω)
  exact Prod.ext ((fourier_one_eq_one_iff r.1).mp (sub_eq_zero.mp (by simpa [hz2] using h1)))
    ((fourier_one_eq_one_iff r.2).mp hz2)
private lemma tendsto_exampleF1_div_zeta (s : ℝ) (hs : |s| ≤ 1) :
    Filter.Tendsto (fun p : ℝ × ℝ ↦ exampleF1 τ₂(s * p.1, s * p.2) / ζω(p.1, p.2))
      (nhdsWithin 0 {0}ᶜ) (nhds (s : ℂ)) := by
  let g : ℝ → ℂ := fun t ↦ (Complex.exp (twoPiI * t) - 1) / twoPiI
  have hg : HasDerivAt g 1 0 := by
    have hl : HasDerivAt (fun t : ℝ ↦ twoPiI * (t : ℂ)) twoPiI 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul twoPiI
    simpa [g, div_self two_pi_I_ne_zero] using (hl.cexp.sub_const 1).div_const twoPiI
  have hlo : (fun t : ℝ ↦ g t - (t : ℂ)) =o[nhds 0] (fun t : ℝ ↦ t) := by
    simpa [g] using hg.isLittleO
  rw [Metric.tendsto_nhds]; intro ε hε; have hc : 0 < Real.sqrt 3 / 8 * ε := by positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hlo.bound hc)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]; refine ⟨δ, hδ, fun p hp hp0 ↦ ?_⟩
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr (Set.mem_compl_singleton_iff.mp hp0)
  have hr (t : ℝ) (ht : ‖t‖ ≤ ‖p‖) : ‖g (s * t) - ((s * t : ℝ) : ℂ)‖ ≤ Real.sqrt 3 / 8 * ε * ‖p‖ :=
    by have hst : ‖s * t‖ ≤ ‖p‖ := by
         rw [norm_mul, Real.norm_eq_abs]
         exact (mul_le_of_le_one_left (norm_nonneg t) hs).trans ht
       have hmem : s * t ∈ Metric.ball (0 : ℝ) δ := by
         rw [Metric.mem_ball, dist_zero_right]; exact hst.trans_lt (by rwa [← dist_zero_right])
       exact (hball hmem).trans (mul_le_mul_of_nonneg_left hst hc.le)
  have hr1 := hr p.1 (norm_fst_le p); have hr2 := hr p.2 (norm_snd_le p); set ζ : ℂ := ζω(p.1, p.2)
  have hζ_ge : Real.sqrt 3 / 2 * ‖p‖ ≤ ‖ζ‖ := norm_real_add_mul_omega_ge p.1 p.2
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le (by positivity) hζ_ge).ne'
  have hf_eq : exampleF1 τ₂(s * p.1, s * p.2) = (s : ℂ) * ζ +
      ((g (s * p.1) - ((s * p.1 : ℝ) : ℂ)) + omega * (g (s * p.2) - ((s * p.2 : ℝ) : ℂ))) := by
    simp only [exampleF1, ContinuousMap.coe_mk, fourier_coe_apply, g, ζ]
    push_cast; simp only [div_one, mul_one]; ring
  rw [hf_eq, add_div, mul_div_assoc, div_self hζ_ne, mul_one, dist_eq_norm, add_sub_cancel_left,
    norm_div]
  have hnum : ‖(g (s * p.1) - ((s * p.1 : ℝ) : ℂ)) +
      omega * (g (s * p.2) - ((s * p.2 : ℝ) : ℂ))‖ ≤ Real.sqrt 3 / 4 * ε * ‖p‖ :=
    ((norm_add_le _ _).trans (by rw [norm_mul])).trans (by rw [norm_omega, one_mul]; linarith)
  have hsq3 : Real.sqrt 3 ≠ 0 := (by positivity); have hp_ne : ‖p‖ ≠ 0 := hp_pos.ne'
  refine (div_le_div₀ (by positivity) hnum (by positivity) hζ_ge).trans_lt ?_
  rw [show (Real.sqrt 3 / 4 * ε * ‖p‖) / (Real.sqrt 3 / 2 * ‖p‖) = ε / 2 by field_simp; ring]
  exact half_lt_self hε

/-- Explicit non-degenerate `TBG2ZeroMode` witness on `Torus2`. -/
noncomputable def exampleTBG2ZeroMode : TBG2ZeroMode where
  u0 := { toFun := fun r ↦ WithLp.toLp 2 ![exampleF1 r, exampleF1 (-r)]
          continuous_toFun := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by
            fin_cases i; exacts [exampleF1.continuous, exampleF1.continuous.comp continuous_neg] }
  u0_zero_iff r := by
    rw [← exampleF1_both_zero_iff]
    exact ⟨fun h ↦ ⟨congrFun (congrArg WithLp.ofLp h) 0, congrFun (congrArg WithLp.ofLp h) 1⟩,
      fun ⟨h1, h2⟩ ↦ by ext i; fin_cases i <;> simp [h1, h2]⟩
  u0_norm_neg r := by
    dsimp only [ContinuousMap.coe_mk]
    let v₁ : Eucl(2) := WithLp.toLp 2 ![exampleF1 (-r), exampleF1 (- -r)]
    let v₂ : Eucl(2) := WithLp.toLp 2 ![exampleF1 r, exampleF1 (-r)]
    have hsq : ‖v₁‖ ^ 2 = ‖v₂‖ ^ 2 := by
      simp only [v₁, v₂, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, neg_neg]; ring
    nlinarith [norm_nonneg v₁, norm_nonneg v₂]
  res0 := (deriv theta1 0)⁻¹ • WithLp.toLp 2 ![1, -1]
  res0_ne_zero := smul_ne_zero (inv_ne_zero deriv_theta1_zero_ne_zero) fun h0 ↦ by
    have := congrFun (congrArg WithLp.ofLp h0) 0; norm_num at this
  tendsto_div_theta1 := by
    let ζ : ℝ × ℝ → ℂ := fun p ↦ ζω(p.1, p.2)
    have hζ_ne {p : ℝ × ℝ} (hp : p ≠ 0) : ζ p ≠ 0 := fun h0 ↦ hp (Prod.ext
      ((real_add_mul_omega_eq_zero_iff p.1 p.2).mp h0).1
      ((real_add_mul_omega_eq_zero_iff p.1 p.2).mp h0).2)
    have hζ_nhds : Filter.Tendsto ζ (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [ζ] using ((by fun_prop : Continuous ζ).continuousWithinAt (x := 0)).tendsto)
        (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun _ ↦ hζ_ne))
    have hth := tendsto_id_div_theta1.comp hζ_nhds
    have hmul_th {F : ℝ × ℝ → ℂ} {c : ℂ}
        (hF : Filter.Tendsto (fun p ↦ F p / ζ p) (nhdsWithin 0 {0}ᶜ) (nhds c)) :
        Filter.Tendsto (fun p ↦ (theta1 (ζ p))⁻¹ * F p)
          (nhdsWithin 0 {0}ᶜ) (nhds ((deriv theta1 0)⁻¹ * c)) :=
      (hth.mul hF).congr' <| eventually_nhdsWithin_iff.mpr <| Filter.Eventually.of_forall fun p hp ↦
        by dsimp only [Function.comp_apply]
           rw [div_mul_div_comm, mul_comm (ζ p), mul_div_mul_right _ _ (hζ_ne hp), inv_mul_eq_div]
    have hf1 : Filter.Tendsto (fun p ↦ exampleF1 τ₂(p.1, p.2) / ζ p) (nhdsWithin 0 {0}ᶜ) (nhds 1) :=
      by simpa [ζ] using tendsto_exampleF1_div_zeta 1 (by norm_num)
    have hf2 : Filter.Tendsto (fun p ↦ exampleF1 (-τ₂(p.1, p.2)) / ζ p)
        (nhdsWithin 0 {0}ᶜ) (nhds (-1)) := by
      simpa [ζ] using (tendsto_exampleF1_div_zeta (-1) (by norm_num)).congr fun p ↦ by
        congr 2; ext <;> simp
    have hvec : Filter.Tendsto (fun p : ℝ × ℝ ↦ WithLp.toLp 2
        ![(theta1 (ζ p))⁻¹ * exampleF1 τ₂(p.1, p.2), (theta1 (ζ p))⁻¹ * exampleF1 (-τ₂(p.1, p.2))])
        (nhdsWithin 0 {0}ᶜ)
        (nhds (WithLp.toLp 2 ![(deriv theta1 0)⁻¹ * 1, (deriv theta1 0)⁻¹ * (-1)])) :=
      (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp <| tendsto_pi_nhds.mpr fun i ↦ by
        fin_cases i; exacts [hmul_th hf1, hmul_th hf2]
    have hres : ((deriv theta1 0)⁻¹ • WithLp.toLp 2 ![1, -1] : Eucl(2)) =
        WithLp.toLp 2 ![(deriv theta1 0)⁻¹ * 1, (deriv theta1 0)⁻¹ * (-1)] := by
      ext i; fin_cases i <;> simp
    rw [hres]; exact hvec.congr fun p ↦ by ext i; fin_cases i <;> simp [ζ]

private noncomputable def tbgFactorTorus (κ₁ κ₂ : ℝ) (r : Torus2) : ℂ :=
  Function.Periodic.lift (c := (1 : ℝ))
    (f := fun t₁ : ℝ ↦ Function.Periodic.lift (tbgFactor_periodic_right κ₁ κ₂ t₁) r.2)
    (fun t₁ ↦ by induction r.2 using QuotientAddGroup.induction_on with
      | H t₂ => exact tbgFactor_periodic_left κ₁ κ₂ t₁ t₂) r.1
private lemma tbgFactorTorus_coe (κ₁ κ₂ t₁ t₂ : ℝ) :
    tbgFactorTorus κ₁ κ₂ τ₂(t₁, t₂) = tbgFactor κ₁ κ₂ t₁ t₂ := by rfl
private lemma torus2_coe_eq_zero_iff (t₁ t₂ : ℝ) :
    τ₂(t₁, t₂) = 0 ↔ ∃ m n : ℤ, t₁ = m ∧ t₂ = n := by
  rw [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, AddCircle.coe_eq_zero_iff,
    AddCircle.coe_eq_zero_iff]; simp [eq_comm]
private lemma torus2_cases {P : Torus2 → Prop} (h0 : P 0)
    (hne : ∀ t₁ t₂ : ℝ, (¬∃ m n : ℤ, t₁ = m ∧ t₂ = n) → P τ₂(t₁, t₂)) : ∀ r : Torus2, P r := by
  rintro ⟨r₁, r₂⟩; induction r₁ using QuotientAddGroup.induction_on with | H t₁ =>
  induction r₂ using QuotientAddGroup.induction_on with | H t₂ =>
  exact if hr : τ₂(t₁, t₂) = 0 then hr ▸ h0
    else hne t₁ t₂ fun h ↦ hr ((torus2_coe_eq_zero_iff t₁ t₂).mpr h)

section ContinuousTBGBloch
variable (Z : TBG2ZeroMode)

private noncomputable def tbgBlochUnnormFun (κ₁ κ₂ : ℝ) (r : Torus2) : Eucl(2) := by
  classical exact if r = 0 then theta1 ζω(κ₁, κ₂) • Z.res0 else tbgFactorTorus κ₁ κ₂ r • Z.u0 r
private lemma continuous_tbgBlochUnnormFun_lifted :
    Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ tbgBlochUnnormFun Z q.1.1 q.1.2 τ₂(q.2.1, q.2.2) := by
  let qMap : ℝ × ℝ → Torus2 := fun t ↦ τ₂(t.1, t.2)
  have hqMap : Continuous qMap := (continuous_quotient_mk'.comp continuous_fst).prodMk
    (continuous_quotient_mk'.comp continuous_snd)
  set G : (ℝ × ℝ) × (ℝ × ℝ) → Eucl(2) := fun q ↦ tbgBlochUnnormFun Z q.1.1 q.1.2 (qMap q.2)
  have hG0 (κ₀ : ℝ × ℝ) : ContinuousAt G (κ₀, 0) := by
    let A : (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun q ↦
      Complex.exp (twoPiI * ζω(q.1.1, q.1.2) * q.2.2) * theta1 (ζω(q.2.1, q.2.2) + ζω(q.1.1, q.1.2))
    let B : ℝ × ℝ → Eucl(2) := fun t ↦
      if t = 0 then Z.res0 else (theta1 ζω(t.1, t.2))⁻¹ • Z.u0 (qMap t)
    have hA : Continuous A := Continuous.mul (by fun_prop) (continuous_theta1.comp (by fun_prop))
    have hB : ContinuousAt B 0 := by
      rw [continuousAt_iff_punctured_nhds, show B 0 = Z.res0 by simp [B]]
      exact Z.tendsto_div_theta1.congr' <| eventually_nhdsWithin_iff.mpr <|
        Filter.Eventually.of_forall fun t ht ↦ by simp [B, Set.mem_compl_singleton_iff.mp ht, qMap]
    have hAB : ContinuousAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ A q • B q.2) (κ₀, 0) :=
      hA.continuousAt.smul (ContinuousAt.comp (g := B)
        (f := Prod.snd (α := ℝ × ℝ) (β := ℝ × ℝ)) (x := (κ₀, (0 : ℝ × ℝ)))
        hB continuous_snd.continuousAt)
    have hopen : IsOpen ((Set.univ : Set (ℝ × ℝ)) ×ˢ {t : ℝ × ℝ | |t.1| < 1 ∧ |t.2| < 1}) :=
      isOpen_univ.prod ((isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const))
    refine hAB.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ⟨trivial, by simp⟩] with ⟨κ, t⟩ ⟨_, ht1, ht2⟩
    by_cases ht0 : t = 0
    · subst ht0; simp [G, tbgBlochUnnormFun, qMap, A, B]
    · have hq0 : qMap t ≠ 0 := fun h0 ↦ by
        obtain ⟨m, n, hm, hn⟩ := (torus2_coe_eq_zero_iff t.1 t.2).mp h0
        have hm0 : m = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast (hm ▸ ht1 : |(m : ℝ)| < 1))
        have hn0 : n = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast (hn ▸ ht2 : |(n : ℝ)| < 1))
        exact ht0 (Prod.ext (by simp [hm, hm0]) (by simp [hn, hn0]))
      simp only [G, tbgBlochUnnormFun, hq0, ↓reduceIte, qMap, tbgFactorTorus_coe,
        tbgFactor_def, A, B, ht0, div_eq_mul_inv, mul_assoc, smul_smul]
  rw [continuous_iff_continuousAt]; rintro ⟨κ₀, t₀⟩; by_cases ht : ∃ m n : ℤ, t₀.1 = m ∧ t₀.2 = n
  · obtain ⟨m, n, hm, hn⟩ := ht
    let shift : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun q ↦ (q.1, (q.2.1 - m, q.2.2 - n))
    have hshift : Continuous shift := continuous_fst.prodMk
      (((continuous_fst.comp continuous_snd).sub continuous_const).prodMk
        ((continuous_snd.comp continuous_snd).sub continuous_const))
    have hpt : shift (κ₀, t₀) = (κ₀, 0) := by ext <;> simp [shift, hm, hn]
    refine ((hpt ▸ hG0 κ₀).comp hshift.continuousAt).congr (Filter.Eventually.of_forall fun q ↦ ?_)
    have hq_eq : qMap (q.2.1 - m, q.2.2 - n) = qMap q.2 := by ext <;> simp [qMap]
    simp [G, shift, hq_eq]
  · have hden : theta1 ζω(t₀.1, t₀.2) ≠ 0 := by rwa [ne_eq, theta1_real_eq_zero_iff]
    have hf_at : ContinuousAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ tbgFactor q.1.1 q.1.2 q.2.1 q.2.2)
        (κ₀, t₀) := by
      simp only [tbgFactor_def]
      exact ContinuousAt.mul (by fun_prop) ((continuous_theta1.comp (by fun_prop)).continuousAt.div
        (continuous_theta1.comp (by fun_prop)).continuousAt hden)
    have hF : ContinuousAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
        tbgFactor q.1.1 q.1.2 q.2.1 q.2.2 • Z.u0 (qMap q.2)) (κ₀, t₀) :=
      hf_at.smul (Z.u0.continuous.comp (hqMap.comp continuous_snd)).continuousAt
    have hq0 : qMap t₀ ≠ 0 := fun h0 ↦ ht ((torus2_coe_eq_zero_iff t₀.1 t₀.2).mp h0)
    refine hF.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_univ.prod (isOpen_compl_singleton.preimage hqMap)).mem_nhds
      ⟨trivial, hq0⟩] with ⟨κ, t⟩ ⟨_, hqt⟩
    simp only [G, tbgBlochUnnormFun, show qMap t ≠ 0 from hqt, ↓reduceIte, qMap, tbgFactorTorus_coe]
private lemma continuous_tbgBlochUnnormFun_joint :
    Continuous fun p : (ℝ × ℝ) × Torus2 ↦ tbgBlochUnnormFun Z p.1.1 p.1.2 p.2 := by
  let π : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × Torus2 := fun q ↦ (q.1, τ₂(q.2.1, q.2.2))
  have hsurj : Function.Surjective π := fun ⟨κ, r₁, r₂⟩ ↦ by
    obtain ⟨t₁, rfl⟩ := QuotientAddGroup.mk_surjective r₁
    obtain ⟨t₂, rfl⟩ := QuotientAddGroup.mk_surjective r₂; exact ⟨(κ, (t₁, t₂)), rfl⟩
  have hopen : IsOpenMap π :=
    IsOpenMap.id.prodMap (QuotientAddGroup.isOpenMap_coe.prodMap QuotientAddGroup.isOpenMap_coe)
  rw [continuous_def]; intro U hU; rw [← Set.image_preimage_eq (_ ⁻¹' U) hsurj]
  exact hopen _ ((continuous_tbgBlochUnnormFun_lifted Z).isOpen_preimage _ hU)

/-- Unnormalized continuous chiral TBG-2 Bloch spinor `F_k(r) u_0(r)` on `Torus2`. -/
noncomputable def tbgBlochUnnorm (κ₁ κ₂ : ℝ) : CSpinor where
  toFun := tbgBlochUnnormFun Z κ₁ κ₂
  continuous_toFun := (continuous_tbgBlochUnnormFun_joint Z).comp
    ((continuous_const : Continuous fun _ : Torus2 ↦ (κ₁, κ₂)).prodMk continuous_id)
@[simp] lemma tbgBlochUnnorm_zero (κ₁ κ₂ : ℝ) :
    tbgBlochUnnorm Z κ₁ κ₂ 0 = theta1 ζω(κ₁, κ₂) • Z.res0 := by
  simp [tbgBlochUnnorm, tbgBlochUnnormFun]
lemma tbgBlochUnnorm_coe_of_ne (κ₁ κ₂ : ℝ) {t₁ t₂ : ℝ} (ht : ¬∃ m n : ℤ, t₁ = m ∧ t₂ = n) :
    tbgBlochUnnorm Z κ₁ κ₂ τ₂(t₁, t₂) = tbgFactor κ₁ κ₂ t₁ t₂ • Z.u0 τ₂(t₁, t₂) := by
  have hr : τ₂(t₁, t₂) ≠ 0 := fun h ↦ ht ((torus2_coe_eq_zero_iff t₁ t₂).mp h)
  simpa [tbgBlochUnnorm, tbgBlochUnnormFun, hr] using tbgFactorTorus_coe κ₁ κ₂ t₁ t₂ ▸ rfl
/-- Joint continuity of `(κ, r) ↦ tbgBlochUnnorm Z κ.1 κ.2 r` on `(ℝ × ℝ) × Torus2`. -/
theorem tbgBlochUnnorm_continuous_joint :
    Continuous (fun p : (ℝ × ℝ) × Torus2 ↦ tbgBlochUnnorm Z p.1.1 p.1.2 p.2) :=
  continuous_tbgBlochUnnormFun_joint Z
/-- Exact zero locus of `tbgBlochUnnorm` on `Torus2`. -/
theorem tbgBlochUnnorm_eq_zero_iff (κ₁ κ₂ : ℝ) (r : Torus2) :
    tbgBlochUnnorm Z κ₁ κ₂ r = 0 ↔ r = (-(κ₁ : AC1), -(κ₂ : AC1)) := by
  revert r; refine torus2_cases ?_ fun t₁ t₂ ht ↦ ?_
  · rw [tbgBlochUnnorm_zero, smul_eq_zero, or_iff_left Z.res0_ne_zero, theta1_real_eq_zero_iff,
      ← torus2_coe_eq_zero_iff, Prod.ext_iff, Prod.ext_iff]; simp [eq_comm]
  · have hr : τ₂(t₁, t₂) ≠ 0 := fun h ↦ ht ((torus2_coe_eq_zero_iff t₁ t₂).mp h)
    rw [tbgBlochUnnorm_coe_of_ne Z κ₁ κ₂ ht, smul_eq_zero, or_iff_left (mt (Z.u0_zero_iff _).mp hr),
      tbgFactor_zero_iff ht, ← torus2_coe_eq_zero_iff (t₁ + κ₁) (t₂ + κ₂)]
    simp [Prod.ext_iff, add_eq_zero_iff_eq_neg]
/-- Reflection-norm symmetry `‖u_{-k}(-r)‖ = ‖u_k(r)‖` for `tbgBlochUnnorm`. -/
theorem tbgBlochUnnorm_norm_neg (κ₁ κ₂ : ℝ) (r : Torus2) :
    ‖tbgBlochUnnorm Z (-κ₁) (-κ₂) (-r)‖ = ‖tbgBlochUnnorm Z κ₁ κ₂ r‖ := by
  revert r; refine torus2_cases ?_ fun t₁ t₂ ht ↦ ?_
  · rw [neg_zero, tbgBlochUnnorm_zero, tbgBlochUnnorm_zero, norm_smul, norm_smul]; push_cast
    rw [show -(κ₁ : ℂ) + -(κ₂ : ℂ) * omega = -ζω(κ₁, κ₂) by ring, theta1_neg, norm_neg]
  · have hnt : ¬∃ m n : ℤ, -t₁ = m ∧ -t₂ = n := fun ⟨m, n, hm, hn⟩ ↦
      ht ⟨-m, -n, by push_cast; linarith, by push_cast; linarith⟩
    have hneg_r : -τ₂(t₁, t₂) = τ₂(-t₁, -t₂) := by ext <;> simp
    rw [hneg_r, tbgBlochUnnorm_coe_of_ne Z (-κ₁) (-κ₂) hnt, tbgBlochUnnorm_coe_of_ne Z κ₁ κ₂ ht,
      norm_smul, norm_smul, tbgFactor_neg, ← hneg_r, Z.u0_norm_neg]
/-- Reciprocal-lattice shift law for the pointwise norm of `tbgBlochUnnorm`. -/
theorem tbgBlochUnnorm_shift_k (κ₁ κ₂ : ℝ) (m n : ℤ) (r : Torus2) :
    ‖tbgBlochUnnorm Z (κ₁ + m) (κ₂ + n) r‖ =
      ‖tbgShiftConst κ₁ κ₂ m n‖ * ‖tbgBlochUnnorm Z κ₁ κ₂ r‖ := by
  revert r; refine torus2_cases ?_ fun t₁ t₂ ht ↦ ?_
  · rw [tbgBlochUnnorm_zero, tbgBlochUnnorm_zero, norm_smul, norm_smul]; push_cast
    rw [show (κ₁ : ℂ) + m + ((κ₂ : ℂ) + n) * omega = ζω(κ₁, κ₂) + m + n * omega by ring,
      theta1_add_int, ← tbgShiftConst_def, norm_mul, mul_assoc]
  · rw [tbgBlochUnnorm_coe_of_ne Z (κ₁ + m) (κ₂ + n) ht, tbgBlochUnnorm_coe_of_ne Z κ₁ κ₂ ht,
      norm_smul, norm_smul, tbgFactor_shift_k, norm_mul, norm_mul,
      show twoPiI * ((m : ℂ) * t₂ - (n : ℂ) * t₁) =
        (((2 * Real.pi * (m * t₂ - n * t₁) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, mul_assoc]
/-- Strict positivity of the `L²(Torus2)` norm of `tbgBlochUnnorm Z κ₁ κ₂`. -/
theorem tbgBlochUnnorm_L2_norm_pos (κ₁ κ₂ : ℝ) : 0 < ‖toLp2 (tbgBlochUnnorm Z κ₁ κ₂)‖ := by
  rw [norm_pos_iff]; intro h0; let f := tbgBlochUnnorm Z κ₁ κ₂
  let F : C(Torus2, ℂ) := ⟨fun r ↦ ⟪f r, f r⟫_ℂ, f.continuous.inner f.continuous⟩
  have hF0 : F = 0 := eq_zero_of_forall_fourierCoeff2_eq_zero F fun G ↦ by
    change fourierCoeff2 (fun r ↦ ⟪f r, f r⟫_ℂ) G = 0
    rw [← inner_toLp_torusShift_toLp G f f, h0, inner_zero_left]
  let r₀ : Torus2 := τ₂(-κ₁ + 1 / 2, -κ₂)
  have hr₀ : r₀ ≠ (-(κ₁ : AC1), -(κ₂ : AC1)) := fun heq ↦ by
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp
      (by simpa [r₀] using congrArg Prod.fst heq)
    have : (2 * m : ℤ) = 1 :=
      by exact_mod_cast (by linarith [show (m : ℝ) = 1 / 2 by simpa using hm] : 2 * (m : ℝ) = 1)
    omega
  exact hr₀ ((tbgBlochUnnorm_eq_zero_iff Z κ₁ κ₂ r₀).mp
    (inner_self_eq_zero.mp (congrFun (congrArg DFunLike.coe hF0) r₀)))

end ContinuousTBGBloch

private lemma norm_toLp_sq_eq_integral {d : ℕ} (f : C(Torus2, Eucl(d))) :
    ‖toLp2 f‖ ^ 2 = ∫ r, ‖f r‖ ^ 2 ∂torus2Measure := by
  have h := inner_toLp_torusShift_toLp (d := d) 0 f f; rw [torusShift_zero] at h
  change ⟪toLp2 f, toLp2 f⟫_ℂ = fourierCoeff2 (fun r ↦ ⟪f r, f r⟫_ℂ) 0 at h
  have h1 := congrArg (RCLike.re (K := ℂ)) h; rw [inner_self_eq_norm_sq, fourierCoeff2_def] at h1
  simp only [neg_zero, fourier2_zero, one_mul] at h1
  have hfn : (fun r : Torus2 ↦ ⟪f r, f r⟫_ℂ) = fun r ↦ sqNormC(f r) :=
    funext fun r ↦ by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rwa [hfn, integral_complex_ofReal, RCLike.re_to_complex, Complex.ofReal_re] at h1
private lemma norm_toLp_of_pointwise_norm_mul {d₁ d₂ : ℕ} (f : C(Torus2, Eucl(d₁)))
    (g : C(Torus2, Eucl(d₂))) {c : ℝ} (hc : 0 ≤ c) (h : ∀ r : Torus2, ‖g r‖ = c * ‖f r‖) :
    ‖toLp2 g‖ = c * ‖toLp2 f‖ := by
  have hsq : ‖toLp2 g‖ ^ 2 = (c * ‖toLp2 f‖) ^ 2 := by
    rw [norm_toLp_sq_eq_integral, mul_pow, norm_toLp_sq_eq_integral, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun r ↦ by dsimp only; rw [h r, mul_pow])
  nlinarith [norm_nonneg (toLp2 g), mul_nonneg hc (norm_nonneg (toLp2 f))]
private lemma norm_toLp_of_pointwise_norm_neg {d₁ d₂ : ℕ} (f : C(Torus2, Eucl(d₁)))
    (g : C(Torus2, Eucl(d₂))) (h : ∀ r : Torus2, ‖g r‖ = ‖f (-r)‖) : ‖toLp2 g‖ = ‖toLp2 f‖ := by
  have hsq : ‖toLp2 g‖ ^ 2 = ‖toLp2 f‖ ^ 2 := by
    rw [norm_toLp_sq_eq_integral, norm_toLp_sq_eq_integral,
      show (fun r : Torus2 ↦ ‖g r‖ ^ 2) = fun r ↦ ‖f (-r)‖ ^ 2 from funext fun r ↦ by rw [h r]]
    exact measurePreserving_neg_torus2.integral_comp
      (Homeomorph.neg Torus2).measurableEmbedding (fun r ↦ ‖f r‖ ^ 2)
  nlinarith [norm_nonneg (toLp2 g), norm_nonneg (toLp2 f)]

section NormalizedTBGBloch
variable (Z : TBG2ZeroMode)

/-- `L²(Torus2)`-normalized continuous chiral TBG-2 Bloch spinor `u_k(r)` on `Torus2`. -/
noncomputable def tbgBloch (κ₁ κ₂ : ℝ) : CSpinor :=
  ((‖toLp2 (tbgBlochUnnorm Z κ₁ κ₂)‖ : ℂ)⁻¹) • tbgBlochUnnorm Z κ₁ κ₂
lemma tbgBloch_def (κ₁ κ₂ : ℝ) :
    tbgBloch Z κ₁ κ₂ = ((‖toLp2 (tbgBlochUnnorm Z κ₁ κ₂)‖ : ℂ)⁻¹) • tbgBlochUnnorm Z κ₁ κ₂ := by rfl
/-- Unit `L²(Torus2)` norm of `tbgBloch`. -/
@[simp] theorem norm_toLp_tbgBloch (κ₁ κ₂ : ℝ) : ‖toLp2 (tbgBloch Z κ₁ κ₂)‖ = 1 := by
  have hpos := tbgBlochUnnorm_L2_norm_pos Z κ₁ κ₂
  rw [tbgBloch_def, map_smul, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']
/-- Exact zero locus of `tbgBloch`. -/
theorem tbgBloch_eq_zero_iff (κ₁ κ₂ : ℝ) (r : Torus2) :
    tbgBloch Z κ₁ κ₂ r = 0 ↔ r = (-(κ₁ : AC1), -(κ₂ : AC1)) := by
  have hne : ((‖toLp2 (tbgBlochUnnorm Z κ₁ κ₂)‖ : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (tbgBlochUnnorm_L2_norm_pos Z κ₁ κ₂).ne')
  rw [tbgBloch_def, ContinuousMap.smul_apply, smul_eq_zero, or_iff_right hne,
    tbgBlochUnnorm_eq_zero_iff]
private lemma norm_tbgBloch_apply (κ₁ κ₂ : ℝ) (r : Torus2) :
    ‖tbgBloch Z κ₁ κ₂ r‖ = ‖toLp2 (tbgBlochUnnorm Z κ₁ κ₂)‖⁻¹ * ‖tbgBlochUnnorm Z κ₁ κ₂ r‖ := by
  rw [tbgBloch_def, ContinuousMap.smul_apply, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _)]
/-- Reciprocal-lattice shift invariance `‖u_{k + G}(r)‖ = ‖u_k(r)‖`. -/
theorem tbgBloch_norm_shift_k (κ₁ κ₂ : ℝ) (m n : ℤ) (r : Torus2) :
    ‖tbgBloch Z (κ₁ + m) (κ₂ + n) r‖ = ‖tbgBloch Z κ₁ κ₂ r‖ := by
  have hL2 := norm_toLp_of_pointwise_norm_mul _ _ (norm_nonneg _)
    (tbgBlochUnnorm_shift_k Z κ₁ κ₂ m n)
  have hc : ‖tbgShiftConst κ₁ κ₂ m n‖ ≠ 0 := norm_ne_zero_iff.mpr (tbgShiftConst_ne_zero κ₁ κ₂ m n)
  rw [norm_tbgBloch_apply, norm_tbgBloch_apply, hL2, tbgBlochUnnorm_shift_k]
  field_simp [hc, (tbgBlochUnnorm_L2_norm_pos Z κ₁ κ₂).ne']
/-- Reflection-norm symmetry `‖u_{-k}(-r)‖ = ‖u_k(r)‖` for `tbgBloch`. -/
theorem tbgBloch_norm_neg (κ₁ κ₂ : ℝ) (r : Torus2) :
    ‖tbgBloch Z (-κ₁) (-κ₂) (-r)‖ = ‖tbgBloch Z κ₁ κ₂ r‖ := by
  have hL2 := norm_toLp_of_pointwise_norm_neg (tbgBlochUnnorm Z κ₁ κ₂)
    (tbgBlochUnnorm Z (-κ₁) (-κ₂)) fun r' ↦ by simpa using tbgBlochUnnorm_norm_neg Z κ₁ κ₂ (-r')
  rw [norm_tbgBloch_apply, norm_tbgBloch_apply, hL2, tbgBlochUnnorm_norm_neg]
/-- Continuity of `κ ↦ (tbgBloch Z κ.1 κ.2).toLp` from `ℝ × ℝ` into `BlochSpace 2`. -/
theorem continuous_toLp_tbgBloch : Continuous (fun κ : ℝ × ℝ ↦ toLp2 (tbgBloch Z κ.1 κ.2)) := by
  have hUnnorm : Continuous (fun κ : ℝ × ℝ ↦ tbgBlochUnnorm Z κ.1 κ.2) := by
    rw [Metric.continuous_iff]; intro κ₀ ε hε
    obtain ⟨δ₁, hδ₁, hdist⟩ := Metric.uniformContinuousOn_iff.mp
      (((isCompact_closedBall κ₀ 1).prod isCompact_univ).uniformContinuousOn_of_continuous
        (tbgBlochUnnorm_continuous_joint Z).continuousOn) ε hε
    refine ⟨min 1 δ₁, lt_min zero_lt_one hδ₁, fun κ hκ ↦ ?_⟩
    rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]; intro r
    simpa [dist_eq_norm] using hdist (κ, r)
      ⟨Metric.mem_closedBall.mpr (hκ.trans_le (min_le_left _ _)).le, trivial⟩ (κ₀, r)
      ⟨Metric.mem_closedBall_self zero_le_one, trivial⟩
      (by simpa [Prod.dist_eq] using hκ.trans_le (min_le_right _ _))
  have hLp := (ContinuousMap.toLp 2 torus2Measure ℂ).continuous.comp hUnnorm
  have hinv := (Complex.continuous_ofReal.comp hLp.norm).inv₀ fun κ ↦
    Complex.ofReal_ne_zero.mpr (tbgBlochUnnorm_L2_norm_pos Z κ.1 κ.2).ne'
  exact (hinv.smul hLp).congr fun κ ↦ by simp [tbgBloch_def]

end NormalizedTBGBloch

/-- Reduced reciprocal-lattice coordinates `(-j / nky, i / nkx) ∈ (-1, 0] × [0, 1)` of
`k = (i / nkx) g₁ + (j / nky) g₂ ∈ KGrid nkx nky` in the dual reciprocal basis `g₁ = √3 ω²`,
`g₂ = -√3 ω` satisfying `gᵢ · aⱼ = 2π δᵢⱼ`. -/
noncomputable def gridKappa (nkx nky : ℕ) (k : KGrid nkx nky) : ℝ × ℝ :=
  (-((k.2.val : ℝ) / nky), (k.1.val : ℝ) / nkx)
lemma gridKappa_def (nkx nky : ℕ) (k : KGrid nkx nky) :
    gridKappa nkx nky k = (-((k.2.val : ℝ) / nky), (k.1.val : ℝ) / nkx) := by rfl
/-- Normalized continuous TBG-2 Bloch spinor evaluated at grid momentum `k ∈ KGrid nkx nky`. -/
noncomputable def tbgBlochGrid (Z : TBG2ZeroMode) (nkx nky : ℕ) (k : KGrid nkx nky) : CSpinor :=
  tbgBloch Z (gridKappa nkx nky k).1 (gridKappa nkx nky k).2
lemma tbgBlochGrid_def (Z : TBG2ZeroMode) (nkx nky : ℕ) (k : KGrid nkx nky) :
    tbgBlochGrid Z nkx nky k = tbgBloch Z (gridKappa nkx nky k).1 (gridKappa nkx nky k).2 := by rfl
local notation "uG(" Z ", " a ", " b ", " k ")" => tbgBlochGrid Z a b k
/-- Unique real-space zero `r_*(k) ∈ Torus2` of `tbgBlochGrid Z nkx nky k`. -/
noncomputable def gridZeroPoint (nkx nky : ℕ) (k : KGrid nkx nky) : Torus2 :=
  ((((k.2.val : ℝ) / (nky : ℝ)) : AC1), -(((k.1.val : ℝ) / (nkx : ℝ)) : AC1))
lemma gridZeroPoint_def (nkx nky : ℕ) (k : KGrid nkx nky) : gridZeroPoint nkx nky k =
    ((((k.2.val : ℝ) / (nky : ℝ)) : AC1), -(((k.1.val : ℝ) / (nkx : ℝ)) : AC1)) := by rfl
@[simp] lemma gridZeroPoint_zero (nkx nky : ℕ) : gridZeroPoint nkx nky 0 = 0 := by
  rw [gridZeroPoint_def]; ext <;> simp
/-- Exact zero locus of `tbgBlochGrid` on `Torus2`. -/
theorem tbgBlochGrid_zero_iff (Z : TBG2ZeroMode) (nkx nky : ℕ) (k : KGrid nkx nky) (r : Torus2) :
    tbgBlochGrid Z nkx nky k r = 0 ↔ r = gridZeroPoint nkx nky k := by
  rw [tbgBlochGrid_def, tbgBloch_eq_zero_iff Z, gridKappa_def, gridZeroPoint_def]
  simp only [AddCircle.coe_neg, neg_neg]
private lemma zmod_div_coe_injective (n : ℕ) [NeZero n] :
    Function.Injective (fun a : ZMod n ↦ (((a.val : ℝ) / (n : ℝ)) : AC1)) := by
  intro a b h; dsimp only at h; obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp
    (show ((((a.val : ℝ) / n - (b.val : ℝ) / n) : ℝ) : AC1) = 0 by
      rw [AddCircle.coe_sub, h, sub_self])
  have hm' : (m : ℝ) = (a.val : ℝ) / n - (b.val : ℝ) / n := by simpa using hm
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have ha : (a.val : ℝ) / n < 1 := (div_lt_one hn).mpr (Nat.cast_lt.mpr (ZMod.val_lt a))
  have hb : (b.val : ℝ) / n < 1 := (div_lt_one hn).mpr (Nat.cast_lt.mpr (ZMod.val_lt b))
  have ha0 : 0 ≤ (a.val : ℝ) / n := (by positivity); have hb0 : 0 ≤ (b.val : ℝ) / n := by positivity
  have hm0 : m = 0 := Int.abs_lt_one_iff.mp
    (by exact_mod_cast (abs_lt.mpr ⟨by linarith, by linarith⟩ : |(m : ℝ)| < 1))
  exact ZMod.val_injective n (Nat.cast_injective
    ((div_left_inj₀ hn.ne').mp (by rw [hm0, Int.cast_zero] at hm'; linarith)))
/-- Distinct grid momenta in `KGrid nkx nky` produce distinct zeros in `Torus2`. -/
theorem gridZeroPoint_injective (nkx nky : ℕ) [NeZero nkx] [NeZero nky] :
    Function.Injective (gridZeroPoint nkx nky) := fun _ _ h ↦
  Prod.ext (zmod_div_coe_injective nkx (neg_injective (congrArg Prod.snd h)))
    (zmod_div_coe_injective nky (congrArg Prod.fst h))
private lemma exists_int_neg_val_div (n : ℕ) [NeZero n] (a : ZMod n) :
    ∃ m : ℤ, (((-a).val : ℝ) / n) = -((a.val : ℝ) / n) + (m : ℝ) := by
  by_cases ha : a = 0
  · subst ha; exact ⟨0, by simp⟩
  · refine ⟨1, ?_⟩; simp only [ZMod.neg_val, ha, ↓reduceIte]
    rw [Nat.cast_sub (ZMod.val_lt a).le, sub_div, div_self (Nat.cast_ne_zero.mpr (NeZero.ne n))]
    push_cast; ring
/-- Oddness `gridZeroPoint (-k) = -gridZeroPoint k` for all `k ∈ KGrid nkx nky`. -/
theorem gridZeroPoint_neg (nkx nky : ℕ) [NeZero nkx] [NeZero nky] (k : KGrid nkx nky) :
    gridZeroPoint nkx nky (-k) = -gridZeroPoint nkx nky k := by
  obtain ⟨m₁, hm₁⟩ := exists_int_neg_val_div nkx k.1
  obtain ⟨m₂, hm₂⟩ := exists_int_neg_val_div nky k.2
  have hc (m : ℤ) : ((m : ℝ) : AC1) = 0 := (AddCircle.coe_eq_zero_iff 1).mpr ⟨m, by simp⟩
  rw [gridZeroPoint_def, gridZeroPoint_def]; ext
  · change ((((-k.2).val : ℝ) / (nky : ℝ)) : AC1) = -(((k.2.val : ℝ) / (nky : ℝ)) : AC1)
    rw [hm₂, AddCircle.coe_add, hc m₂, add_zero, AddCircle.coe_neg]
  · change -((((-k.1).val : ℝ) / (nkx : ℝ)) : AC1) = -(-(((k.1.val : ℝ) / (nkx : ℝ)) : AC1))
    rw [hm₁, AddCircle.coe_add, AddCircle.coe_neg, hc m₁, add_zero]
/-- Reflection-norm symmetry `‖u_{-k}(-r)‖ = ‖u_k(r)‖` on `KGrid nkx nky` (including `k = 0`). -/
theorem tbgBlochGrid_norm_neg (Z : TBG2ZeroMode) (nkx nky : ℕ) [NeZero nkx] [NeZero nky]
    (k : KGrid nkx nky) (r : Torus2) :
    ‖tbgBlochGrid Z nkx nky (-k) (-r)‖ = ‖tbgBlochGrid Z nkx nky k r‖ := by
  obtain ⟨m₁, hm₁⟩ := exists_int_neg_val_div nkx k.1
  obtain ⟨m₂, hm₂⟩ := exists_int_neg_val_div nky k.2
  simp only [tbgBlochGrid_def, gridKappa_def, Prod.fst_neg, Prod.snd_neg, hm₁, hm₂]
  have hfst : -(-((k.2.val : ℝ) / nky) + (m₂ : ℝ)) =
      -(-((k.2.val : ℝ) / nky)) + ((-m₂ : ℤ) : ℝ) := by push_cast; ring
  have hsnd : -((k.1.val : ℝ) / nkx) + (m₁ : ℝ) = -((k.1.val : ℝ) / nkx) + (m₁ : ℝ) := rfl
  rw [hfst, hsnd, tbgBloch_norm_shift_k, tbgBloch_norm_neg]

private noncomputable def conjNegSpinor (f : CSpinor) : CSpinor where
  toFun r := WithLp.toLp 2 ![starRingEnd ℂ (f (-r) 0), starRingEnd ℂ (f (-r) 1)]
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by
    fin_cases i <;> exact continuous_star.comp
      ((PiLp.continuous_apply 2 _ _).comp (f.continuous.comp continuous_neg))
private lemma norm_conjNegSpinor (f : CSpinor) (r : Torus2) : ‖conjNegSpinor f r‖ = ‖f (-r)‖ := by
  have hsq : ‖conjNegSpinor f r‖ ^ 2 = ‖f (-r)‖ ^ 2 := by
    simp [conjNegSpinor, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  nlinarith [norm_nonneg (conjNegSpinor f r), norm_nonneg (f (-r))]
private noncomputable def placeSpinorBlock (d idx : ℕ) (f : CSpinor) : C(Torus2, Eucl(d)) where
  toFun r := WithLp.toLp 2 fun i : Fin d ↦
    if i.val = 2 * idx then f r 0 else if i.val = 2 * idx + 1 then f r 1 else 0
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by
    split_ifs; exacts [(PiLp.continuous_apply 2 _ 0).comp f.continuous,
      (PiLp.continuous_apply 2 _ 1).comp f.continuous, continuous_const]
private lemma inner_placeSpinorBlock_ne {d idx₁ idx₂ : ℕ} (hne : idx₁ ≠ idx₂)
    (f g : CSpinor) (r r' : Torus2) :
    ⟪placeSpinorBlock d idx₁ f r, placeSpinorBlock d idx₂ g r'⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp only [placeSpinorBlock, ContinuousMap.coe_mk, WithLp.ofLp_toLp]
  split_ifs <;> first | omega | simp
private lemma inner_placeSpinorBlock_eq {d idx : ℕ} (hd : 2 * idx + 1 < d)
    (f g : CSpinor) (r r' : Torus2) :
    ⟪placeSpinorBlock d idx f r, placeSpinorBlock d idx g r'⟫_ℂ = ⟪f r, g r'⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two]
  let i₀ : Fin d := ⟨2 * idx, by omega⟩; let i₁ : Fin d := ⟨2 * idx + 1, hd⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩)]
  have hrest : ∑ x ∈ (Finset.univ.erase i₀).erase i₁,
      ⟪placeSpinorBlock d idx f r x, placeSpinorBlock d idx g r' x⟫_ℂ = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      have hx1 : x.val ≠ 2 * idx + 1 := fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)
      have hx0 : x.val ≠ 2 * idx :=
        fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext h)
      simp [placeSpinorBlock, hx0, hx1]
  rw [hrest, add_zero]; simp [placeSpinorBlock, i₀, i₁]
private lemma norm_toLp_placeSpinorBlock {d idx : ℕ} (hd : 2 * idx + 1 < d) (f : CSpinor) :
    ‖toLp2 (placeSpinorBlock d idx f)‖ = ‖toLp2 f‖ :=
  (norm_toLp_of_pointwise_norm_mul f (placeSpinorBlock d idx f) zero_le_one fun r ↦ by
    rw [one_mul]; have hre := congrArg (RCLike.re (K := ℂ)) (inner_placeSpinorBlock_eq hd f f r r)
    rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hre
    nlinarith [norm_nonneg (placeSpinorBlock d idx f r), norm_nonneg (f r)]).trans (one_mul _)
private lemma formFactorGrid_eq_fourierCoeff2_pairProduct {M nkx nky d : ℕ} [NeZero nkx]
    [NeZero nky] (C : ContinuousBlochSystem M nkx nky d) (k : KGrid nkx nky) (q' : ℤ × ℤ)
    (m n : Fin (2 * M)) : C.toFlatBandSystem.formFactorGrid k q' m n =
      fourierCoeff2 (fun r ↦ ⟪C.u m k r, C.u n (toKGrid nkx nky (liftKGrid nkx nky k + q')) r⟫_ℂ)
        (recipCoord nkx nky (liftKGrid nkx nky k + q')) := by
  let p := liftKGrid nkx nky k + q'; have h := liftKGrid_add_recipLift_recipCoord nkx nky p
  have hq : q' = liftKGrid nkx nky (toKGrid nkx nky p) - liftKGrid nkx nky k +
      recipLift nkx nky (recipCoord nkx nky p) := by
    dsimp only [p] at h ⊢
    calc q' = (liftKGrid nkx nky k + q') - liftKGrid nkx nky k := by abel
      _ = (liftKGrid nkx nky (toKGrid nkx nky (liftKGrid nkx nky k + q')) +
            recipLift nkx nky (recipCoord nkx nky (liftKGrid nkx nky k + q'))) -
            liftKGrid nkx nky k := by rw [h]
      _ = _ := by abel
  conv_lhs => rw [hq]
  simpa only [ContinuousBlochSystem.pairProduct_apply] using
    (C.fourierCoeff2_pairProduct_offdiag k (toKGrid nkx nky p) (recipCoord nkx nky p) m n).symm
private noncomputable def tbgBlockBloch (M d : ℕ) (Z : TBG2ZeroMode) (nkx nky : ℕ)
    (blk : Fin (2 * M) → ℕ) (hblk : Function.Injective blk) (hbd : ∀ m, 2 * blk m + 1 < d)
    (sign : Fin (2 * M) → Bool) : ContinuousBlochSystem M nkx nky d where
  u m k := placeSpinorBlock d (blk m)
    (if sign m then uG(Z, nkx, nky, k) else conjNegSpinor uG(Z, nkx, nky, k))
  orthonormal k := by
    let ui (m : Fin (2 * M)) := placeSpinorBlock d (blk m)
      (if sign m then uG(Z, nkx, nky, k) else conjNegSpinor uG(Z, nkx, nky, k))
    change Orthonormal ℂ fun m ↦ toLp2 (ui m); rw [orthonormal_iff_ite]; intro i j
    by_cases hij : i = j
    · subst hij; dsimp only [ui]
      simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, norm_toLp_placeSpinorBlock (hbd i)]
      cases sign i <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [norm_toLp_of_pointwise_norm_neg uG(Z, nkx, nky, k) _ (norm_conjNegSpinor _),
          tbgBlochGrid_def, norm_toLp_tbgBloch]; simp
      · rw [tbgBlochGrid_def, norm_toLp_tbgBloch]; simp
    · simp only [hij, ↓reduceIte]; have h := inner_toLp_torusShift_toLp (d := d) 0 (ui i) (ui j)
      rw [torusShift_zero] at h
      have h0 : (fun r : Torus2 ↦ ⟪ui i r, ui j r⟫_ℂ) = 0 :=
        funext fun r ↦ inner_placeSpinorBlock_ne (hblk.ne hij) _ _ r r
      exact h.trans (by rw [h0, fourierCoeff2_zero])
private lemma tbgBlockBloch_pairProduct {M d : ℕ} (Z : TBG2ZeroMode) (nkx nky : ℕ)
    (blk : Fin (2 * M) → ℕ) (hblk : Function.Injective blk) (hbd : ∀ m, 2 * blk m + 1 < d)
    (sign : Fin (2 * M) → Bool) (k : KGrid nkx nky) (r : Torus2) :
    (tbgBlockBloch M d Z nkx nky blk hblk hbd sign).pairProduct k k r = Matrix.diagonal fun m ↦
      if sign m then sqNormC(uG(Z, nkx, nky, k) r) else sqNormC(uG(Z, nkx, nky, k) (-r)) := by
  ext m n; rw [ContinuousBlochSystem.pairProduct_apply]; by_cases hmn : m = n
  · subst hmn; simp only [tbgBlockBloch, Matrix.diagonal_apply_eq,
      inner_placeSpinorBlock_eq (hbd m), inner_self_eq_norm_sq_to_K]
    cases sign m <;> simp [norm_conjNegSpinor]
  · simp only [tbgBlockBloch, Matrix.diagonal_apply_ne _ hmn]
    exact inner_placeSpinorBlock_ne (hblk.ne hmn) _ _ r r
private lemma spinless_blk_inj : Function.Injective (![1, 0] : Fin 2 → ℕ) := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢
private lemma spinless_blk_bd : ∀ m : Fin 2, 2 * (![1, 0] : Fin 2 → ℕ) m + 1 < 4 := by
  intro m; fin_cases m <;> decide

section TBGModels
variable (Z : TBG2ZeroMode) (nkx nky : ℕ)

/-- Spinless chiral TBG-2 `ContinuousBlochSystem` (`M = 1`, `d = 4`). -/
noncomputable def tbgSpinlessBloch : ContinuousBlochSystem 1 nkx nky 4 :=
  tbgBlockBloch 1 4 Z nkx nky ![1, 0] spinless_blk_inj spinless_blk_bd ![true, false]
local notation "spFF(" Z ", " nkx ", " nky ")" => FlatBandSystem.formFactorGrid
  (ContinuousBlochSystem.toFlatBandSystem (tbgSpinlessBloch Z nkx nky))
@[simp] lemma tbgSpinlessBloch_u_zero (k : KGrid nkx nky) (r : Torus2) :
    (tbgSpinlessBloch Z nkx nky).u 0 k r = lowerSpinor uG(Z, nkx, nky, k) r := by
  ext i; fin_cases i <;> simp [tbgSpinlessBloch, tbgBlockBloch, placeSpinorBlock, lowerSpinor_def]
@[simp] lemma tbgSpinlessBloch_u_one (k : KGrid nkx nky) (r : Torus2) :
    (tbgSpinlessBloch Z nkx nky).u 1 k r = symQ (lowerSpinor uG(Z, nkx, nky, k)) r := by
  ext i; fin_cases i <;> simp [tbgSpinlessBloch, tbgBlockBloch, placeSpinorBlock, symQ_def,
    lowerSpinor_def, conjNegSpinor]
private lemma tbgBlockBloch_formFactor_eq {M d : ℕ} [NeZero nkx] [NeZero nky]
    (blk : Fin (2 * M) → ℕ) (hblk : Function.Injective blk) (hbd : ∀ m, 2 * blk m + 1 < d)
    (sign : Fin (2 * M) → Bool) (k : KGrid nkx nky) (q' : ℤ × ℤ) :
    (tbgBlockBloch M d Z nkx nky blk hblk hbd sign).toFlatBandSystem.formFactorGrid k q' =
      Matrix.diagonal fun m ↦ if sign m then spFF(Z, nkx, nky) k q' 0 0
        else spFF(Z, nkx, nky) k q' 1 1 := by
  rw [tbgSpinlessBloch]; ext m n; rw [formFactorGrid_eq_fourierCoeff2_pairProduct]
  by_cases hmn : m = n
  · subst hmn; simp only [tbgBlockBloch, Matrix.diagonal_apply_eq]
    cases sign m <;> simp only [Bool.false_eq_true, ↓reduceIte,
      formFactorGrid_eq_fourierCoeff2_pairProduct, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    (congr 1; funext r
     rw [inner_placeSpinorBlock_eq (hbd m), inner_placeSpinorBlock_eq (by decide)])
  · rw [Matrix.diagonal_apply_ne _ hmn]
    have h0 : (fun r : Torus2 ↦ ⟪(tbgBlockBloch M d Z nkx nky blk hblk hbd sign).u m k r,
        (tbgBlockBloch M d Z nkx nky blk hblk hbd sign).u n
          (toKGrid nkx nky (liftKGrid nkx nky k + q')) r⟫_ℂ) = 0 :=
      funext fun r ↦ inner_placeSpinorBlock_ne (hblk.ne hmn) _ _ r r
    rw [h0, fourierCoeff2_zero]
/-- Diagonal pair-product matrix `ρ_{k, k}(r)` for spinless chiral TBG-2. -/
theorem tbgSpinlessBloch_pairProduct (k : KGrid nkx nky) (r : Torus2) :
    (tbgSpinlessBloch Z nkx nky).pairProduct k k r =
      Matrix.diagonal ![sqNormC(uG(Z, nkx, nky, k) r), sqNormC(uG(Z, nkx, nky, k) (-r))] := by
  rw [tbgSpinlessBloch, tbgBlockBloch_pairProduct]; congr 1; ext m; fin_cases m <;> rfl
/-- Diagonal form factor `Λ_k(q')` of spinless chiral TBG-2 for all `k` and `q'`. -/
theorem tbgSpinlessBloch_formFactor_diag [NeZero nkx] [NeZero nky] (k : KGrid nkx nky) (q' : ℤ × ℤ)
    (m n : Fin 2) (hmn : m ≠ n) : spFF(Z, nkx, nky) k q' m n = 0 := by
  rw [tbgSpinlessBloch, tbgBlockBloch_formFactor_eq, Matrix.diagonal_apply_ne _ hmn]
/-- Reciprocal-lattice trace sum rule: `∑_{k ∈ K} Tr(Λ_k(G) diag(1, -1)) = 0` for all `G ∈ Γ*`. -/
theorem tbgSpinlessBloch_sum_rule [NeZero nkx] [NeZero nky] (G : ℤ × ℤ) : ∑ k : KGrid nkx nky,
    (spFF(Z, nkx, nky) k (recipLift nkx nky G) * Matrix.diagonal ![1, -1]).trace = 0 := by
  have htr (k : KGrid nkx nky) :
      (spFF(Z, nkx, nky) k (recipLift nkx nky G) * Matrix.diagonal ![1, -1]).trace =
      fourierCoeff2 (fun r ↦ sqNormC(uG(Z, nkx, nky, k) r)) G -
        fourierCoeff2 (fun r ↦ sqNormC(uG(Z, nkx, nky, -k) r)) G := by
    rw [Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag, Matrix.mul_diagonal, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_neg, ← sub_eq_add_neg,
      ← ContinuousBlochSystem.fourierCoeff2_pairProduct, tbgSpinlessBloch_pairProduct,
      Matrix.diagonal_apply_eq]
    congr 2; funext r; rw [show ‖uG(Z, nkx, nky, k) (-r)‖ = ‖uG(Z, nkx, nky, -k) r‖ by
      simpa using (tbgBlochGrid_norm_neg Z nkx nky k (-r)).symm]
  simp_rw [htr, Finset.sum_sub_distrib]
  rw [Fintype.sum_equiv (Equiv.neg (KGrid nkx nky))
    (fun x ↦ fourierCoeff2 (fun r ↦ sqNormC(uG(Z, nkx, nky, -x) r)) G)
    (fun x ↦ fourierCoeff2 (fun r ↦ sqNormC(uG(Z, nkx, nky, x) r)) G) (fun _ ↦ rfl), sub_self]
/-- For any nonzero grid momentum `k₁ ≠ 0`, the off-diagonal spinless form factors
`a_G = Λ_0(k₁ + G)_{00}` and `b_G = Λ_0(k₁ + G)_{11}` cannot satisfy `α * b_G = a_G * β` for all
`G ∈ Γ*` unless `α = 0` and `β = 0`. -/
theorem tbgSpinlessBloch_formFactor_offdiag_kill [NeZero nkx] [NeZero nky]
    {k₁ : KGrid nkx nky} (hk₁ : k₁ ≠ 0) {α β : ℂ}
    (h : ∀ G : ℤ × ℤ,
      α * spFF(Z, nkx, nky) 0 (liftKGrid nkx nky k₁ + recipLift nkx nky G) 1 1 =
        spFF(Z, nkx, nky) 0 (liftKGrid nkx nky k₁ + recipLift nkx nky G) 0 0 * β) :
    α = 0 ∧ β = 0 := by
  let f : Torus2 → ℂ := fun r ↦ ⟪uG(Z, nkx, nky, 0) r, uG(Z, nkx, nky, k₁) r⟫_ℂ
  have hf_cont : Continuous f :=
    (uG(Z, nkx, nky, 0)).continuous.inner (uG(Z, nkx, nky, k₁)).continuous
  have hf_neg_cont : Continuous fun r : Torus2 ↦ starRingEnd ℂ (f (-r)) :=
    Complex.continuous_conj.comp (hf_cont.comp continuous_neg)
  have hF_eq : ∀ r : Torus2, α * starRingEnd ℂ (f (-r)) - β * f r = 0 := by
    let F : C(Torus2, ℂ) :=
      ⟨fun r ↦ α * starRingEnd ℂ (f (-r)) - β * f r,
        (continuous_const.mul hf_neg_cont).sub (continuous_const.mul hf_cont)⟩
    have hFC : ∀ G : ℤ × ℤ, fourierCoeff2 F G = 0 := by
      intro G
      let q' : ℤ × ℤ := liftKGrid nkx nky k₁ + recipLift nkx nky G
      have h0_lift : liftKGrid nkx nky (0 : KGrid nkx nky) = 0 := by
        simp [liftKGrid_def]
      have hto : toKGrid nkx nky (liftKGrid nkx nky 0 + q') = k₁ := by
        simp [q', h0_lift]
      have hrec : recipCoord nkx nky (liftKGrid nkx nky 0 + q') = G := by
        simp [q', h0_lift, recipCoord_add_recipLift]
      have ha : spFF(Z, nkx, nky) 0 q' 0 0 = fourierCoeff2 f G := by
        rw [formFactorGrid_eq_fourierCoeff2_pairProduct, hto, hrec]
        congr 1; funext r
        simp [tbgSpinlessBloch_u_zero, lowerSpinor_def, PiLp.inner_apply, Fin.sum_univ_four,
          Fin.sum_univ_two, f]
      have hb : spFF(Z, nkx, nky) 0 q' 1 1 =
          fourierCoeff2 (fun r ↦ starRingEnd ℂ (f (-r))) G := by
        rw [formFactorGrid_eq_fourierCoeff2_pairProduct, hto, hrec]
        congr 1; funext r
        simp [tbgSpinlessBloch_u_one, symQ_def, lowerSpinor_def, PiLp.inner_apply,
          Fin.sum_univ_four, Fin.sum_univ_two, f, mul_comm]
      have hi1 : Integrable (fun r ↦ α * starRingEnd ℂ (f (-r))) torus2Measure :=
        (continuous_const.mul hf_neg_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun r ↦ β * f r) torus2Measure :=
        (continuous_const.mul hf_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hF_sub : fourierCoeff2 F G =
          α * fourierCoeff2 (fun r ↦ starRingEnd ℂ (f (-r))) G - β * fourierCoeff2 f G := by
        change fourierCoeff2 ((fun r ↦ α * starRingEnd ℂ (f (-r))) - (fun r ↦ β * f r)) G = _
        rw [fourierCoeff2_sub hi1 hi2]
        change fourierCoeff2 (α • fun r ↦ starRingEnd ℂ (f (-r))) G -
            fourierCoeff2 (β • f) G = _
        rw [fourierCoeff2_smul, fourierCoeff2_smul]
      rw [hF_sub, ← ha, ← hb, h G, mul_comm β, sub_self]
    have hFz := eq_zero_of_forall_fourierCoeff2_eq_zero F hFC
    intro r; exact congrFun (congrArg DFunLike.coe hFz) r
  let κ := gridKappa nkx nky k₁
  let c₀ : ℝ := ‖toLp2 (tbgBlochUnnorm Z 0 0)‖⁻¹
  let c₁ : ℝ := ‖toLp2 (tbgBlochUnnorm Z κ.1 κ.2)‖⁻¹
  have hc₀ : 0 < c₀ := inv_pos.mpr (tbgBlochUnnorm_L2_norm_pos Z 0 0)
  have hc₁ : 0 < c₁ := inv_pos.mpr (tbgBlochUnnorm_L2_norm_pos Z κ.1 κ.2)
  have hf_coe (t₁ t₂ : ℝ) (ht : ¬∃ m n : ℤ, t₁ = m ∧ t₂ = n) :
      f τ₂(t₁, t₂) =
        ((c₀ * c₁ * ‖Z.u0 τ₂(t₁, t₂)‖ ^ 2 : ℝ) : ℂ) * tbgFactor κ.1 κ.2 t₁ t₂ := by
    have h0_kap : gridKappa nkx nky (0 : KGrid nkx nky) = (0, 0) := by
      simp [gridKappa_def]
    have hc₀_eq : ((‖toLp2 (tbgBlochUnnorm Z 0 0)‖ : ℂ)⁻¹) = (c₀ : ℂ) := by
      simp [c₀]
    have hc₁_eq : ((‖toLp2 (tbgBlochUnnorm Z κ.1 κ.2)‖ : ℂ)⁻¹) = (c₁ : ℂ) := by
      simp [c₁]
    have hu0 : uG(Z, nkx, nky, 0) τ₂(t₁, t₂) = (c₀ : ℂ) • Z.u0 τ₂(t₁, t₂) := by
      rw [tbgBlochGrid_def, h0_kap, tbgBloch_def]
      change ((‖toLp2 (tbgBlochUnnorm Z 0 0)‖ : ℂ)⁻¹) • tbgBlochUnnorm Z 0 0 τ₂(t₁, t₂) = _
      rw [hc₀_eq, tbgBlochUnnorm_coe_of_ne Z 0 0 ht, tbgFactor_zero_k ht, one_smul]
    have hu1 : uG(Z, nkx, nky, k₁) τ₂(t₁, t₂) =
        ((c₁ : ℂ) * tbgFactor κ.1 κ.2 t₁ t₂) • Z.u0 τ₂(t₁, t₂) := by
      rw [tbgBlochGrid_def, tbgBloch_def]
      change ((‖toLp2 (tbgBlochUnnorm Z κ.1 κ.2)‖ : ℂ)⁻¹) •
        tbgBlochUnnorm Z κ.1 κ.2 τ₂(t₁, t₂) = _
      rw [hc₁_eq, tbgBlochUnnorm_coe_of_ne Z κ.1 κ.2 ht, smul_smul]
    have hn : ⟪Z.u0 τ₂(t₁, t₂), Z.u0 τ₂(t₁, t₂)⟫_ℂ =
        ((‖Z.u0 τ₂(t₁, t₂)‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    simp only [f, hu0, hu1, inner_smul_left, inner_smul_right, hn, Complex.conj_ofReal,
      Complex.ofReal_mul]
    ring
  have hfac (t₁ t₂ : ℝ) (ht : ¬∃ m n : ℤ, t₁ = m ∧ t₂ = n) :
      α * starRingEnd ℂ (tbgFactor κ.1 κ.2 (-t₁) (-t₂)) = β * tbgFactor κ.1 κ.2 t₁ t₂ := by
    have ht_neg : ¬∃ m n : ℤ, -t₁ = m ∧ -t₂ = n := fun ⟨m, n, hm, hn⟩ ↦
      ht ⟨-m, -n, by push_cast; linarith, by push_cast; linarith⟩
    have hr_ne : τ₂(t₁, t₂) ≠ 0 := by rwa [ne_eq, torus2_coe_eq_zero_iff]
    have hu_ne : ‖Z.u0 τ₂(t₁, t₂)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr ((Z.u0_zero_iff τ₂(t₁, t₂)).not.mpr hr_ne)
    have hnorm_neg : ‖Z.u0 (-τ₂(t₁, t₂))‖ = ‖Z.u0 τ₂(t₁, t₂)‖ := Z.u0_norm_neg _
    have hs_ne : ((c₀ * c₁ * ‖Z.u0 τ₂(t₁, t₂)‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_ne_zero (mul_ne_zero hc₀.ne' hc₁.ne') (pow_ne_zero 2 hu_ne))
    have hF0 := sub_eq_zero.mp (hF_eq τ₂(t₁, t₂))
    have hfneg : f (-τ₂(t₁, t₂)) =
        ((c₀ * c₁ * ‖Z.u0 τ₂(t₁, t₂)‖ ^ 2 : ℝ) : ℂ) * tbgFactor κ.1 κ.2 (-t₁) (-t₂) := by
      have hcoe : (-τ₂(t₁, t₂) : Torus2) = τ₂(-t₁, -t₂) := by ext <;> simp
      rw [hcoe, hf_coe (-t₁) (-t₂) ht_neg, ← hcoe, hnorm_neg]
    rw [hfneg, hf_coe t₁ t₂ ht, map_mul, Complex.conj_ofReal] at hF0
    have hF1 : ((c₀ * c₁ * ‖Z.u0 τ₂(t₁, t₂)‖ ^ 2 : ℝ) : ℂ) *
        (α * starRingEnd ℂ (tbgFactor κ.1 κ.2 (-t₁) (-t₂))) =
        ((c₀ * c₁ * ‖Z.u0 τ₂(t₁, t₂)‖ ^ 2 : ℝ) : ℂ) * (β * tbgFactor κ.1 κ.2 t₁ t₂) := by
      linear_combination hF0
    exact mul_left_cancel₀ hs_ne hF1
  have htheta_ne : theta1 ζω(κ.1, κ.2) ≠ 0 := by
    intro h0
    obtain ⟨m, n, hm, hn⟩ := (theta1_real_eq_zero_iff κ.1 κ.2).mp h0
    dsimp only [κ] at hm hn
    rw [gridKappa_def] at hm hn
    have h1_lt : (k₁.1.val : ℝ) / nkx < 1 :=
      (div_lt_one (Nat.cast_pos.mpr (NeZero.pos nkx))).mpr (by exact_mod_cast ZMod.val_lt k₁.1)
    have h1_nn : 0 ≤ (k₁.1.val : ℝ) / nkx := by positivity
    have h2_lt : (k₁.2.val : ℝ) / nky < 1 :=
      (div_lt_one (Nat.cast_pos.mpr (NeZero.pos nky))).mpr (by exact_mod_cast ZMod.val_lt k₁.2)
    have h2_nn : 0 ≤ (k₁.2.val : ℝ) / nky := by positivity
    have hm0 : m = 0 := by
      have hgt : (-1 : ℝ) < m := by linarith
      have hle : (m : ℝ) ≤ 0 := by linarith
      have hgtz : (-1 : ℤ) < m := by exact_mod_cast hgt
      have hlez : m ≤ 0 := by exact_mod_cast hle
      omega
    have hn0 : n = 0 := by
      have hlt : (n : ℝ) < 1 := hn ▸ h1_lt
      have hle : (0 : ℝ) ≤ n := hn ▸ h1_nn
      have hltz : n < 1 := by exact_mod_cast hlt
      have hlez : 0 ≤ n := by exact_mod_cast hle
      omega
    have hk1_1 : k₁.1 = 0 := by
      rw [hn0, Int.cast_zero, div_eq_zero_iff] at hn
      rcases hn with hnum | hden
      · exact ZMod.val_injective nkx (by simp [show k₁.1.val = 0 by exact_mod_cast hnum])
      · exact absurd (by exact_mod_cast hden) (NeZero.ne nkx)
    have hk1_2 : k₁.2 = 0 := by
      rw [hm0, Int.cast_zero, neg_eq_zero, div_eq_zero_iff] at hm
      rcases hm with hnum | hden
      · exact ZMod.val_injective nky (by simp [show k₁.2.val = 0 by exact_mod_cast hnum])
      · exact absurd (by exact_mod_cast hden) (NeZero.ne nky)
    exact hk₁ (Prod.ext hk1_1 hk1_2)
  let C : ℂ := theta1 ζω(κ.1, κ.2) * (deriv theta1 0)⁻¹
  have hC : C ≠ 0 := mul_ne_zero htheta_ne (inv_ne_zero deriv_theta1_zero_ne_zero)
  have hcont (g : ℝ → ℂ) (hg : Continuous g) :
      Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (g 0)) :=
    hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hIoo_ev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [eventually_nhdsWithin_of_forall (fun _ hx ↦ hx),
      nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with ε h0 h1
    exact ⟨h0, h1⟩
  have hz1_pos : Filter.Tendsto (fun ε : ℝ ↦ (ε : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using hcont (fun ε : ℝ ↦ (ε : ℂ)) Complex.continuous_ofReal)
      (eventually_nhdsWithin_of_forall fun _ hε ↦ Complex.ofReal_ne_zero.mpr (ne_of_gt hε))
  have hz1_neg : Filter.Tendsto (fun ε : ℝ ↦ (-ε : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using hcont (fun ε : ℝ ↦ (-ε : ℂ)) (by fun_prop))
      (eventually_nhdsWithin_of_forall fun _ hε ↦
        neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (ne_of_gt hε)))
  have hz2_pos : Filter.Tendsto (fun ε : ℝ ↦ (ε : ℂ) * omega)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using hcont (fun ε : ℝ ↦ (ε : ℂ) * omega) (by fun_prop))
      (eventually_nhdsWithin_of_forall fun _ hε ↦
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hε)) omega_ne_zero)
  have hz2_neg : Filter.Tendsto (fun ε : ℝ ↦ (-ε : ℂ) * omega)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using hcont (fun ε : ℝ ↦ (-ε : ℂ) * omega) (by fun_prop))
      (eventually_nhdsWithin_of_forall fun _ hε ↦
        mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (ne_of_gt hε))) omega_ne_zero)
  have heq1 : -(α * starRingEnd ℂ C) = β * C := by
    have hR : Filter.Tendsto (fun ε : ℝ ↦ β * ((ε : ℂ) * tbgFactor κ.1 κ.2 ε 0))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (β * C)) := by
      have hth1 : Filter.Tendsto (fun ε : ℝ ↦ theta1 ((ε : ℂ) + ζω(κ.1, κ.2)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (theta1 ζω(κ.1, κ.2))) := by
        simpa using hcont (fun ε : ℝ ↦ theta1 ((ε : ℂ) + ζω(κ.1, κ.2)))
          (continuous_theta1.comp (by fun_prop))
      have hdiv1 := tendsto_id_div_theta1.comp hz1_pos
      refine (tendsto_const_nhds.mul (hth1.mul hdiv1)).congr' ?_
      filter_upwards [eventually_nhdsWithin_of_forall fun _ hx ↦ hx] with ε _
      simp only [Function.comp_apply, tbgFactor_def, Complex.ofReal_zero, zero_mul, mul_zero,
        Complex.exp_zero, one_mul, add_zero]
      ring
    have hL : Filter.Tendsto (fun ε : ℝ ↦ α * starRingEnd ℂ ((ε : ℂ) * tbgFactor κ.1 κ.2 (-ε) 0))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(α * starRingEnd ℂ C))) := by
      have hth1 : Filter.Tendsto (fun ε : ℝ ↦ theta1 ((-ε : ℂ) + ζω(κ.1, κ.2)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (theta1 ζω(κ.1, κ.2))) := by
        simpa using hcont (fun ε : ℝ ↦ theta1 ((-ε : ℂ) + ζω(κ.1, κ.2)))
          (continuous_theta1.comp (by fun_prop))
      have hdiv1 := tendsto_id_div_theta1.comp hz1_neg
      have hprod := (tendsto_const_nhds (x := α)).mul
        (Complex.continuous_conj.continuousAt.tendsto.comp ((hth1.mul hdiv1).neg))
      rw [show α * starRingEnd ℂ (-(theta1 ζω(κ.1, κ.2) * (deriv theta1 0)⁻¹)) =
          -(α * starRingEnd ℂ C) by simp [C]] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_nhdsWithin_of_forall fun _ hx ↦ hx] with ε _
      simp only [Function.comp_apply, tbgFactor_def, Complex.ofReal_zero, Complex.ofReal_neg,
        zero_mul, mul_zero, Complex.exp_zero, one_mul, add_zero]
      congr 2; ring
    refine tendsto_nhds_unique (hL.congr' ?_) hR
    filter_upwards [hIoo_ev] with ε ⟨h0, h1⟩
    have hnot : ¬∃ m n : ℤ, ε = m ∧ (0 : ℝ) = n := fun ⟨m, _, hm, _⟩ ↦ by
      have h0m : 0 < m := by exact_mod_cast (h0.trans_eq hm)
      have hm1 : m < 1 := by exact_mod_cast (hm.symm.trans_lt h1)
      omega
    have hEq := congrArg ((ε : ℂ) * ·) (hfac ε 0 hnot)
    simp only [neg_zero] at hEq
    calc α * starRingEnd ℂ ((ε : ℂ) * tbgFactor κ.1 κ.2 (-ε) 0)
        = (ε : ℂ) * (α * starRingEnd ℂ (tbgFactor κ.1 κ.2 (-ε) 0)) := by
          rw [map_mul, Complex.conj_ofReal]; ring
      _ = (ε : ℂ) * (β * tbgFactor κ.1 κ.2 ε 0) := hEq
      _ = β * ((ε : ℂ) * tbgFactor κ.1 κ.2 ε 0) := by ring
  have heq2 : -(α * starRingEnd ℂ C) * (starRingEnd ℂ omega)⁻¹ = β * (omega⁻¹ * C) := by
    have hR : Filter.Tendsto (fun ε : ℝ ↦ β * ((ε : ℂ) * tbgFactor κ.1 κ.2 0 ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (β * (omega⁻¹ * C))) := by
      have hexp : Filter.Tendsto
          (fun ε : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ζω(κ.1, κ.2) * (ε : ℂ)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        simpa using hcont
          (fun ε : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ζω(κ.1, κ.2) * (ε : ℂ)))
          (Complex.continuous_exp.comp (by fun_prop))
      have hth : Filter.Tendsto (fun ε : ℝ ↦ theta1 ((ε : ℂ) * omega + ζω(κ.1, κ.2)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (theta1 ζω(κ.1, κ.2))) := by
        simpa using hcont (fun ε : ℝ ↦ theta1 ((ε : ℂ) * omega + ζω(κ.1, κ.2)))
          (continuous_theta1.comp (by fun_prop))
      have hdiv := tendsto_id_div_theta1.comp hz2_pos
      have hlim := (tendsto_const_nhds (x := β)).mul
        ((tendsto_const_nhds (x := omega⁻¹)).mul (hexp.mul (hth.mul hdiv)))
      rw [show β * (omega⁻¹ * (1 * (theta1 ζω(κ.1, κ.2) * (deriv theta1 0)⁻¹))) =
          β * (omega⁻¹ * C) by simp [C]] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_nhdsWithin_of_forall fun _ hx ↦ hx] with ε hε
      have hεo : (ε : ℂ) * omega ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hε)) omega_ne_zero
      simp only [Function.comp_apply, tbgFactor_def, Complex.ofReal_zero, zero_add]
      rw [show (ε : ℂ) = omega⁻¹ * ((ε : ℂ) * omega) by
        rw [mul_comm (ε : ℂ) omega, ← mul_assoc, inv_mul_cancel₀ omega_ne_zero, one_mul]]
      field_simp [hεo, omega_ne_zero]
    have hL : Filter.Tendsto (fun ε : ℝ ↦ α * starRingEnd ℂ ((ε : ℂ) * tbgFactor κ.1 κ.2 0 (-ε)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(α * starRingEnd ℂ C) * (starRingEnd ℂ omega)⁻¹)) := by
      have hexp : Filter.Tendsto
          (fun ε : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ζω(κ.1, κ.2) * (-ε : ℂ)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        simpa using hcont
          (fun ε : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ζω(κ.1, κ.2) * (-ε : ℂ)))
          (Complex.continuous_exp.comp (by fun_prop))
      have hth : Filter.Tendsto (fun ε : ℝ ↦ theta1 ((-ε : ℂ) * omega + ζω(κ.1, κ.2)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (theta1 ζω(κ.1, κ.2))) := by
        simpa using hcont (fun ε : ℝ ↦ theta1 ((-ε : ℂ) * omega + ζω(κ.1, κ.2)))
          (continuous_theta1.comp (by fun_prop))
      have hdiv := tendsto_id_div_theta1.comp hz2_neg
      have hlim := (tendsto_const_nhds (x := α)).mul
        (Complex.continuous_conj.continuousAt.tendsto.comp
          ((tendsto_const_nhds (x := -omega⁻¹)).mul (hexp.mul (hth.mul hdiv))))
      rw [show α * starRingEnd ℂ (-omega⁻¹ * (1 * (theta1 ζω(κ.1, κ.2) * (deriv theta1 0)⁻¹))) =
          -(α * starRingEnd ℂ C) * (starRingEnd ℂ omega)⁻¹ by simp [C]; ring] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_nhdsWithin_of_forall fun _ hx ↦ hx] with ε hε
      have hεo : (-ε : ℂ) * omega ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (ne_of_gt hε))) omega_ne_zero
      simp only [Function.comp_apply, tbgFactor_def, Complex.ofReal_zero, Complex.ofReal_neg,
        zero_add]
      congr 2
      rw [show (ε : ℂ) = -omega⁻¹ * ((-ε : ℂ) * omega) by
        rw [mul_comm (-ε : ℂ) omega, ← mul_assoc, neg_mul, inv_mul_cancel₀ omega_ne_zero]; ring]
      field_simp [hεo, omega_ne_zero]
    refine tendsto_nhds_unique (hL.congr' ?_) hR
    filter_upwards [hIoo_ev] with ε ⟨h0, h1⟩
    have hnot : ¬∃ m n : ℤ, (0 : ℝ) = m ∧ ε = n := fun ⟨_, n, _, hn⟩ ↦ by
      have h0n : 0 < n := by exact_mod_cast (h0.trans_eq hn)
      have hn1 : n < 1 := by exact_mod_cast (hn.symm.trans_lt h1)
      omega
    have hEq := congrArg ((ε : ℂ) * ·) (hfac 0 ε hnot)
    simp only [neg_zero] at hEq
    calc α * starRingEnd ℂ ((ε : ℂ) * tbgFactor κ.1 κ.2 0 (-ε))
        = (ε : ℂ) * (α * starRingEnd ℂ (tbgFactor κ.1 κ.2 0 (-ε))) := by
          rw [map_mul, Complex.conj_ofReal]; ring
      _ = (ε : ℂ) * (β * tbgFactor κ.1 κ.2 0 ε) := hEq
      _ = β * ((ε : ℂ) * tbgFactor κ.1 κ.2 0 ε) := by ring
  rw [heq1] at heq2
  have hβC : β * C = 0 := by
    by_contra hnz
    have hinv : (starRingEnd ℂ omega)⁻¹ = omega⁻¹ :=
      mul_left_cancel₀ hnz (heq2.trans (by ring))
    have hconj : starRingEnd ℂ omega = omega := inv_injective hinv
    have him := congrArg Complex.im hconj
    rw [Complex.conj_im, omega_im] at him
    have hsq : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    exact hsq (by linarith)
  have hβ : β = 0 := (mul_eq_zero.mp hβC).resolve_right hC
  rw [hβ, zero_mul, neg_eq_zero, mul_eq_zero] at heq1
  exact ⟨heq1.resolve_right (star_ne_zero.mpr hC), hβ⟩

/-- Valleyful chiral TBG-2 `ContinuousBlochSystem` (`M = 2`, `d = 8`). -/
noncomputable def tbgValleyBloch : ContinuousBlochSystem 2 nkx nky 8 :=
  tbgBlockBloch 2 8 Z nkx nky Fin.val Fin.val_injective (by omega) ![true, false, false, true]
/-- Real-space diagonal pair-product matrix `ρ^V_{k, k}(r)` for valleyful chiral TBG-2. -/
theorem tbgValleyBloch_pairProduct (k : KGrid nkx nky) (r : Torus2) :
    (tbgValleyBloch Z nkx nky).pairProduct k k r = Matrix.diagonal
      ![sqNormC(uG(Z, nkx, nky, k) r), sqNormC(uG(Z, nkx, nky, k) (-r)),
        sqNormC(uG(Z, nkx, nky, k) (-r)), sqNormC(uG(Z, nkx, nky, k) r)] := by
  rw [tbgValleyBloch, tbgBlockBloch_pairProduct]; congr 1; ext m; fin_cases m <;> rfl
/-- Exact form-factor identity `Λ^V_k(q') = diag(a, b, b, a)` for valleyful TBG-2. -/
theorem tbgValleyBloch_formFactor_eq [NeZero nkx] [NeZero nky] (k : KGrid nkx nky) (q' : ℤ × ℤ) :
    (tbgValleyBloch Z nkx nky).toFlatBandSystem.formFactorGrid k q' = Matrix.diagonal
      ![spFF(Z, nkx, nky) k q' 0 0, spFF(Z, nkx, nky) k q' 1 1,
        spFF(Z, nkx, nky) k q' 1 1, spFF(Z, nkx, nky) k q' 0 0] := by
  rw [tbgValleyBloch, tbgBlockBloch_formFactor_eq]; congr 1; ext m; fin_cases m <;> rfl
/-- Valley-plus-spin chiral TBG-2 `ContinuousBlochSystem` (`M = 4`, `d = 16`). -/
noncomputable def tbgValleySpinBloch : ContinuousBlochSystem 4 nkx nky 16 :=
  tbgBlockBloch 4 16 Z nkx nky Fin.val Fin.val_injective (by omega)
    ![true, false, false, true, true, false, false, true]
/-- Real-space diagonal pair-product matrix `ρ^{V+S}_{k, k}(r)` for valley+spin chiral TBG-2. -/
theorem tbgValleySpinBloch_pairProduct (k : KGrid nkx nky) (r : Torus2) :
    (tbgValleySpinBloch Z nkx nky).pairProduct k k r = Matrix.diagonal
      ![sqNormC(uG(Z, nkx, nky, k) r), sqNormC(uG(Z, nkx, nky, k) (-r)),
        sqNormC(uG(Z, nkx, nky, k) (-r)), sqNormC(uG(Z, nkx, nky, k) r),
        sqNormC(uG(Z, nkx, nky, k) r), sqNormC(uG(Z, nkx, nky, k) (-r)),
        sqNormC(uG(Z, nkx, nky, k) (-r)), sqNormC(uG(Z, nkx, nky, k) r)] := by
  rw [tbgValleySpinBloch, tbgBlockBloch_pairProduct]; congr 1; ext m; fin_cases m <;> rfl
/-- Exact form-factor identity `Λ^{V+S}_k(q') = diag(a, b, b, a, a, b, b, a)` for valley+spin. -/
theorem tbgValleySpinBloch_formFactor_eq [NeZero nkx] [NeZero nky] (k : KGrid nkx nky)
    (q' : ℤ × ℤ) : (tbgValleySpinBloch Z nkx nky).toFlatBandSystem.formFactorGrid k q' =
      Matrix.diagonal ![spFF(Z, nkx, nky) k q' 0 0, spFF(Z, nkx, nky) k q' 1 1,
        spFF(Z, nkx, nky) k q' 1 1, spFF(Z, nkx, nky) k q' 0 0,
        spFF(Z, nkx, nky) k q' 0 0, spFF(Z, nkx, nky) k q' 1 1,
        spFF(Z, nkx, nky) k q' 1 1, spFF(Z, nkx, nky) k q' 0 0] := by
  rw [tbgValleySpinBloch, tbgBlockBloch_formFactor_eq]; congr 1; ext m; fin_cases m <;> rfl

end TBGModels

private lemma flatBandProj_apply_eq_sum {M nkx nky : ℕ} {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] (S : FlatBandSystem M nkx nky ℋ)
    (q : KGrid nkx nky) (x : ℋ) : S.flatBandProj q x = ∑ j : Fin (2 * M),
      ⟪S.bloch j (liftKGrid nkx nky q), x⟫_ℂ • S.bloch j (liftKGrid nkx nky q) := by
  let v : Fin (2 * M) → ℋ := fun j ↦ S.bloch j (liftKGrid nkx nky q)
  have hv : Orthonormal ℂ v := S.bloch_orthonormal (liftKGrid nkx nky q)
  have hsub : (∑ j : Fin (2 * M), ⟪v j, x⟫_ℂ • v j) ∈ S.flatBandSubspace q := by
    rw [S.flatBandSubspace_def]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  rw [S.flatBandProj_def]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hsub fun w hw ↦ ?_
  rw [S.flatBandSubspace_def] at hw
  have hmem : w ∈ Submodule.span ℂ {u : ℋ | ⟪x - ∑ j, ⟪v j, x⟫_ℂ • v j, u⟫_ℂ = 0} := by
    refine Submodule.span_mono ?_ hw; rintro _ ⟨i, rfl⟩; dsimp only [v] at hv ⊢
    rw [Set.mem_ofPred_eq, inner_sub_left, sum_inner]
    simp_rw [inner_smul_left, orthonormal_iff_ite.mp hv]; simp [inner_conj_symm]
  exact Submodule.span_induction (fun _ hu ↦ hu) (inner_zero_right _)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [inner_add_right, h₁, h₂, add_zero])
    (fun _ _ _ hu ↦ by rw [inner_smul_right, hu, mul_zero]) hmem
private lemma norm_flatBandProj_sub_le {M nkx nky d : ℕ} [NeZero nkx] [NeZero nky]
    (C : ContinuousBlochSystem M nkx nky d) (q₁ q₂ : KGrid nkx nky) :
    ‖C.toFlatBandSystem.flatBandProj q₁ - C.toFlatBandSystem.flatBandProj q₂‖ ≤
      2 * ∑ j : Fin (2 * M), ‖toLp2 (C.u j q₁) - toLp2 (C.u j q₂)‖ := by
  let S := C.toFlatBandSystem; let p₁ := liftKGrid nkx nky q₁; let p₂ := liftKGrid nkx nky q₂
  let v : Fin (2 * M) → BlochSpace d := fun j ↦ S.bloch j p₁
  let w : Fin (2 * M) → BlochSpace d := fun j ↦ S.bloch j p₂
  have hv : Orthonormal ℂ v := S.bloch_orthonormal p₁
  have hw : Orthonormal ℂ w := S.bloch_orthonormal p₂
  have hvw (j : Fin (2 * M)) : ‖v j - w j‖ = ‖toLp2 (C.u j q₁) - toLp2 (C.u j q₂)‖ := by
    dsimp only [v, w, S, p₁, p₂]
    rw [C.toFlatBandSystem_bloch_liftKGrid, C.toFlatBandSystem_bloch_liftKGrid]
  simp_rw [← hvw]; refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) fun x ↦ ?_
  rw [sub_apply, flatBandProj_apply_eq_sum, flatBandProj_apply_eq_sum, ← Finset.sum_sub_distrib]
  calc ‖∑ j : Fin (2 * M), (⟪v j, x⟫_ℂ • v j - ⟪w j, x⟫_ℂ • w j)‖
      ≤ ∑ j : Fin (2 * M), ‖⟪v j, x⟫_ℂ • v j - ⟪w j, x⟫_ℂ • w j‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin (2 * M), 2 * ‖v j - w j‖ * ‖x‖ := Finset.sum_le_sum fun j _ ↦ by
        have hsplit : ⟪v j, x⟫_ℂ • v j - ⟪w j, x⟫_ℂ • w j =
            ⟪v j - w j, x⟫_ℂ • v j + ⟪w j, x⟫_ℂ • (v j - w j) := by
          rw [inner_sub_left, sub_smul, smul_sub]; abel
        have h1 : ‖⟪v j - w j, x⟫_ℂ • v j‖ ≤ ‖v j - w j‖ * ‖x‖ := by
          rw [norm_smul, hv.1 j, mul_one]; exact norm_inner_le_norm (𝕜 := ℂ) _ _
        have h2 : ‖⟪w j, x⟫_ℂ • (v j - w j)‖ ≤ ‖x‖ * ‖v j - w j‖ := by
          rw [norm_smul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          simpa [hw.1 j] using norm_inner_le_norm (𝕜 := ℂ) (w j) x
        rw [hsplit]; linarith [norm_add_le (⟪v j - w j, x⟫_ℂ • v j) (⟪w j, x⟫_ℂ • (v j - w j))]
    _ = (2 * ∑ j : Fin (2 * M), ‖v j - w j‖) * ‖x‖ := by rw [Finset.mul_sum, Finset.sum_mul]
private lemma norm_block_band_sub {d idx : ℕ} (hidx : 2 * idx + 1 < d) (b : Bool) (f g : CSpinor) :
    ‖toLp2 (placeSpinorBlock d idx (if b then f else conjNegSpinor f)) -
      toLp2 (placeSpinorBlock d idx (if b then g else conjNegSpinor g))‖ = ‖toLp2 f - toLp2 g‖ := by
  have hsub (p q : CSpinor) :
      placeSpinorBlock d idx p - placeSpinorBlock d idx q = placeSpinorBlock d idx (p - q) := by
    ext r i; simp [placeSpinorBlock]; split_ifs <;> simp
  rw [← map_sub, hsub, norm_toLp_placeSpinorBlock hidx, map_sub]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]; rw [← map_sub, ← map_sub]
  refine norm_toLp_of_pointwise_norm_neg (f - g) (conjNegSpinor f - conjNegSpinor g) fun r ↦ ?_
  rw [show (conjNegSpinor f - conjNegSpinor g) r = conjNegSpinor (f - g) r by
    ext i; fin_cases i <;> simp [conjNegSpinor], norm_conjNegSpinor]

/-- **Grid connectivity (`GridAssumption`) for fine grids**: for every `Z : TBG2ZeroMode`, there
exists `N₀ ≥ 1` such that for all `nkx, nky ≥ N₀`, the spinless, valleyful, and valley+spin chiral
TBG-2 systems all satisfy `GridAssumption`. -/
theorem exists_gridAssumption_tbg (Z : TBG2ZeroMode) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (nkx nky : ℕ) [NeZero nkx] [NeZero nky], N₀ ≤ nkx → N₀ ≤ nky →
      (tbgSpinlessBloch Z nkx nky).toFlatBandSystem.GridAssumption ∧
      (tbgValleyBloch Z nkx nky).toFlatBandSystem.GridAssumption ∧
      (tbgValleySpinBloch Z nkx nky).toFlatBandSystem.GridAssumption := by
  let box : Set (ℝ × ℝ) := Set.Icc (-1) 0 ×ˢ Set.Icc 0 1
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (continuous_toLp_tbgBloch Z).continuousOn) (1 / 17 : ℝ) (by norm_num)
  obtain ⟨N₀', hN₀'⟩ := exists_nat_one_div_lt hδ
  refine ⟨N₀' + 1, Nat.le_add_left 1 N₀', fun nkx nky _ _ hnkx hnky ↦ ?_⟩
  have hstep_x : (1 : ℝ) / nkx < δ :=
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hnkx)).trans_lt hN₀'
  have hstep_y : (1 : ℝ) / nky < δ :=
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hnky)).trans_lt hN₀'
  have hmem (k : KGrid nkx nky) : gridKappa nkx nky k ∈ box :=
    ⟨⟨neg_le_neg (div_le_one_of_le₀ (Nat.cast_le.mpr (ZMod.val_lt k.2).le) (Nat.cast_nonneg _)),
      neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))⟩,
     ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_one_of_le₀ (Nat.cast_le.mpr (ZMod.val_lt k.1).le) (Nat.cast_nonneg _)⟩⟩
  have hclose {M d : ℕ} (hM : (M : ℝ) ≤ 4) (blk : Fin (2 * M) → ℕ)
      (hblk : Function.Injective blk) (hbd : ∀ m, 2 * blk m + 1 < d) (sign : Fin (2 * M) → Bool)
      {q₁ q₂ : KGrid nkx nky} (hd : dist (gridKappa nkx nky q₁) (gridKappa nkx nky q₂) < δ) :
      ‖(tbgBlockBloch M d Z nkx nky blk hblk hbd sign).toFlatBandSystem.flatBandProj q₁ -
        (tbgBlockBloch M d Z nkx nky blk hblk hbd sign).toFlatBandSystem.flatBandProj q₂‖ < 1 := by
    let B := tbgBlockBloch M d Z nkx nky blk hblk hbd sign
    have hu_lt : ‖toLp2 uG(Z, nkx, nky, q₁) - toLp2 uG(Z, nkx, nky, q₂)‖ < 1 / 17 :=
      by simpa [dist_eq_norm, tbgBlochGrid_def] using hdist _ (hmem q₁) _ (hmem q₂) hd
    have hle := norm_flatBandProj_sub_le B q₁ q₂
    have hsum : ∑ j : Fin (2 * M), ‖toLp2 (B.u j q₁) - toLp2 (B.u j q₂)‖ ≤
        (2 * (M : ℝ)) * (1 / 17 : ℝ) := by
      refine (Finset.sum_le_sum (g := fun _ ↦ (1 / 17 : ℝ)) fun j _ ↦ ?_).trans_eq (by simp)
      dsimp only [B, tbgBlockBloch]; rw [norm_block_band_sub (hbd j) (sign j)]; exact hu_lt.le
    linarith
  let Conn (k₁ k₂ : KGrid nkx nky) : Prop := ∃ (L : ℕ) (p : Fin (L + 1) → KGrid nkx nky),
    p 0 = k₁ ∧ p (Fin.last L) = k₂ ∧
      ∀ i : Fin L, dist (gridKappa nkx nky (p i.succ)) (gridKappa nkx nky (p i.castSucc)) < δ
  have conn_symm {k₁ k₂ : KGrid nkx nky} : Conn k₁ k₂ → Conn k₂ k₁ := by
    rintro ⟨L, p, h0, hL, hs⟩
    refine ⟨L, fun j ↦ p ⟨L - j.val, by omega⟩, by simpa [Fin.last] using hL, ?_, fun i ↦ ?_⟩
    · dsimp only; rw [show (⟨L - (Fin.last L).val, by omega⟩ : Fin (L + 1)) = 0 by ext; simp, h0]
    · let i' : Fin L := ⟨L - 1 - i.val, by omega⟩
      have h1 : (⟨L - i.succ.val, by omega⟩ : Fin (L + 1)) = i'.castSucc := by ext; simp [i']; omega
      have h2 : (⟨L - i.castSucc.val, by omega⟩ : Fin (L + 1)) = i'.succ := by ext; simp [i']; omega
      dsimp only; rw [h1, h2, dist_comm]; exact hs i'
  have conn_cons {k₁ k₂ k₃ : KGrid nkx nky}
      (hd : dist (gridKappa nkx nky k₂) (gridKappa nkx nky k₁) < δ) : Conn k₂ k₃ → Conn k₁ k₃ := by
    rintro ⟨L, p, h0, hL, hs⟩
    let q : Fin (L + 2) → KGrid nkx nky := fun j ↦
      if hj : j.val = 0 then k₁ else p ⟨j.val - 1, by omega⟩
    refine ⟨L + 1, q, by simp [q], ?_, fun i ↦ ?_⟩
    · simp only [q, Fin.val_last, Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]; exact hL
    · by_cases hi : i.val = 0
      · have hcs : q i.castSucc = k₁ := by simp only [q, Fin.val_castSucc, hi, ↓reduceDIte]
        have hs0 : q i.succ = k₂ := by
          simp only [q, Fin.val_succ, hi, zero_add, one_ne_zero, ↓reduceDIte]; exact h0
        rw [hs0, hcs]; exact hd
      · let i' : Fin L := ⟨i.val - 1, by omega⟩
        have hcs : q i.castSucc = p i'.castSucc := by
          simp only [q, Fin.val_castSucc, hi, ↓reduceDIte]; rfl
        have hss : q i.succ = p i'.succ := by
          simp only [q, Fin.val_succ, Nat.add_one_ne_zero, ↓reduceDIte]
          congr 1; ext; simp [i']; omega
        rw [hss, hcs]; exact hs i'
  have step_dist {n : ℕ} [NeZero n] {m : ℕ} (hm : m + 1 < n) :
      dist (((m : ZMod n).val : ℝ) / n) ((((m + 1 : ℕ) : ZMod n).val : ℝ) / n) = (1 : ℝ) / n := by
    rw [Real.dist_eq, ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt hm, ← sub_div,
      abs_div, show (m : ℝ) - ((m + 1 : ℕ) : ℝ) = -1 by push_cast; ring, abs_neg, abs_one,
      abs_of_pos (Nat.cast_pos.mpr (NeZero.pos n))]
  have prep_x (m : ℕ) (hm : m < nkx) {y : ZMod nky} {z : KGrid nkx nky} (h0 : Conn (0, y) z) :
      Conn ((m : ZMod nkx), y) z := by
    induction m with
    | zero => simpa using h0
    | succ m ih =>
      refine conn_cons ?_ (ih (by omega))
      rw [gridKappa_def, gridKappa_def, Prod.dist_eq, dist_self, max_eq_right dist_nonneg,
        step_dist hm]; exact hstep_x
  have prep_y (m : ℕ) (hm : m < nky) {z : KGrid nkx nky} (h0 : Conn (0, 0) z) :
      Conn (0, (m : ZMod nky)) z := by
    induction m with
    | zero => simpa using h0
    | succ m ih =>
      refine conn_cons ?_ (ih (by omega))
      rw [gridKappa_def, gridKappa_def, Prod.dist_eq, dist_self, max_eq_left dist_nonneg,
        dist_neg_neg, step_dist hm]; exact hstep_y
  have prep_xy (k z : KGrid nkx nky) (h0 : Conn (0, 0) z) : Conn k z := by
    rw [← Prod.eta k, ← ZMod.natCast_zmod_val k.1, ← ZMod.natCast_zmod_val k.2]
    exact prep_x k.1.val (ZMod.val_lt k.1) (prep_y k.2.val (ZMod.val_lt k.2) h0)
  have hpath (k k' : KGrid nkx nky) : Conn k k' :=
    prep_xy k k' (conn_symm (prep_xy k' (0, 0) ⟨0, fun _ ↦ (0, 0), rfl, rfl, Fin.elim0⟩))
  have hgrid {M d : ℕ} (hM : (M : ℝ) ≤ 4) (blk : Fin (2 * M) → ℕ)
      (hblk : Function.Injective blk) (hbd : ∀ m, 2 * blk m + 1 < d) (sign : Fin (2 * M) → Bool) :
      (tbgBlockBloch M d Z nkx nky blk hblk hbd sign).toFlatBandSystem.GridAssumption :=
    (FlatBandSystem.gridAssumption_iff _).mpr fun k k' ↦
      let ⟨L, p, h0, hL, hd⟩ := hpath k k'
      ⟨L, p, h0, hL, fun i ↦ hclose hM blk hblk hbd sign (hd i)⟩
  exact ⟨hgrid (by norm_num) _ _ _ _, hgrid (by norm_num) _ _ _ _, hgrid (by norm_num) _ _ _ _⟩

private lemma summable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Summable fun q' : ℤ × ℤ ↦ Real.exp (-c * ((|q'.1| : ℝ) + (|q'.2| : ℝ))) := by
  have h1D : Summable fun n : ℤ ↦ Real.exp (-c * (|n| : ℝ)) := by
    have hgeom : Summable fun k : ℕ ↦ (Real.exp (-c)) ^ k :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
    have hfun : (fun n : ℤ ↦ Real.exp (-c * (|n| : ℝ))) =
        fun n : ℤ ↦ (Real.exp (-c)) ^ n.natAbs := by
      ext n
      rw [← Real.exp_nat_mul]
      congr 1
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      ring
    rw [hfun, summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa using hgeom, by simpa using hgeom⟩
  refine (Summable.mul_of_nonneg h1D h1D (fun _ ↦ (Real.exp_pos _).le)
    (fun _ ↦ (Real.exp_pos _).le)).congr fun q' ↦ ?_
  rw [← Real.exp_add]; congr 1; ring

private lemma norm_kCoord_sq (a b : ℝ) :
    ‖kCoord a b‖ ^ 2 = 3 * (a ^ 2 - a * b + b ^ 2) := by
  rw [kCoord_def, norm_mul, mul_pow]
  have hpref : ‖(Real.sqrt 3 : ℂ) * omega‖ ^ 2 = 3 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 3), norm_omega,
      mul_one, Real.sq_sqrt (by norm_num)]
  have hlat : ‖(a : ℂ) + (b : ℂ) * omega‖ ^ 2 = a ^ 2 - a * b + b ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, omega_re, omega_im, zero_mul, sub_zero, add_zero]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  rw [hpref, hlat]

section CoulombWitness
variable {M nkx nky : ℕ} [NeZero nkx] [NeZero nky] {ℋ : Type*} [NormedAddCommGroup ℋ]
  [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] (S : FlatBandSystem M nkx nky ℋ)

/-- Explicit positive radially symmetric Gaussian `CoulombPotential` with `|Ω| = 1` and
`V̂(q') = exp(-‖k(q')‖²)` on the physical 2D momentum `k(q') = (q'₁/nkx) g₁ + (q'₂/nky) g₂`. -/
noncomputable def exampleCoulombPotential : CoulombPotential S where
  omegaArea := 1
  omegaArea_pos := zero_lt_one
  hatV q' := Real.exp (-‖kCoord (-((q'.2 : ℝ) / nky)) ((q'.1 : ℝ) / nkx)‖ ^ 2)
  hatV_pos _ := Real.exp_pos _
  hatV_even q' := by
    have hk : kCoord (-(((-q').2 : ℝ) / nky)) (((-q').1 : ℝ) / nkx) =
        -kCoord (-((q'.2 : ℝ) / nky)) ((q'.1 : ℝ) / nkx) := by
      simp only [kCoord_def, Prod.snd_neg, Prod.fst_neg, Int.cast_neg, neg_div, neg_neg]
      push_cast; ring
    rw [hk, norm_neg]
  summable_weighted_normSq := by
    let N : ℝ := max (nkx : ℝ) (nky : ℝ)
    have hN_pos : 0 < N := lt_max_of_lt_left (Nat.cast_pos.mpr (NeZero.pos nkx))
    let c : ℝ := 3 / (2 * N ^ 2)
    have hc : 0 < c := by positivity
    let C : ℝ := (Fintype.card (ModeIndex M nkx nky) : ℝ) ^ 2
    refine Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (Real.exp_pos _).le
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _))
      (fun q' ↦ ?_)
      ((summable_exp_neg_mul_abs hc).mul_right C)
    have hbd_sum : (∑ a : ModeIndex M nkx nky, ∑ b : ModeIndex M nkx nky,
        Complex.normSq (shiftedFormFactor S q' a b)) ≤ C := by
      have hentry (a b : ModeIndex M nkx nky) :
          Complex.normSq (shiftedFormFactor S q' a b) ≤ 1 := by
        rw [Complex.normSq_eq_norm_sq, shiftedFormFactor_apply]; split_ifs
        · rw [FlatBandSystem.formFactorGrid_def, FlatBandSystem.formFactor_apply]
          have hle : ‖⟪S.bloch a.band (liftKGrid nkx nky a.mom),
              S.bloch b.band (liftKGrid nkx nky a.mom + q')⟫_ℂ‖ ≤ 1 :=
            (norm_inner_le_norm _ _).trans_eq <| by
              rw [(S.bloch_orthonormal _).1 a.band, (S.bloch_orthonormal _).1 b.band, one_mul]
          nlinarith [norm_nonneg ⟪S.bloch a.band (liftKGrid nkx nky a.mom),
            S.bloch b.band (liftKGrid nkx nky a.mom + q')⟫_ℂ]
        · simp
      exact (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hentry a b).trans_eq
        (by simp [C, sq])
    have habs_le_sq (m : ℤ) : (|m| : ℝ) ≤ (m : ℝ) ^ 2 := by
      rw [← Int.cast_abs]
      exact_mod_cast (by
        by_cases hm : m = 0
        · simp [hm]
        · have h1 : 1 ≤ |m| := Int.one_le_abs hm
          nlinarith [sq_abs m] : |m| ≤ m ^ 2)
    have hnx_le : (nkx : ℝ) ^ 2 ≤ N ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_left _ _) 2
    have hny_le : (nky : ℝ) ^ 2 ≤ N ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right _ _) 2
    have hnx_pos : (0 : ℝ) < (nkx : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (NeZero.pos nkx)) 2
    have hny_pos : (0 : ℝ) < (nky : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (NeZero.pos nky)) 2
    have hq1 : c * (|q'.1| : ℝ) ≤ (3 / 2 : ℝ) * ((q'.1 : ℝ) / nkx) ^ 2 := by
      rw [div_pow, show c * (|q'.1| : ℝ) = (3 / 2 : ℝ) * ((|q'.1| : ℝ) / N ^ 2) by dsimp [c]; ring]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact (div_le_div_of_nonneg_right (habs_le_sq q'.1) (sq_nonneg N)).trans
        (div_le_div_of_nonneg_left (sq_nonneg (q'.1 : ℝ)) hnx_pos hnx_le)
    have hq2 : c * (|q'.2| : ℝ) ≤ (3 / 2 : ℝ) * (-((q'.2 : ℝ) / nky)) ^ 2 := by
      rw [neg_sq, div_pow,
        show c * (|q'.2| : ℝ) = (3 / 2 : ℝ) * ((|q'.2| : ℝ) / N ^ 2) by dsimp [c]; ring]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact (div_le_div_of_nonneg_right (habs_le_sq q'.2) (sq_nonneg N)).trans
        (div_le_div_of_nonneg_left (sq_nonneg (q'.2 : ℝ)) hny_pos hny_le)
    have hquad : (3 / 2 : ℝ) * ((-((q'.2 : ℝ) / nky)) ^ 2 + ((q'.1 : ℝ) / nkx) ^ 2) ≤
        ‖kCoord (-((q'.2 : ℝ) / nky)) ((q'.1 : ℝ) / nkx)‖ ^ 2 := by
      rw [norm_kCoord_sq]
      nlinarith [sq_nonneg (-((q'.2 : ℝ) / nky) - (q'.1 : ℝ) / nkx)]
    have hexp_le : Real.exp (-‖kCoord (-((q'.2 : ℝ) / nky)) ((q'.1 : ℝ) / nkx)‖ ^ 2) ≤
        Real.exp (-c * ((|q'.1| : ℝ) + (|q'.2| : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left hbd_sum (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right hexp_le (by positivity))

@[simp] lemma exampleCoulombPotential_omegaArea :
    (exampleCoulombPotential S).omegaArea = 1 := by rfl

@[simp] lemma exampleCoulombPotential_hatV (q' : ℤ × ℤ) :
    (exampleCoulombPotential S).hatV q' =
      Real.exp (-‖kCoord (-((q'.2 : ℝ) / nky)) ((q'.1 : ℝ) / nkx)‖ ^ 2) := by rfl

/-- Radial symmetry of `exampleCoulombPotential` on physical 2D momentum vectors. -/
lemma exampleCoulombPotential_radial {p q : ℤ × ℤ}
    (h : ‖kCoord (-((p.2 : ℝ) / nky)) ((p.1 : ℝ) / nkx)‖ =
      ‖kCoord (-((q.2 : ℝ) / nky)) ((q.1 : ℝ) / nkx)‖) :
    (exampleCoulombPotential S).hatV p = (exampleCoulombPotential S).hatV q := by
  simp [exampleCoulombPotential_hatV, h]

end CoulombWitness

end Papers.arxiv_2403_19890
