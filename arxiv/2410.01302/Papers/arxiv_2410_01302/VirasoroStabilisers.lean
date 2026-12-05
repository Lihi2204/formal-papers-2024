module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Blau, Donald R. Youmans,
   "$\mathrm{SL}(2,\mathbb{R})$ Gauge Theory, Hyperbolic Geometry and Virasoro Coadjoint
   Orbits", arXiv:2410.01302 (v1), https://arxiv.org/abs/2410.01302. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2410_01302.HillAngleLift
public import Papers.arxiv_2410_01302.VirasoroExoticOrbits

import Mathlib.Algebra.Group.Conj
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Virasoro Coadjoint Stabiliser Groups and Covering Groups $\mathrm{PSL}^{(n)}(2,\mathbb{R})$

Formalization of §2.6, §4.2–4.5, and Appendix A.7 (Table 1 col. 4 & Table A.1 col. 5,
`main.tex` lines 1464–1554 and 5194–5421) of Blau and Youmans (`arXiv:2410.01302v1`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Circle diffeomorphism group and stabilisers**: `CircleDiff`, `circleDiffProj`,
  `circleDiffProj_surjective`, `mem_ker_circleDiffProj_iff`, `virasoroStabCircle`,
  `mem_virasoroStabCircle_iff`, `coadjointOrbit_equiv_circleDiff_quotient`,
  `virasoroStabCircle_equiv_of_mem_coadjointOrbit`.
- **Universal and $n$-fold covers of $\mathrm{PSL}(2,\mathbb{R})$**: `UniversalPSL2R`,
  `universalPSL2RToSL`, `universalPSL2RProj`, `universalPSL2RProj_surjective`,
  `mem_ker_universalPSL2RProj_iff`, `pslCoverDeck`, `PSLCover`, `pslCoverProj`,
  `pslCoverProj_surjective`, `pslCoverProj_ker_equiv`, `pslCoverOneEquivPSL`,
  `pslCoverTwoEquivSL`.
- **Hill-basis stabiliser and $\mathrm{SL}(2,\mathbb{R})$ centralizer criteria**:
  `mem_virasoroStab_iff_exists_sl2`, `commute_monodromyMatrix_of_coadjointPullbackBasis_eq`,
  `exists_rotation_of_commute_ellipticModel`, `exists_diag_exp_of_commute_hyperbolicModel`,
  `exists_parabolicLowerModel_of_commute_parabolicLowerModel`.
- **Explicit stabiliser isomorphisms (Table 1 & Table A.1)**:
  `virasoroStabCircle_deg_equiv`, `virasoroStabCircle_deg_one_equiv`,
  `virasoroStabCircle_ell_equiv`, `virasoroStabCircle_hypStd_equiv`,
  `virasoroStabCircle_parStd_equiv`, `virasoroStabCircle_exoticHyp_equiv`,
  `virasoroStabCircle_exoticPar_equiv`.
-/

public section

namespace Papers.arxiv_2410_01302

open Filter Function Matrix Set
open Matrix.SpecialLinearGroup (ellipticModel hyperbolicModel parabolicLowerModel
  ellipticModel_apply_zero_zero ellipticModel_apply_zero_one
  ellipticModel_apply_one_zero ellipticModel_apply_one_one
  hyperbolicModel_apply_zero_zero hyperbolicModel_apply_zero_one
  hyperbolicModel_apply_one_zero hyperbolicModel_apply_one_one
  parabolicLowerModel_apply_zero_zero parabolicLowerModel_apply_zero_one
  parabolicLowerModel_apply_one_zero parabolicLowerModel_apply_one_one)
open scoped ContDiff MatrixGroups Topology

scoped instance instFactPiPos : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩

/-! ### Private Arithmetic and Trigonometric Helpers -/

private lemma cos_sin_add_int_mul_pi (θ : ℝ) (k : ℤ) :
    Real.cos (θ + k * Real.pi) = (-1 : ℝ) ^ k * Real.cos θ ∧
      Real.sin (θ + k * Real.pi) = (-1 : ℝ) ^ k * Real.sin θ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [show θ + ((n : ℝ) + 1) * Real.pi = (θ + n * Real.pi) + Real.pi by ring,
      Real.cos_add_pi, Real.sin_add_pi, ih.1, ih.2,
      zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    exact ⟨by ring, by ring⟩
  | pred n ih =>
    push_cast at ih ⊢
    rw [show θ + (-(n : ℝ) - 1) * Real.pi = (θ + -(n : ℝ) * Real.pi) - Real.pi by ring,
      Real.cos_sub_pi, Real.sin_sub_pi, ih.1, ih.2,
      zpow_sub_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    exact ⟨by norm_num, by norm_num⟩

private lemma neg_one_zpow_sl2_mul (k : ℤ) (S : SL(2, ℝ)) (i j : Fin 2) :
    (((-1 : SL(2, ℝ)) ^ k * S : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) i j =
      (-1 : ℝ) ^ k * (S : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : (-1 : SL(2, ℝ)) ^ (m + m) = 1 := by rw [← two_mul, _root_.zpow_mul]; simp
    have h2 : (-1 : ℝ) ^ (m + m) = 1 := by rw [← two_mul, _root_.zpow_mul]; norm_num
    rw [h1, h2, one_mul, one_mul]
  · have h1 : (-1 : SL(2, ℝ)) ^ (2 * m + 1) = -1 := by
      rw [_root_.zpow_add, _root_.zpow_mul]; simp
    have h2 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
      rw [zpow_add₀ (by norm_num), _root_.zpow_mul]; norm_num
    rw [h1, h2, neg_one_mul, neg_one_mul, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]

private lemma commute_of_commute_neg_one_pow_mul {n : ℕ} {S M : SL(2, ℝ)}
    (h : S * ((-1 : SL(2, ℝ)) ^ n * M) = ((-1 : SL(2, ℝ)) ^ n * M) * S) :
    S * M = M * S := by
  have hcomm : S * (-1 : SL(2, ℝ)) ^ n = (-1 : SL(2, ℝ)) ^ n * S :=
    Commute.pow_right (by simp [Commute, SemiconjBy]) n
  exact mul_left_cancel <| by
    calc (-1 : SL(2, ℝ)) ^ n * (S * M) = (S * (-1 : SL(2, ℝ)) ^ n) * M := by rw [hcomm]; group
      _ = ((-1 : SL(2, ℝ)) ^ n * M) * S := by rw [← h]; group
      _ = (-1 : SL(2, ℝ)) ^ n * (M * S) := by group

private lemma continuous_int_mul_const {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hg : Continuous g)
    (hint : ∀ x : ℝ, ∃ k : ℤ, g x = k * T) : ∃ k : ℤ, ∀ x : ℝ, g x = k * T := by
  obtain ⟨k₀, hk₀⟩ := hint 0
  refine ⟨k₀, fun x ↦ ?_⟩
  obtain ⟨k, hk⟩ := hint x
  by_contra hne
  have hkne : k ≠ k₀ := fun h ↦ hne (by rw [hk, h])
  have hhalf : ∃ y : ℝ, g y = ((k₀ : ℝ) + (1 / 2 : ℝ)) * T ∨
      g y = ((k₀ : ℝ) - (1 / 2 : ℝ)) * T := by
    rcases lt_or_gt_of_ne hkne with hlt | hgt
    · have hk1 : (k : ℝ) ≤ (k₀ : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      have hmem : ((k₀ : ℝ) - (1 / 2 : ℝ)) * T ∈ Set.uIcc (g 0) (g x) := by
        rw [hk₀, hk]; exact Set.mem_uIcc_of_ge (by nlinarith) (by nlinarith)
      obtain ⟨y, _, hy⟩ := intermediate_value_uIcc hg.continuousOn (a := 0) (b := x) hmem
      exact ⟨y, Or.inr hy⟩
    · have hk1 : (k₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      have hmem : ((k₀ : ℝ) + (1 / 2 : ℝ)) * T ∈ Set.uIcc (g 0) (g x) := by
        rw [hk₀, hk]; exact Set.mem_uIcc_of_le (by nlinarith) (by nlinarith)
      obtain ⟨y, _, hy⟩ := intermediate_value_uIcc hg.continuousOn (a := 0) (b := x) hmem
      exact ⟨y, Or.inl hy⟩
  obtain ⟨y, hy⟩ := hhalf; obtain ⟨m, hm⟩ := hint y
  rcases hy with hy | hy <;> rw [hm] at hy <;> have hEq := mul_right_cancel₀ hT.ne' hy
  · have : (2 * m : ℤ) = 2 * k₀ + 1 := by exact_mod_cast (by linarith : (2 * m : ℝ) = 2 * k₀ + 1)
    omega
  · have : (2 * m : ℤ) = 2 * k₀ - 1 := by exact_mod_cast (by linarith : (2 * m : ℝ) = 2 * k₀ - 1)
    omega

private noncomputable def hillBasisCast {L₁ L₂ : ℝ → ℝ} (hL : L₁ = L₂) (Ψ : ODE.HillBasis L₁) :
    ODE.HillBasis L₂ where
  ψ₁ := Ψ.ψ₁; ψ₂ := Ψ.ψ₂; contDiff_ψ₁ := Ψ.contDiff_ψ₁; contDiff_ψ₂ := Ψ.contDiff_ψ₂
  hill_ψ₁ x := hL ▸ Ψ.hill_ψ₁ x; hill_ψ₂ x := hL ▸ Ψ.hill_ψ₂ x
  wronskian_eq_one := Ψ.wronskian_eq_one

private lemma monodromyMatrix_hillBasisCast {L₁ L₂ : ℝ → ℝ} (hL : L₁ = L₂)
    (Ψ : ODE.HillBasis L₁) (T : ℝ) :
    (hillBasisCast hL Ψ).monodromyMatrix T = Ψ.monodromyMatrix T := by
  have hw (x : ℝ) : ODE.wronskianMatrix (hillBasisCast hL Ψ) x = ODE.wronskianMatrix Ψ x := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ODE.wronskianMatrix_zero_zero,
      ODE.wronskianMatrix_zero_one, ODE.wronskianMatrix_one_zero, ODE.wronskianMatrix_one_one,
      hillBasisCast]
  simp only [ODE.HillBasis.monodromyMatrix_def, hw]

/-! ### 1. Orientation-Preserving Circle Diffeomorphisms `CircleDiff` and `virasoroStabCircle` -/

/-- The group $\mathrm{Diff}^+(S^1)$ of orientation-preserving smooth circle diffeomorphisms,
realized as the image of `Dynamics.CircleDiffLift (2 * Real.pi)` in `AddCircle (2 * Real.pi) ≃ₜ
AddCircle (2 * Real.pi)`. -/
noncomputable abbrev CircleDiff :
    Subgroup (AddCircle (2 * Real.pi) ≃ₜ AddCircle (2 * Real.pi)) :=
  (Dynamics.CircleDiffLift.toAddCircleHomeomorphHom (T := 2 * Real.pi)).range

/-- Canonical projection $\widetilde{\mathrm{Diff}}^+(S^1) \to \mathrm{Diff}^+(S^1)$. -/
noncomputable def circleDiffProj : Dynamics.CircleDiffLift (2 * Real.pi) →* CircleDiff :=
  (Dynamics.CircleDiffLift.toAddCircleHomeomorphHom (T := 2 * Real.pi)).rangeRestrict

theorem circleDiffProj_surjective : Function.Surjective circleDiffProj :=
  MonoidHom.rangeRestrict_surjective _

theorem mem_ker_circleDiffProj_iff (f : Dynamics.CircleDiffLift (2 * Real.pi)) :
    f ∈ circleDiffProj.ker ↔
      ∃ k : ℤ, f = Dynamics.CircleDiffLift.translation (2 * Real.pi) (2 * Real.pi * k) := by
  constructor
  · intro hf
    have hhomeo : f.toAddCircleHomeomorph = 1 := by
      have h1 := congrArg Subtype.val hf
      simpa [circleDiffProj, Dynamics.CircleDiffLift.toAddCircleHomeomorphHom_apply] using h1
    have hint : ∀ x : ℝ, ∃ k : ℤ, f x - x = k * (2 * Real.pi) := fun x ↦ by
      have hx : (f x : AddCircle (2 * Real.pi)) = (x : AddCircle (2 * Real.pi)) := by
        have := congrArg (fun e : AddCircle (2 * Real.pi) ≃ₜ AddCircle (2 * Real.pi) ↦
          e (x : AddCircle (2 * Real.pi))) hhomeo
        simpa [Dynamics.CircleDiffLift.toAddCircleHomeomorph_coe] using this
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp hx)
      rw [zsmul_eq_mul] at hk
      exact ⟨k, hk.symm⟩
    obtain ⟨k, hk⟩ := continuous_int_mul_const Real.two_pi_pos (f.continuous.sub continuous_id) hint
    refine ⟨k, Dynamics.CircleDiffLift.ext fun x ↦ ?_⟩
    have hkx : f x - x = (k : ℝ) * (2 * Real.pi) := hk x
    rw [Dynamics.CircleDiffLift.translation_apply]; linarith
  · rintro ⟨k, rfl⟩
    rw [MonoidHom.mem_ker]; apply Subtype.ext
    rw [Subgroup.coe_one, circleDiffProj, MonoidHom.coe_rangeRestrict,
      Dynamics.CircleDiffLift.toAddCircleHomeomorphHom_apply]
    ext y
    induction y using QuotientAddGroup.induction_on with | H x =>
    rw [Dynamics.CircleDiffLift.toAddCircleHomeomorph_coe,
      Dynamics.CircleDiffLift.translation_apply]
    change ((x + 2 * Real.pi * k : ℝ) : AddCircle (2 * Real.pi)) = (x : AddCircle (2 * Real.pi))
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
    exact ⟨k, by rw [zsmul_eq_mul]; ring⟩

theorem ker_circleDiffProj_le_virasoroStab {L : ℝ → ℝ} (hper : Function.Periodic L (2 * Real.pi)) :
    circleDiffProj.ker ≤ virasoroStab L := by
  intro f hf
  obtain ⟨k, rfl⟩ := (mem_ker_circleDiffProj_iff f).mp hf
  rw [mem_virasoroStab_iff]; funext x
  rw [virasoroAct_apply, Dynamics.CircleDiffLift.deriv_translation,
    Dynamics.CircleDiffLift.schwarzian_translation, Dynamics.CircleDiffLift.translation_apply,
    one_pow, one_mul, mul_zero, add_zero, mul_comm (2 * Real.pi) (k : ℝ)]
  exact hper.int_mul k x

/-- The circle stabiliser subgroup $\mathrm{Stab}_{S^1}(L) \le \mathrm{Diff}^+(S^1)$ of a
Hill potential $L$. -/
noncomputable def virasoroStabCircle (L : ℝ → ℝ) : Subgroup CircleDiff :=
  (virasoroStab L).map circleDiffProj

theorem mem_virasoroStabCircle_iff {L : ℝ → ℝ} (g : CircleDiff) :
    g ∈ virasoroStabCircle L ↔ ∃ f ∈ virasoroStab L, circleDiffProj f = g :=
  Subgroup.mem_map

theorem circleDiffProj_mem_virasoroStabCircle_iff {L : ℝ → ℝ}
    (hper : Function.Periodic L (2 * Real.pi)) (f : Dynamics.CircleDiffLift (2 * Real.pi)) :
    circleDiffProj f ∈ virasoroStabCircle L ↔ f ∈ virasoroStab L := by
  constructor
  · rintro ⟨f', hf', hEq⟩
    have hker : f'⁻¹ * f ∈ circleDiffProj.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hEq, inv_mul_cancel]
    simpa [mul_inv_cancel_left] using
      (virasoroStab L).mul_mem hf' (ker_circleDiffProj_le_virasoroStab hper hker)
  · exact fun hf ↦ ⟨f, hf, rfl⟩

/-- Canonical quotient bijection $\mathrm{Diff}^+(S^1) / \mathrm{Stab}_{S^1}(L) \simeq
\mathcal{O}_L$ for a $2\pi$-periodic potential $L$. -/
noncomputable def coadjointOrbit_equiv_circleDiff_quotient (L : ℝ → ℝ)
    (hper : Function.Periodic L (2 * Real.pi)) :
    (CircleDiff ⧸ virasoroStabCircle L) ≃ coadjointOrbit L := by
  let q : Dynamics.CircleDiffLift (2 * Real.pi) ⧸ virasoroStab L →
      CircleDiff ⧸ virasoroStabCircle L :=
    Quotient.lift (fun f ↦ QuotientGroup.mk (circleDiffProj f)) fun a b hab ↦ by
      have hab' : a⁻¹ * b ∈ virasoroStab L := QuotientGroup.leftRel_apply.mp hab
      refine Quotient.sound (QuotientGroup.leftRel_apply.mpr ?_)
      rw [← map_inv, ← map_mul]; exact ⟨a⁻¹ * b, hab', rfl⟩
  have hbij : Function.Bijective q := by
    refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
    · induction x using Quotient.inductionOn with | _ a =>
      induction y using Quotient.inductionOn with | _ b =>
      have hmem : (circleDiffProj a)⁻¹ * circleDiffProj b ∈ virasoroStabCircle L :=
        QuotientGroup.leftRel_apply.mp (Quotient.exact hxy)
      rw [← map_inv, ← map_mul, circleDiffProj_mem_virasoroStabCircle_iff hper] at hmem
      exact Quotient.sound (QuotientGroup.leftRel_apply.mpr hmem)
    · induction z using Quotient.inductionOn with | _ g =>
      obtain ⟨f, rfl⟩ := circleDiffProj_surjective g
      exact ⟨QuotientGroup.mk f, rfl⟩
  exact (Equiv.ofBijective q hbij).symm.trans (coadjointOrbit_equiv_quotient L)

/-- Potentials in the same Virasoro coadjoint orbit have conjugate, hence isomorphic,
circle stabiliser subgroups. -/
noncomputable def virasoroStabCircle_equiv_of_mem_coadjointOrbit {L L' : ℝ → ℝ}
    (h : L' ∈ coadjointOrbit L) : virasoroStabCircle L' ≃* virasoroStabCircle L := by
  let f : Dynamics.CircleDiffLift (2 * Real.pi) := (mem_coadjointOrbit_iff.mp h).choose
  have hf : virasoroAct f L = L' := (mem_coadjointOrbit_iff.mp h).choose_spec
  let c : CircleDiff := circleDiffProj f
  refine
    { toFun := fun g ↦ ⟨c * g.1 * c⁻¹, ?_⟩
      invFun := fun g ↦ ⟨c⁻¹ * g.1 * c, ?_⟩
      left_inv := fun g ↦ Subtype.ext (by group)
      right_inv := fun g ↦ Subtype.ext (by group)
      map_mul' := fun g₁ g₂ ↦ Subtype.ext (by simp [mul_assoc]) }
  · obtain ⟨k, hk, hkg⟩ := g.2
    refine ⟨f * k * f⁻¹, ?_, by simp [c, hkg]⟩
    rw [SetLike.mem_coe, mem_virasoroStab_iff] at hk ⊢
    rw [virasoroAct_mul, virasoroAct_mul, hf, hk, ← hf, virasoroAct_inv]
  · obtain ⟨k, hk, hkg⟩ := g.2
    refine ⟨f⁻¹ * k * f, ?_, by simp [c, hkg]⟩
    rw [SetLike.mem_coe, mem_virasoroStab_iff] at hk ⊢
    rw [virasoroAct_mul, virasoroAct_mul, ← hf, virasoroAct_inv, hk, hf]

/-! ### 2. Universal Cover `UniversalPSL2R` and $n$-Fold Cover `PSLCover n` -/

/-- The lifted $\mathrm{SL}(2,\mathbb{R})$ angle diffeomorphism
$\theta \mapsto \widetilde{S}(\theta) + k\pi$ as an element of `CircleDiffLift π`. -/
noncomputable def sl2AngleLiftDiff (S : SL(2, ℝ)) (k : ℤ) : Dynamics.CircleDiffLift Real.pi where
  toFun θ := sl2AngleLift S θ + k * Real.pi
  contDiff_toFun := (contDiff_sl2AngleLift S).add contDiff_const
  add_period' θ := by rw [sl2AngleLift_add_pi]; ring
  deriv_pos' θ := by
    rw [((hasDerivAt_sl2AngleLift S θ).add_const _).deriv, ← (hasDerivAt_sl2AngleLift S θ).deriv]
    exact deriv_sl2AngleLift_pos S θ

@[simp] theorem sl2AngleLiftDiff_apply (S : SL(2, ℝ)) (k : ℤ) (θ : ℝ) :
    sl2AngleLiftDiff S k θ = sl2AngleLift S θ + k * Real.pi := by rfl

/-- The universal covering group $\widetilde{\mathrm{PSL}}(2,\mathbb{R})$ realized as the
subgroup of $\pi$-periodic diffeomorphism lifts of $\mathbb{R}$ of the form
$\theta \mapsto \widetilde{S}(\theta) + k\pi$ ($S \in \mathrm{SL}(2,\mathbb{R})$,
$k \in \mathbb{Z}$). -/
noncomputable def UniversalPSL2R : Subgroup (Dynamics.CircleDiffLift Real.pi) where
  carrier := { h : Dynamics.CircleDiffLift Real.pi |
    ∃ (S : SL(2, ℝ)) (k : ℤ), ∀ θ : ℝ, h θ = sl2AngleLift S θ + k * Real.pi }
  one_mem' := ⟨1, 0, fun θ ↦ by simp [Dynamics.CircleDiffLift.one_apply, sl2AngleLift_one]⟩
  mul_mem' := by
    rintro h₁ h₂ ⟨S₁, k₁, hh₁⟩ ⟨S₂, k₂, hh₂⟩
    obtain ⟨m, hm⟩ := sl2AngleLift_comp S₁ S₂
    refine ⟨S₁ * S₂, 2 * m + k₂ + k₁, fun θ ↦ ?_⟩
    rw [Dynamics.CircleDiffLift.mul_apply, hh₁, hh₂, sl2AngleLift_add_int_mul_pi, hm]
    push_cast; ring
  inv_mem' := by
    rintro h ⟨S, k, hh⟩
    obtain ⟨m, hm⟩ := sl2AngleLift_comp S⁻¹ S
    refine ⟨S⁻¹, -k - 2 * m, fun θ ↦ ?_⟩
    have h1 := hm (h⁻¹ θ)
    rw [inv_mul_cancel, sl2AngleLift_one] at h1
    have h2 : sl2AngleLift S (h⁻¹ θ) = θ + (-k : ℤ) * Real.pi := by
      have h3 := hh (h⁻¹ θ); rw [h.apply_inv_self] at h3; push_cast; linarith
    rw [h2, sl2AngleLift_add_int_mul_pi] at h1
    push_cast at h1 ⊢; linarith

theorem mem_UniversalPSL2R_iff (h : Dynamics.CircleDiffLift Real.pi) :
    h ∈ UniversalPSL2R ↔
      ∃ (S : SL(2, ℝ)) (k : ℤ), ∀ θ : ℝ, h θ = sl2AngleLift S θ + k * Real.pi := by
  exact Iff.rfl

theorem sl2AngleLiftDiff_mem_UniversalPSL2R (S : SL(2, ℝ)) (k : ℤ) :
    sl2AngleLiftDiff S k ∈ UniversalPSL2R :=
  ⟨S, k, fun _ ↦ rfl⟩

private lemma universalPSL2R_cos_sin_of_eq (h : UniversalPSL2R) (S : SL(2, ℝ)) (k : ℤ)
    (hh : ∀ θ : ℝ, h.1 θ = sl2AngleLift S θ + k * Real.pi) (θ : ℝ) :
    Real.cos (h.1 θ) / Real.sqrt (deriv h.1 θ) =
        ((-1 : SL(2, ℝ)) ^ k * S) 0 0 * Real.cos θ +
          ((-1 : SL(2, ℝ)) ^ k * S) 0 1 * Real.sin θ ∧
    Real.sin (h.1 θ) / Real.sqrt (deriv h.1 θ) =
        ((-1 : SL(2, ℝ)) ^ k * S) 1 0 * Real.cos θ +
          ((-1 : SL(2, ℝ)) ^ k * S) 1 1 * Real.sin θ := by
  have hd : deriv h.1 θ = ((S 0 0 * Real.cos θ + S 0 1 * Real.sin θ) ^ 2 +
      (S 1 0 * Real.cos θ + S 1 1 * Real.sin θ) ^ 2)⁻¹ := by
    have hfun : (h.1 : ℝ → ℝ) = fun t ↦ sl2AngleLift S t + k * Real.pi := funext hh
    rw [hfun]; exact ((hasDerivAt_sl2AngleLift S θ).add_const _).deriv
  obtain ⟨_, hu, hv⟩ := sl2_cos_sin_eq_norm_mul_cos_sin S θ
  rw [hh θ, (cos_sin_add_int_mul_pi _ k).1, (cos_sin_add_int_mul_pi _ k).2, hd, Real.sqrt_inv,
    div_inv_eq_mul, div_inv_eq_mul]
  simp only [neg_one_zpow_sl2_mul]
  exact ⟨by linear_combination -((-1 : ℝ) ^ k) * hu, by linear_combination -((-1 : ℝ) ^ k) * hv⟩

private lemma universalPSL2R_existsUnique_sl2 (h : UniversalPSL2R) :
    ∃! M : SL(2, ℝ), ∀ θ : ℝ,
      Real.cos (h.1 θ) / Real.sqrt (deriv h.1 θ) = M 0 0 * Real.cos θ + M 0 1 * Real.sin θ ∧
      Real.sin (h.1 θ) / Real.sqrt (deriv h.1 θ) = M 1 0 * Real.cos θ + M 1 1 * Real.sin θ := by
  obtain ⟨S, k, hh⟩ := h.2
  have hmain := universalPSL2R_cos_sin_of_eq h S k hh
  refine ⟨(-1 : SL(2, ℝ)) ^ k * S, hmain, fun M hM ↦ ?_⟩
  have h0 := hM 0; have h0' := hmain 0
  have hpi2 := hM (Real.pi / 2); have hpi2' := hmain (Real.pi / 2)
  simp only [Real.cos_zero, mul_one, Real.sin_zero, mul_zero, add_zero] at h0 h0'
  simp only [Real.cos_pi_div_two, mul_zero, Real.sin_pi_div_two, mul_one, zero_add] at hpi2 hpi2'
  ext i j; fin_cases i <;> fin_cases j
  · exact h0.1.symm.trans h0'.1
  · exact hpi2.1.symm.trans hpi2'.1
  · exact h0.2.symm.trans h0'.2
  · exact hpi2.2.symm.trans hpi2'.2

/-- Canonical covering homomorphism $\widetilde{\mathrm{PSL}}(2,\mathbb{R}) \to
\mathrm{SL}(2,\mathbb{R})$ sending $\theta \mapsto \widetilde{S}(\theta) + k\pi$ to
$(-1)^k S$. -/
noncomputable def universalPSL2RToSL : UniversalPSL2R →* SL(2, ℝ) where
  toFun h := (universalPSL2R_existsUnique_sl2 h).choose
  map_one' := by
    refine ((universalPSL2R_existsUnique_sl2 1).choose_spec.2 1 fun θ ↦ ?_).symm
    have h1 : (1 : UniversalPSL2R).1 = (1 : Dynamics.CircleDiffLift Real.pi) := rfl
    rw [h1]; simp [Dynamics.CircleDiffLift.coe_one]
  map_mul' h₁ h₂ := by
    set M₁ := (universalPSL2R_existsUnique_sl2 h₁).choose
    set M₂ := (universalPSL2R_existsUnique_sl2 h₂).choose
    have hM₁ := (universalPSL2R_existsUnique_sl2 h₁).choose_spec.1
    have hM₂ := (universalPSL2R_existsUnique_sl2 h₂).choose_spec.1
    refine ((universalPSL2R_existsUnique_sl2 (h₁ * h₂)).choose_spec.2 (M₁ * M₂) fun θ ↦ ?_).symm
    have hd : deriv (h₁ * h₂).1 θ = deriv h₁.1 (h₂.1 θ) * deriv h₂.1 θ := by
      have hfun : ((h₁ * h₂).1 : ℝ → ℝ) = (h₁.1 : ℝ → ℝ) ∘ (h₂.1 : ℝ → ℝ) :=
        Dynamics.CircleDiffLift.coe_mul h₁.1 h₂.1
      rw [hfun]; exact ((h₁.1.hasDerivAt (h₂.1 θ)).comp θ (h₂.1.hasDerivAt θ)).deriv
    have hsq : Real.sqrt (deriv (h₁ * h₂).1 θ) =
        Real.sqrt (deriv h₁.1 (h₂.1 θ)) * Real.sqrt (deriv h₂.1 θ) := by
      rw [hd, Real.sqrt_mul (h₁.1.deriv_pos (h₂.1 θ)).le]
    obtain ⟨hc₁, hs₁⟩ := hM₁ (h₂.1 θ); obtain ⟨hc₂, hs₂⟩ := hM₂ θ
    rw [show (h₁ * h₂).1 θ = h₁.1 (h₂.1 θ) from Dynamics.CircleDiffLift.mul_apply h₁.1 h₂.1 θ,
      hsq, ← div_div, ← div_div, hc₁, hs₁]
    simp only [add_div, mul_div_assoc, hc₂, hs₂, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two]
    exact ⟨by ring, by ring⟩

theorem universalPSL2RToSL_apply_eq (h : UniversalPSL2R) (S : SL(2, ℝ)) (k : ℤ)
    (hh : ∀ θ : ℝ, h.1 θ = sl2AngleLift S θ + k * Real.pi) :
    universalPSL2RToSL h = (-1 : SL(2, ℝ)) ^ k * S :=
  ((universalPSL2R_existsUnique_sl2 h).choose_spec.2 ((-1 : SL(2, ℝ)) ^ k * S)
    (universalPSL2R_cos_sin_of_eq h S k hh)).symm

theorem universalPSL2RToSL_surjective : Function.Surjective universalPSL2RToSL := fun S ↦
  ⟨⟨sl2AngleLiftDiff S 0, sl2AngleLiftDiff_mem_UniversalPSL2R S 0⟩, by
    rw [universalPSL2RToSL_apply_eq _ S 0 (fun _ ↦ rfl)]; simp⟩

theorem mem_ker_universalPSL2RToSL_iff (h : UniversalPSL2R) :
    h ∈ universalPSL2RToSL.ker ↔ ∃ m : ℤ, ∀ θ : ℝ, h.1 θ = θ + (2 * m : ℤ) * Real.pi := by
  constructor
  · intro hker
    obtain ⟨S, k, hh⟩ := h.2
    have hS : (-1 : SL(2, ℝ)) ^ k * S = 1 :=
      (universalPSL2RToSL_apply_eq h S k hh).symm.trans hker
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : (-1 : SL(2, ℝ)) ^ (m + m) = 1 := by rw [← two_mul, _root_.zpow_mul]; simp
      rw [h1, one_mul] at hS
      exact ⟨m, fun θ ↦ by rw [hh θ, hS, sl2AngleLift_one]; push_cast; ring⟩
    · have h1 : (-1 : SL(2, ℝ)) ^ (2 * m + 1) = -1 := by
        rw [_root_.zpow_add, _root_.zpow_mul]; simp
      rw [h1, neg_one_mul] at hS
      have hSn : S = -1 := by rw [← neg_neg S, hS]
      exact ⟨m + 1, fun θ ↦ by rw [hh θ, hSn, sl2AngleLift_neg_one]; push_cast; ring⟩
  · rintro ⟨m, hm⟩
    rw [MonoidHom.mem_ker, universalPSL2RToSL_apply_eq h 1 (2 * m) (fun θ ↦ by
      rw [sl2AngleLift_one]; exact hm θ), mul_one, _root_.zpow_mul]
    simp

/-- Canonical covering projection $\widetilde{\mathrm{PSL}}(2,\mathbb{R}) \to
\mathrm{PSL}(2,\mathbb{R})$. -/
noncomputable def universalPSL2RProj : UniversalPSL2R →* PSL(2, ℝ) :=
  (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).comp universalPSL2RToSL

theorem universalPSL2RProj_surjective : Function.Surjective universalPSL2RProj :=
  (QuotientGroup.mk'_surjective _).comp universalPSL2RToSL_surjective

theorem mem_ker_universalPSL2RProj_iff (h : UniversalPSL2R) :
    h ∈ universalPSL2RProj.ker ↔ ∃ k : ℤ, ∀ θ : ℝ, h.1 θ = θ + k * Real.pi := by
  constructor
  · intro hker
    obtain ⟨S, k, hh⟩ := h.2
    have hmem : (-1 : SL(2, ℝ)) ^ k * S ∈ Subgroup.center SL(2, ℝ) := by
      rw [← universalPSL2RToSL_apply_eq h S k hh]
      exact (QuotientGroup.eq_one_iff _).mp hker
    have hSpm : (-1 : SL(2, ℝ)) ^ k * S = 1 ∨ (-1 : SL(2, ℝ)) ^ k * S = -1 := by
      have hcomm := Subgroup.mem_center_iff.mp hmem
      set M := (-1 : SL(2, ℝ)) ^ k * S
      have h1 := hcomm (parabolicLowerModel 1)
      have h2 := hcomm (Matrix.SpecialLinearGroup.swapConj (parabolicLowerModel 1))
      have h00 := congrArg (fun X : SL(2, ℝ) ↦ X 0 0) h1
      have h10 := congrArg (fun X : SL(2, ℝ) ↦ X 1 0) h1
      have h11 := congrArg (fun X : SL(2, ℝ) ↦ X 1 1) h2
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        parabolicLowerModel_apply_zero_zero, parabolicLowerModel_apply_zero_one,
        parabolicLowerModel_apply_one_zero, parabolicLowerModel_apply_one_one,
        Matrix.SpecialLinearGroup.swapConj_apply_zero_one,
        Matrix.SpecialLinearGroup.swapConj_apply_one_zero,
        Matrix.SpecialLinearGroup.swapConj_apply_one_one] at h00 h10 h11
      have h01 : M 0 1 = 0 := by linarith
      have h10' : M 1 0 = 0 := by linarith
      have hdiag : M 0 0 = M 1 1 := by linarith
      have hdet := Matrix.SpecialLinearGroup.det_coe M
      rw [Matrix.det_fin_two, h01, h10', hdiag] at hdet
      rcases sq_eq_one_iff.mp (by linarith : M 1 1 ^ 2 = 1) with hm1 | hm1
      · left; ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10', hdiag, hm1]
      · right; ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10', hdiag, hm1]
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : (-1 : SL(2, ℝ)) ^ (m + m) = 1 := by rw [← two_mul, _root_.zpow_mul]; simp
      rw [h1, one_mul] at hSpm
      rcases hSpm with rfl | rfl
      · exact ⟨m + m, fun θ ↦ by rw [hh θ, sl2AngleLift_one]⟩
      · exact ⟨m + m + 1, fun θ ↦ by rw [hh θ, sl2AngleLift_neg_one]; push_cast; ring⟩
    · have h1 : (-1 : SL(2, ℝ)) ^ (2 * m + 1) = -1 := by
        rw [_root_.zpow_add, _root_.zpow_mul]; simp
      rw [h1, neg_one_mul] at hSpm
      rcases hSpm with hS | hS
      · have hSn : S = -1 := by rw [← neg_neg S, hS]
        exact ⟨2 * m + 2, fun θ ↦ by rw [hh θ, hSn, sl2AngleLift_neg_one]; push_cast; ring⟩
      · have hSn : S = 1 := by rw [← neg_neg S, hS, neg_neg]
        exact ⟨2 * m + 1, fun θ ↦ by rw [hh θ, hSn, sl2AngleLift_one]⟩
  · rintro ⟨k, hk⟩
    rw [MonoidHom.mem_ker, universalPSL2RProj, MonoidHom.comp_apply,
      universalPSL2RToSL_apply_eq h 1 k (fun θ ↦ by rw [sl2AngleLift_one]; exact hk θ), mul_one]
    change (((-1 : SL(2, ℝ)) ^ k : SL(2, ℝ)) : PSL(2, ℝ)) = 1
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul, _root_.zpow_mul]; simp
    · rw [_root_.zpow_add, _root_.zpow_mul]
      simp [Matrix.ProjectiveSpecialLinearGroup.mk_neg]

/-- Deck transformation subgroup $\pi\mathbb{Z} \cdot n \le \widetilde{\mathrm{PSL}}(2,\mathbb{R})$
for the $n$-fold covering group $\mathrm{PSL}^{(n)}(2,\mathbb{R})$. -/
noncomputable def pslCoverDeck (n : ℕ) : Subgroup UniversalPSL2R where
  carrier := { h : UniversalPSL2R | ∃ m : ℤ, ∀ θ : ℝ, h.1 θ = θ + (m * n : ℤ) * Real.pi }
  one_mem' := ⟨0, fun θ ↦ by simp [Dynamics.CircleDiffLift.one_apply]⟩
  mul_mem' := by
    rintro h₁ h₂ ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩
    refine ⟨m₁ + m₂, fun θ ↦ ?_⟩
    change h₁.1 (h₂.1 θ) = _; rw [hm₂, hm₁]; push_cast; ring
  inv_mem' := by
    rintro h ⟨m, hm⟩
    refine ⟨-m, fun θ ↦ ?_⟩
    have h1 := hm (h⁻¹.1 θ); rw [Subgroup.coe_inv, h.1.apply_inv_self] at h1
    push_cast at h1 ⊢; linarith

theorem mem_pslCoverDeck_iff (n : ℕ) (h : UniversalPSL2R) :
    h ∈ pslCoverDeck n ↔ ∃ m : ℤ, ∀ θ : ℝ, h.1 θ = θ + (m * n : ℤ) * Real.pi := by
  exact Iff.rfl

instance instNormalPslCoverDeck (n : ℕ) : (pslCoverDeck n).Normal where
  conj_mem h hh g := by
    obtain ⟨m, hm⟩ := hh
    refine ⟨m, fun θ ↦ ?_⟩
    change g.1 (h.1 (g⁻¹.1 θ)) = _
    rw [hm, g.1.add_int_mul_period, Subgroup.coe_inv, g.1.apply_inv_self]

/-- The $n$-fold connected covering group $\mathrm{PSL}^{(n)}(2,\mathbb{R}) =
\widetilde{\mathrm{PSL}}(2,\mathbb{R}) / (n\pi\mathbb{Z})$. -/
abbrev PSLCover (n : ℕ) := UniversalPSL2R ⧸ pslCoverDeck n

/-- Canonical $n$-fold covering projection $\mathrm{PSL}^{(n)}(2,\mathbb{R}) \to
\mathrm{PSL}(2,\mathbb{R})$. -/
noncomputable def pslCoverProj (n : ℕ) (_hn : 1 ≤ n) : PSLCover n →* PSL(2, ℝ) :=
  QuotientGroup.lift (pslCoverDeck n) universalPSL2RProj fun h ⟨m, hm⟩ ↦
    (mem_ker_universalPSL2RProj_iff h).mpr ⟨m * n, hm⟩

theorem pslCoverProj_surjective (n : ℕ) (hn : 1 ≤ n) :
    Function.Surjective (pslCoverProj n hn) := fun g ↦ by
  obtain ⟨h, rfl⟩ := universalPSL2RProj_surjective g
  exact ⟨QuotientGroup.mk h, rfl⟩

/-- Exact kernel identification $\ker(\mathrm{PSL}^{(n)}(2,\mathbb{R}) \to
\mathrm{PSL}(2,\mathbb{R})) \cong \mathbb{Z}/n\mathbb{Z}$. -/
noncomputable def pslCoverProj_ker_equiv (n : ℕ) (hn : 1 ≤ n) :
    (pslCoverProj n hn).ker ≃* Multiplicative (ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  let shiftElem : ℤ → UniversalPSL2R := fun k ↦
    ⟨sl2AngleLiftDiff 1 k, sl2AngleLiftDiff_mem_UniversalPSL2R 1 k⟩
  let φ : Multiplicative ℤ →* (pslCoverProj n hn).ker :=
    { toFun := fun k ↦ ⟨QuotientGroup.mk (shiftElem k.toAdd),
        (mem_ker_universalPSL2RProj_iff _).mpr ⟨k.toAdd, fun θ ↦ by simp [shiftElem,
          sl2AngleLift_one]⟩⟩
      map_one' := by
        apply Subtype.ext; change QuotientGroup.mk (shiftElem 0) = QuotientGroup.mk 1
        congr 1; apply Subtype.ext; apply Dynamics.CircleDiffLift.ext; intro θ
        simp [shiftElem, sl2AngleLift_one, Dynamics.CircleDiffLift.one_apply]
      map_mul' := fun k₁ k₂ ↦ by
        apply Subtype.ext
        change QuotientGroup.mk (shiftElem (k₁.toAdd + k₂.toAdd)) =
          QuotientGroup.mk (shiftElem k₁.toAdd * shiftElem k₂.toAdd)
        congr 1; apply Subtype.ext; apply Dynamics.CircleDiffLift.ext; intro θ
        change sl2AngleLift 1 θ + ((k₁.toAdd + k₂.toAdd : ℤ) : ℝ) * Real.pi =
          sl2AngleLift 1 (sl2AngleLift 1 θ + (k₂.toAdd : ℝ) * Real.pi) + (k₁.toAdd : ℝ) * Real.pi
        simp only [sl2AngleLift_one]; push_cast; ring }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨q, hq⟩
    induction q using QuotientGroup.induction_on with | H h =>
    obtain ⟨k, hk⟩ := (mem_ker_universalPSL2RProj_iff h).mp hq
    refine ⟨Multiplicative.ofAdd k, Subtype.ext ?_⟩
    change QuotientGroup.mk (shiftElem k) = QuotientGroup.mk h
    congr 1; apply Subtype.ext; apply Dynamics.CircleDiffLift.ext; intro θ
    simpa [shiftElem, sl2AngleLift_one] using (hk θ).symm
  let ψ : Multiplicative ℤ →* Multiplicative (ZMod n) :=
    { toFun := fun k ↦ Multiplicative.ofAdd (k.toAdd : ZMod n)
      map_one' := by simp
      map_mul' := fun k₁ k₂ ↦ by simp }
  have hψ_surj : Function.Surjective ψ := fun z ↦ by
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective z.toAdd
    exact ⟨Multiplicative.ofAdd k, by simp [ψ, hk]⟩
  have hker_eq : φ.ker = ψ.ker := by
    ext k
    simp only [MonoidHom.mem_ker, φ, ψ, MonoidHom.coe_mk, OneHom.coe_mk, Subtype.ext_iff]
    change QuotientGroup.mk (shiftElem k.toAdd) = 1 ↔ (k.toAdd : ZMod n) = 0
    rw [QuotientGroup.eq_one_iff, mem_pslCoverDeck_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨m, hm⟩
      have h0 := hm 0
      simp only [shiftElem, sl2AngleLiftDiff_apply, sl2AngleLift_one, zero_add] at h0
      have hEq : k.toAdd = m * n := by exact_mod_cast mul_right_cancel₀ Real.pi_pos.ne' h0
      exact ⟨m, by linarith⟩
    · rintro ⟨m, hm⟩
      exact ⟨m, fun θ ↦ by simp only [shiftElem, sl2AngleLiftDiff_apply, sl2AngleLift_one, hm]
                           push_cast; ring⟩
  exact (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker_eq).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj))

/-- The $1$-fold cover $\mathrm{PSL}^{(1)}(2,\mathbb{R})$ is canonically isomorphic to
$\mathrm{PSL}(2,\mathbb{R})$. -/
noncomputable def pslCoverOneEquivPSL : PSLCover 1 ≃* PSL(2, ℝ) :=
  (QuotientGroup.quotientMulEquivOfEq (by
    ext h; rw [mem_pslCoverDeck_iff, mem_ker_universalPSL2RProj_iff]; simp)).trans
    (QuotientGroup.quotientKerEquivOfSurjective universalPSL2RProj universalPSL2RProj_surjective)

/-- The $2$-fold cover $\mathrm{PSL}^{(2)}(2,\mathbb{R})$ is canonically isomorphic to
$\mathrm{SL}(2,\mathbb{R})$. -/
noncomputable def pslCoverTwoEquivSL : PSLCover 2 ≃* SL(2, ℝ) :=
  (QuotientGroup.quotientMulEquivOfEq (by
    ext h; rw [mem_pslCoverDeck_iff, mem_ker_universalPSL2RToSL_iff]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, fun θ ↦ by simpa [mul_comm] using hm θ⟩,
           fun ⟨m, hm⟩ ↦ ⟨m, fun θ ↦ by simpa [mul_comm] using hm θ⟩⟩)).trans
    (QuotientGroup.quotientKerEquivOfSurjective universalPSL2RToSL universalPSL2RToSL_surjective)

/-! ### 3. Hill-Basis Stabiliser Criterion and $\mathrm{SL}(2,\mathbb{R})$ Centralizers -/

/-- A circle diffeomorphism lift $f$ stabilises a Hill potential $L$ if and only if it pulls
back a Wronskian-normalized Hill basis $\Psi$ for $L$ to $S \cdot \Psi$ for some
$S \in \mathrm{SL}(2,\mathbb{R})$. -/
theorem mem_virasoroStab_iff_exists_sl2 {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) :
    f ∈ virasoroStab L ↔ ∃ S : SL(2, ℝ), ∀ φ : ℝ,
      (coadjointPullbackBasis Ψ f).ψ₁ φ = (S • Ψ).ψ₁ φ ∧
        (coadjointPullbackBasis Ψ f).ψ₂ φ = (S • Ψ).ψ₂ φ := by
  constructor
  · intro hf
    let Φ : ODE.HillBasis L := hillBasisCast ((mem_virasoroStab_iff f).mp hf)
      (coadjointPullbackBasis Ψ f)
    obtain ⟨S, hS, -⟩ := ODE.existsUnique_smul_eq Ψ Φ
    exact ⟨S, fun φ ↦ ⟨congrArg (fun B : ODE.HillBasis L ↦ B.ψ₁ φ) hS,
      congrArg (fun B : ODE.HillBasis L ↦ B.ψ₂ φ) hS⟩⟩
  · rintro ⟨S, hS⟩
    have h1 : (coadjointPullbackBasis Ψ f).ψ₁ = (S • Ψ).ψ₁ := funext fun φ ↦ (hS φ).1
    have h2 : (coadjointPullbackBasis Ψ f).ψ₂ = (S • Ψ).ψ₂ := funext fun φ ↦ (hS φ).2
    rw [mem_virasoroStab_iff]; funext φ
    rw [(coadjointPullbackBasis Ψ f).potential_eq φ, h1, h2, ← (S • Ψ).potential_eq φ]

/-- If $f$ pulls back $\Psi$ to $S \cdot \Psi$ for a $2\pi$-periodic potential $L$, then $S$
commutes with the monodromy matrix $M_\Psi(2\pi)$. -/
theorem commute_monodromyMatrix_of_coadjointPullbackBasis_eq {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) (f : Dynamics.CircleDiffLift (2 * Real.pi))
    (S : SL(2, ℝ))
    (hS : ∀ φ : ℝ, (coadjointPullbackBasis Ψ f).ψ₁ φ = (S • Ψ).ψ₁ φ ∧
      (coadjointPullbackBasis Ψ f).ψ₂ φ = (S • Ψ).ψ₂ φ) :
    S * Ψ.monodromyMatrix (2 * Real.pi) = Ψ.monodromyMatrix (2 * Real.pi) * S := by
  have hf : virasoroAct f L = L :=
    (mem_virasoroStab_iff f).mp ((mem_virasoroStab_iff_exists_sl2 Ψ f).mpr ⟨S, hS⟩)
  let Φ : ODE.HillBasis L := hillBasisCast hf (coadjointPullbackBasis Ψ f)
  have hΦ : Φ = S • Ψ := by
    have h1 : Φ.ψ₁ = (S • Ψ).ψ₁ := funext fun φ ↦ (hS φ).1
    have h2 : Φ.ψ₂ = (S • Ψ).ψ₂ := funext fun φ ↦ (hS φ).2
    revert h1 h2; generalize Φ = B₁; generalize S • Ψ = B₂
    rintro h1 h2; cases B₁; cases B₂; dsimp only at h1 h2; subst h1 h2; rfl
  have hm : S * Ψ.monodromyMatrix (2 * Real.pi) * S⁻¹ = Ψ.monodromyMatrix (2 * Real.pi) := by
    rw [← ODE.HillBasis.monodromyMatrix_smul, ← hΦ, monodromyMatrix_hillBasisCast,
      monodromyMatrix_coadjointPullbackBasis Ψ hper f]
  calc S * Ψ.monodromyMatrix (2 * Real.pi)
      = (S * Ψ.monodromyMatrix (2 * Real.pi) * S⁻¹) * S := by group
    _ = Ψ.monodromyMatrix (2 * Real.pi) * S := by rw [hm]

private lemma hillAngleLift_eq_of_coadjointPullbackBasis_eq {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (S : SL(2, ℝ))
    (hS : ∀ φ : ℝ, (coadjointPullbackBasis Ψ f).ψ₁ φ = (S • Ψ).ψ₁ φ ∧
      (coadjointPullbackBasis Ψ f).ψ₂ φ = (S • Ψ).ψ₂ φ) :
    ∃ k : ℤ, ∀ φ : ℝ,
      hillAngleLift Ψ (f φ) = sl2AngleLift S (hillAngleLift Ψ φ) + 2 * Real.pi * k := by
  have heq : hillAngleLift (coadjointPullbackBasis Ψ f) = hillAngleLift (S • Ψ) := by
    funext φ
    simp only [hillAngleLift_def, funext fun x ↦ (hS x).1, funext fun x ↦ (hS x).2]
  obtain ⟨k₁, hk₁⟩ := hillAngleLift_coadjointPullbackBasis Ψ f
  obtain ⟨k₂, hk₂⟩ := hillAngleLift_smul S Ψ
  exact ⟨k₂ - k₁, fun φ ↦ by have h1 := hk₁ φ; rw [heq] at h1; push_cast; linarith [hk₂ φ]⟩

private lemma mem_virasoroStab_of_hillAngleLift_eq_sl2 {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (S : SL(2, ℝ)) (k : ℤ)
    (h : ∀ φ : ℝ, hillAngleLift Ψ (f φ) = sl2AngleLift S (hillAngleLift Ψ φ) + k * Real.pi) :
    f ∈ virasoroStab L := by
  obtain ⟨m, hm⟩ := hillAngleLift_smul S Ψ
  rw [mem_virasoroStab_iff]
  exact virasoroAct_eq_of_hillAngleLift_eq Ψ (S • Ψ) f (k - 2 * m) fun φ ↦ by
    push_cast; linarith [h φ, hm φ]

/-- Centralizer of `ellipticModel α` ($\alpha \in (0,1)$) in $\mathrm{SL}(2,\mathbb{R})$ consists
exclusively of rotation matrices. -/
theorem exists_rotation_of_commute_ellipticModel {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {S : SL(2, ℝ)} (hcomm : S * ellipticModel α = ellipticModel α * S) :
    ∃ θ : ℝ, S = Matrix.SpecialLinearGroup.rotation θ := by
  have hsin : Real.sin (Real.pi * α) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα.1)
      (mul_lt_of_lt_one_right Real.pi_pos hα.2)).ne'
  have h00 := congrArg (fun X : SL(2, ℝ) ↦ X 0 0) hcomm
  have h01 := congrArg (fun X : SL(2, ℝ) ↦ X 0 1) hcomm
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    ellipticModel_apply_zero_zero, ellipticModel_apply_zero_one,
    ellipticModel_apply_one_zero, ellipticModel_apply_one_one] at h00 h01
  have h10 : S 1 0 = -S 0 1 := by
    have : S 0 1 + S 1 0 = 0 := mul_left_cancel₀ hsin (by linear_combination h00)
    linarith
  have h11 : S 1 1 = S 0 0 := by
    have : S 0 0 - S 1 1 = 0 := mul_left_cancel₀ hsin (by linear_combination -h01)
    linarith
  have hdet := Matrix.SpecialLinearGroup.det_coe S
  rw [Matrix.det_fin_two, h10, h11] at hdet
  let z : ℂ := (S 0 0 : ℂ) + Complex.I * (S 0 1 : ℂ)
  have hnorm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hsq : S 0 0 * S 0 0 + S 0 1 * S 0 1 = 1 := by linarith
    simp [z, hsq]
  have hz : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
  refine ⟨Complex.arg z, ?_⟩
  have hcos : Real.cos (Complex.arg z) = S 0 0 := by
    rw [Complex.cos_arg hz, hnorm]; simp [z]
  have hsin' : Real.sin (Complex.arg z) = S 0 1 := by
    rw [Complex.sin_arg, hnorm]; simp [z]
  have hrot : Matrix.SpecialLinearGroup.rotation (Complex.arg z) =
      ellipticModel (-(Complex.arg z / Real.pi)) := by
    rw [Matrix.SpecialLinearGroup.ellipticModel_def]; congr 1; field_simp [Real.pi_pos.ne']
  rw [hrot]
  have harg : Real.pi * -(Complex.arg z / Real.pi) = -Complex.arg z := by
    field_simp [Real.pi_pos.ne']
  ext i j; fin_cases i <;> fin_cases j <;> simp [harg, hcos, hsin', h10, h11]

/-- Centralizer of `hyperbolicModel ℓ` ($\ell > 0$) in $\mathrm{SL}(2,\mathbb{R})$ consists
exclusively of signed diagonal matrices $\pm \mathrm{diag}(e^{-t}, e^t)$. -/
theorem exists_diag_exp_of_commute_hyperbolicModel {ℓ : ℝ} (hℓ : 0 < ℓ) {S : SL(2, ℝ)}
    (hcomm : S * hyperbolicModel ℓ = hyperbolicModel ℓ * S) :
    ∃ (ε : ℝ) (t : ℝ), (ε = 1 ∨ ε = -1) ∧
      S 0 0 = ε * Real.exp (-t) ∧ S 0 1 = 0 ∧ S 1 0 = 0 ∧ S 1 1 = ε * Real.exp t := by
  have hne : Real.exp (Real.pi * ℓ) - Real.exp (-(Real.pi * ℓ)) ≠ 0 := by
    have hlt : -(Real.pi * ℓ) < Real.pi * ℓ := by linarith [mul_pos Real.pi_pos hℓ]
    linarith [Real.exp_lt_exp.mpr hlt]
  have h01 := congrArg (fun X : SL(2, ℝ) ↦ X 0 1) hcomm
  have h10 := congrArg (fun X : SL(2, ℝ) ↦ X 1 0) hcomm
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    hyperbolicModel_apply_zero_zero, hyperbolicModel_apply_zero_one,
    hyperbolicModel_apply_one_zero, hyperbolicModel_apply_one_one, mul_zero, zero_mul, add_zero,
    zero_add] at h01 h10
  have hb : S 0 1 = 0 := mul_right_cancel₀ hne (by linear_combination h01)
  have hc : S 1 0 = 0 := mul_right_cancel₀ hne (by linear_combination -h10)
  have hdet := Matrix.SpecialLinearGroup.det_coe S
  rw [Matrix.det_fin_two, hb, hc, mul_zero, sub_zero] at hdet
  have ha0 : S 0 0 ≠ 0 := fun h ↦ by rw [h, zero_mul] at hdet; norm_num at hdet
  rcases lt_or_gt_of_ne ha0 with hneg | hpos
  · refine ⟨-1, -Real.log (-S 0 0), Or.inr rfl, ?_, hb, hc, ?_⟩
    · rw [neg_neg, Real.exp_log (neg_pos.mpr hneg)]; ring
    · rw [Real.exp_neg, Real.exp_log (neg_pos.mpr hneg)]; field_simp [ha0]; linarith
  · refine ⟨1, -Real.log (S 0 0), Or.inl rfl, ?_, hb, hc, ?_⟩
    · rw [neg_neg, Real.exp_log hpos, one_mul]
    · rw [one_mul, Real.exp_neg, Real.exp_log hpos]; field_simp [ha0]; linarith

/-- Centralizer of `parabolicLowerModel s` ($s = \pm 1$) in $\mathrm{SL}(2,\mathbb{R})$ consists
exclusively of signed lower-triangular unipotent matrices $\pm P(t)$. -/
theorem exists_parabolicLowerModel_of_commute_parabolicLowerModel {s : ℝ} (hs : s = 1 ∨ s = -1)
    {S : SL(2, ℝ)} (hcomm : S * parabolicLowerModel s = parabolicLowerModel s * S) :
    ∃ (ε : ℝ) (t : ℝ), (ε = 1 ∨ ε = -1) ∧
      S = (if ε = 1 then (1 : SL(2, ℝ)) else -1) * parabolicLowerModel t := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have h00 := congrArg (fun X : SL(2, ℝ) ↦ X 0 0) hcomm
  have h10 := congrArg (fun X : SL(2, ℝ) ↦ X 1 0) hcomm
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    parabolicLowerModel_apply_zero_zero, parabolicLowerModel_apply_zero_one,
    parabolicLowerModel_apply_one_zero, parabolicLowerModel_apply_one_one] at h00 h10
  have hb : S 0 1 = 0 := (mul_eq_zero.mp (by linear_combination h00)).resolve_right hs0
  have had : S 0 0 = S 1 1 := by
    have := (mul_eq_zero.mp (by linear_combination h10 : (S 1 1 - S 0 0) * s = 0)).resolve_right hs0
    linarith
  have hdet := Matrix.SpecialLinearGroup.det_coe S
  rw [Matrix.det_fin_two, hb, zero_mul, sub_zero, had] at hdet
  rcases sq_eq_one_iff.mp (by linarith : S 1 1 ^ 2 = 1) with h1 | h1
  · refine ⟨1, S 1 0, Or.inl rfl, ?_⟩
    simp only [↓reduceIte, one_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hb, had, h1]
  · refine ⟨-1, -S 1 0, Or.inr rfl, ?_⟩
    simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, neg_one_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hb, had, h1]

/-! ### 4. Explicit Virasoro Circle Stabiliser Isomorphisms (Table 1 & Table A.1) -/

private lemma hillAngleLift_trig (c : ℝ) (hc : 0 < c) {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (h1 : ∀ φ, Ψ.ψ₁ φ = Real.cos (c * φ) / Real.sqrt c)
    (h2 : ∀ φ, Ψ.ψ₂ φ = Real.sin (c * φ) / Real.sqrt c) (φ : ℝ) :
    hillAngleLift Ψ φ = c * φ := by
  rw [hillAngleLift_def]; dsimp only
  have h01 : Ψ.ψ₁ 0 = 1 / Real.sqrt c := by rw [h1 0, mul_zero, Real.cos_zero]
  have h02 : Ψ.ψ₂ 0 = 0 := by rw [h2 0, mul_zero, Real.sin_zero, zero_div]
  have harg : Complex.arg ((Ψ.ψ₁ 0 : ℂ) + Complex.I * (Ψ.ψ₂ 0 : ℂ)) = 0 := by
    rw [h01, h02]; simp only [Complex.ofReal_zero, mul_zero, add_zero]
    exact Complex.arg_ofReal_of_nonneg (by positivity)
  have hsq : ∀ t : ℝ, (Ψ.ψ₁ t ^ 2 + Ψ.ψ₂ t ^ 2)⁻¹ = c := fun t ↦ by
    rw [h1 t, h2 t, div_pow, div_pow, Real.sq_sqrt hc.le, ← add_div,
      Real.cos_sq_add_sin_sq, one_div, inv_inv]
  simp only [harg, zero_add, hsq, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  ring

/-- Degenerate stabiliser isomorphism $\mathrm{Stab}_{S^1}(n^2 / 4) \cong
\mathrm{PSL}^{(n)}(2,\mathbb{R})$ for every integer $n \ge 1$. -/
noncomputable def virasoroStabCircle_deg_equiv (n : ℕ) (hn : 1 ≤ n) :
    virasoroStabCircle (fun _ ↦ (n : ℝ) ^ 2 / 4) ≃* PSLCover n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hθ : ∀ φ, hillAngleLift (degBasis n hn) φ = (n : ℝ) / 2 * φ :=
    hillAngleLift_trig ((n : ℝ) / 2) (by positivity) (degBasis n hn)
      (degBasis_ψ₁ n hn) (degBasis_ψ₂ n hn)
  let liftFn : UniversalPSL2R → Dynamics.CircleDiffLift (2 * Real.pi) := fun h ↦
    { toFun := fun φ ↦ (2 / (n : ℝ)) * h.1 ((n : ℝ) / 2 * φ)
      contDiff_toFun := contDiff_const.mul (h.1.contDiff.comp (contDiff_const.mul contDiff_id))
      add_period' := fun φ ↦ by
        rw [show (n : ℝ) / 2 * (φ + 2 * Real.pi) = (n : ℝ) / 2 * φ + (n : ℤ) * Real.pi by
          push_cast; ring, h.1.add_int_mul_period]
        push_cast; field_simp [hn_ne]
      deriv_pos' := fun φ ↦ by
        have hd : HasDerivAt (fun x ↦ (2 / (n : ℝ)) * h.1 ((n : ℝ) / 2 * x))
            (deriv h.1 ((n : ℝ) / 2 * φ)) φ := by
          refine (((h.1.hasDerivAt ((n : ℝ) / 2 * φ)).comp φ
            (((hasDerivAt_id' φ).const_mul ((n : ℝ) / 2)).congr_deriv (mul_one _))).const_mul
            (2 / (n : ℝ))).congr_deriv (by field_simp [hn_ne])
        rw [hd.deriv]; exact h.1.deriv_pos _ }
  have hlift_mem (h : UniversalPSL2R) : liftFn h ∈ virasoroStab (fun _ ↦ (n : ℝ) ^ 2 / 4) := by
    obtain ⟨S, k, hh⟩ := h.2
    refine mem_virasoroStab_of_hillAngleLift_eq_sl2 (degBasis n hn) (liftFn h) S k fun φ ↦ ?_
    rw [hθ, hθ]
    change (n : ℝ) / 2 * ((2 / (n : ℝ)) * h.1 ((n : ℝ) / 2 * φ)) = _
    rw [show (n : ℝ) / 2 * (2 / (n : ℝ) * h.1 ((n : ℝ) / 2 * φ)) = h.1 ((n : ℝ) / 2 * φ) by
      field_simp [hn_ne], hh]
  let Φ : UniversalPSL2R →* virasoroStabCircle (fun _ ↦ (n : ℝ) ^ 2 / 4) :=
    { toFun := fun h ↦ ⟨circleDiffProj (liftFn h), ⟨liftFn h, hlift_mem h, rfl⟩⟩
      map_one' := by
        apply Subtype.ext; simp only [Subgroup.coe_one, ← map_one circleDiffProj]
        congr 1; apply Dynamics.CircleDiffLift.ext; intro φ
        change (2 / (n : ℝ)) * (1 : Dynamics.CircleDiffLift Real.pi) ((n : ℝ) / 2 * φ) = φ
        rw [Dynamics.CircleDiffLift.one_apply]; field_simp [hn_ne]
      map_mul' := fun h₁ h₂ ↦ by
        apply Subtype.ext; simp only [Subgroup.coe_mul, ← map_mul]
        congr 1; apply Dynamics.CircleDiffLift.ext; intro φ
        change (2 / (n : ℝ)) * (h₁.1 (h₂.1 ((n : ℝ) / 2 * φ))) =
          (2 / (n : ℝ)) * h₁.1 ((n : ℝ) / 2 * ((2 / (n : ℝ)) * h₂.1 ((n : ℝ) / 2 * φ)))
        congr 2; field_simp [hn_ne] }
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨g, f, hf, rfl⟩
    obtain ⟨S, hS⟩ := (mem_virasoroStab_iff_exists_sl2 (degBasis n hn) f).mp hf
    obtain ⟨k, hk⟩ := hillAngleLift_eq_of_coadjointPullbackBasis_eq (degBasis n hn) f S hS
    let h : UniversalPSL2R :=
      ⟨sl2AngleLiftDiff S (2 * k), sl2AngleLiftDiff_mem_UniversalPSL2R S (2 * k)⟩
    refine ⟨h, Subtype.ext ?_⟩
    change circleDiffProj (liftFn h) = circleDiffProj f
    congr 1; apply Dynamics.CircleDiffLift.ext; intro φ
    have hφ := hk φ; rw [hθ, hθ] at hφ
    change (2 / (n : ℝ)) * (sl2AngleLift S ((n : ℝ) / 2 * φ) + (2 * k : ℤ) * Real.pi) = f φ
    rw [show sl2AngleLift S ((n : ℝ) / 2 * φ) + (2 * k : ℤ) * Real.pi = (n : ℝ) / 2 * f φ by
      push_cast; linarith]
    field_simp [hn_ne]
  have hker : Φ.ker = pslCoverDeck n := by
    ext h
    have hmem_iff : h ∈ Φ.ker ↔ liftFn h ∈ circleDiffProj.ker := by
      rw [MonoidHom.mem_ker, MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one]; rfl
    rw [hmem_iff, mem_ker_circleDiffProj_iff, mem_pslCoverDeck_iff]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, fun θ ↦ ?_⟩
      have h1 := congrArg (fun g : Dynamics.CircleDiffLift (2 * Real.pi) ↦
        g (2 / (n : ℝ) * θ)) hm
      rw [Dynamics.CircleDiffLift.translation_apply] at h1
      change (2 / (n : ℝ)) * h.1 ((n : ℝ) / 2 * (2 / (n : ℝ) * θ)) =
        2 / (n : ℝ) * θ + 2 * Real.pi * m at h1
      rw [show (n : ℝ) / 2 * (2 / (n : ℝ) * θ) = θ by field_simp [hn_ne]] at h1
      have h2 := congrArg (fun x ↦ (n : ℝ) / 2 * x) h1
      push_cast; field_simp [hn_ne] at h2 ⊢; linarith
    · rintro ⟨m, hm⟩
      refine ⟨m, Dynamics.CircleDiffLift.ext fun φ ↦ ?_⟩
      rw [Dynamics.CircleDiffLift.translation_apply]
      change (2 / (n : ℝ)) * h.1 ((n : ℝ) / 2 * φ) = φ + 2 * Real.pi * m
      rw [hm]; push_cast; field_simp [hn_ne]
  exact (QuotientGroup.quotientKerEquivOfSurjective Φ hΦ_surj).symm.trans
    (QuotientGroup.quotientMulEquivOfEq hker)

/-- Vacuum ($n = 1$) stabiliser isomorphism $\mathrm{Stab}_{S^1}(1/4) \cong
\mathrm{PSL}(2,\mathbb{R})$. -/
noncomputable def virasoroStabCircle_deg_one_equiv :
    virasoroStabCircle (fun _ ↦ (1 : ℝ) / 4) ≃* PSL(2, ℝ) :=
  (MulEquiv.subgroupCongr (by rw [show (fun _ : ℝ ↦ (1 : ℝ) / 4) =
      fun _ : ℝ ↦ ((1 : ℕ) : ℝ) ^ 2 / 4 from funext fun _ ↦ by norm_num])).trans
    ((virasoroStabCircle_deg_equiv 1 le_rfl).trans pslCoverOneEquivPSL)

private noncomputable def virasoroStabCircle_equiv_circle_of_translations {L : ℝ → ℝ}
    (hstab : ∀ f : Dynamics.CircleDiffLift (2 * Real.pi),
      f ∈ virasoroStab L ↔ ∃ a : ℝ, f = Dynamics.CircleDiffLift.translation (2 * Real.pi) a) :
    virasoroStabCircle L ≃* Circle := by
  let φ : Multiplicative ℝ →* virasoroStabCircle L :=
    { toFun := fun a ↦ ⟨circleDiffProj (Dynamics.CircleDiffLift.translation (2 * Real.pi) a.toAdd),
        ⟨Dynamics.CircleDiffLift.translation (2 * Real.pi) a.toAdd,
          (hstab _).mpr ⟨a.toAdd, rfl⟩, rfl⟩⟩
      map_one' := by
        apply Subtype.ext; simp only [Subgroup.coe_one, toAdd_one,
          Dynamics.CircleDiffLift.translation_zero, map_one]
      map_mul' := fun a b ↦ by
        apply Subtype.ext; simp only [Subgroup.coe_mul, toAdd_mul,
          Dynamics.CircleDiffLift.translation_add, map_mul] }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨g, f, hf, rfl⟩
    obtain ⟨a, rfl⟩ := (hstab f).mp hf
    exact ⟨Multiplicative.ofAdd a, rfl⟩
  let ψ : Multiplicative ℝ →* Circle :=
    { toFun := fun a ↦ Circle.exp a.toAdd
      map_one' := Circle.exp_zero
      map_mul' := fun a b ↦ Circle.exp_add a.toAdd b.toAdd }
  have hψ_surj : Function.Surjective ψ := fun z ↦ by
    refine ⟨Multiplicative.ofAdd (Complex.arg (z : ℂ)), Subtype.ext ?_⟩
    have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rw [Circle.norm_coe z, Complex.ofReal_one, one_mul] at h; exact h
  have hker : φ.ker = ψ.ker := by
    ext a
    have hL : a ∈ φ.ker ↔
        Dynamics.CircleDiffLift.translation (2 * Real.pi) a.toAdd ∈ circleDiffProj.ker := by
      rw [MonoidHom.mem_ker, MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one]; rfl
    rw [hL, mem_ker_circleDiffProj_iff, MonoidHom.mem_ker]
    change (∃ k : ℤ, _) ↔ Circle.exp a.toAdd = 1
    rw [Circle.exp_eq_one]
    constructor
    · rintro ⟨k, hk⟩
      have h0 := congrArg (fun g : Dynamics.CircleDiffLift (2 * Real.pi) ↦ g 0) hk
      simp only [Dynamics.CircleDiffLift.translation_apply, zero_add] at h0
      exact ⟨k, by linarith⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, Dynamics.CircleDiffLift.ext fun x ↦ by
        simp only [Dynamics.CircleDiffLift.translation_apply, hk]; ring⟩
  exact (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj))

private lemma translation_mem_virasoroStab_const (c a : ℝ) :
    Dynamics.CircleDiffLift.translation (2 * Real.pi) a ∈ virasoroStab (fun _ : ℝ ↦ c) := by
  rw [mem_virasoroStab_iff]; funext x
  rw [virasoroAct_apply, Dynamics.CircleDiffLift.deriv_translation,
    Dynamics.CircleDiffLift.schwarzian_translation]; ring

/-- Elliptic stabiliser isomorphism $\mathrm{Stab}_{S^1}((\alpha + n_0)^2 / 4) \cong S^1$
for $\alpha \in (0, 1)$ and $n_0 \in \mathbb{N}$. -/
noncomputable def virasoroStabCircle_ell_equiv (α : ℝ) (n₀ : ℕ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    virasoroStabCircle (fun _ ↦ (α + n₀) ^ 2 / 4) ≃* Circle := by
  have hc : 0 < α + n₀ := by linarith [hα.1, Nat.cast_nonneg (α := ℝ) n₀]
  have hc2 : 0 < (α + n₀) / 2 := by positivity
  let Ψ := ellBasis α n₀ hc
  have hθ : ∀ φ, hillAngleLift Ψ φ = (α + n₀) / 2 * φ :=
    hillAngleLift_trig ((α + n₀) / 2) hc2 Ψ (ellBasis_ψ₁ α n₀ hc) (ellBasis_ψ₂ α n₀ hc)
  refine virasoroStabCircle_equiv_circle_of_translations fun f ↦ ⟨fun hf ↦ ?_, ?_⟩
  · obtain ⟨S, hS⟩ := (mem_virasoroStab_iff_exists_sl2 Ψ f).mp hf
    have hcomm := commute_monodromyMatrix_of_coadjointPullbackBasis_eq Ψ (fun _ ↦ rfl) f S hS
    rw [monodromyMatrix_ellBasis] at hcomm
    obtain ⟨θ, rfl⟩ := exists_rotation_of_commute_ellipticModel hα
      (commute_of_commute_neg_one_pow_mul hcomm)
    have hrot : Matrix.SpecialLinearGroup.rotation θ = ellipticModel (-(θ / Real.pi)) := by
      rw [Matrix.SpecialLinearGroup.ellipticModel_def]; congr 1; field_simp [Real.pi_pos.ne']
    obtain ⟨m, hm⟩ := sl2AngleLift_ellipticModel (-(θ / Real.pi))
    obtain ⟨k, hk⟩ := hillAngleLift_eq_of_coadjointPullbackBasis_eq Ψ f
      (Matrix.SpecialLinearGroup.rotation θ) hS
    refine ⟨(-θ + 2 * Real.pi * m + 2 * Real.pi * k) / ((α + n₀) / 2),
      Dynamics.CircleDiffLift.ext fun φ ↦ ?_⟩
    have hφ := hk φ; rw [hθ, hθ, hrot, hm,
      show Real.pi * -(θ / Real.pi) = -θ by field_simp [Real.pi_pos.ne']] at hφ
    rw [Dynamics.CircleDiffLift.translation_apply]; field_simp [hc2.ne']; linarith
  · rintro ⟨a, rfl⟩; exact translation_mem_virasoroStab_const _ a

/-- Standard hyperbolic stabiliser isomorphism $\mathrm{Stab}_{S^1}(-\ell^2 / 4) \cong S^1$
for $\ell > 0$. -/
noncomputable def virasoroStabCircle_hypStd_equiv (ℓ : ℝ) (hℓ : 0 < ℓ) :
    virasoroStabCircle (fun _ ↦ -(ℓ ^ 2 / 4)) ≃* Circle := by
  let Ψ := hypStdBasis ℓ hℓ
  refine virasoroStabCircle_equiv_circle_of_translations fun f ↦ ⟨fun hf ↦ ?_, ?_⟩
  · obtain ⟨S, hS⟩ := (mem_virasoroStab_iff_exists_sl2 Ψ f).mp hf
    have hcomm := commute_monodromyMatrix_of_coadjointPullbackBasis_eq Ψ (fun _ ↦ rfl) f S hS
    rw [monodromyMatrix_hypStdBasis] at hcomm
    obtain ⟨ε, t, hε, h00, h01, h10, h11⟩ := exists_diag_exp_of_commute_hyperbolicModel hℓ hcomm
    have hε1 : ε = 1 := by
      rcases hε with rfl | rfl
      · rfl
      · exfalso
        have h0 := (hS 0).1
        simp only [coadjointPullbackBasis_ψ₁, ODE.smul_ψ₁, h00, h01, zero_mul, add_zero, Ψ,
          hypStdBasis_ψ₁, mul_zero, neg_zero, Real.exp_zero] at h0
        have hposL : 0 < Real.exp (-(ℓ / 2 * f 0)) / Real.sqrt ℓ / Real.sqrt (deriv f 0) :=
          div_pos (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hℓ))
            (Real.sqrt_pos.mpr (f.deriv_pos 0))
        have hposR : 0 < Real.exp (-t) * (1 / Real.sqrt ℓ) :=
          mul_pos (Real.exp_pos (-t)) (div_pos one_pos (Real.sqrt_pos.mpr hℓ))
        linarith
    refine ⟨2 * t / ℓ, Dynamics.CircleDiffLift.ext fun φ ↦ ?_⟩
    obtain ⟨e1, e2⟩ := hS φ
    simp only [coadjointPullbackBasis_ψ₁, coadjointPullbackBasis_ψ₂, ODE.smul_ψ₁, ODE.smul_ψ₂,
      h00, h01, h10, h11, hε1, one_mul, zero_mul, add_zero, zero_add, Ψ, hypStdBasis_ψ₁,
      hypStdBasis_ψ₂] at e1 e2
    have hsℓ := Real.sqrt_ne_zero'.mpr hℓ; have hsf := Real.sqrt_ne_zero'.mpr (f.deriv_pos φ)
    have hexp_eq : Real.exp (ℓ * f φ) = Real.exp (ℓ * φ + 2 * t) := by
      have hq : (Real.exp (ℓ / 2 * f φ) / Real.sqrt ℓ / Real.sqrt (deriv f φ)) /
          (Real.exp (-(ℓ / 2 * f φ)) / Real.sqrt ℓ / Real.sqrt (deriv f φ)) =
          (Real.exp t * (Real.exp (ℓ / 2 * φ) / Real.sqrt ℓ)) /
          (Real.exp (-t) * (Real.exp (-(ℓ / 2 * φ)) / Real.sqrt ℓ)) := by rw [e1, e2]
      have hL : (Real.exp (ℓ / 2 * f φ) / Real.sqrt ℓ / Real.sqrt (deriv f φ)) /
          (Real.exp (-(ℓ / 2 * f φ)) / Real.sqrt ℓ / Real.sqrt (deriv f φ)) =
          Real.exp (ℓ * f φ) := by
        field_simp [hsℓ, hsf, Real.exp_ne_zero]; rw [← Real.exp_add]; congr 1; ring
      have hR : (Real.exp t * (Real.exp (ℓ / 2 * φ) / Real.sqrt ℓ)) /
          (Real.exp (-t) * (Real.exp (-(ℓ / 2 * φ)) / Real.sqrt ℓ)) =
          Real.exp (ℓ * φ + 2 * t) := by
        field_simp [hsℓ, Real.exp_ne_zero]
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [← hL, ← hR, hq]
    have hlin := Real.exp_injective hexp_eq
    rw [Dynamics.CircleDiffLift.translation_apply]; field_simp [hℓ.ne']; linarith
  · rintro ⟨a, rfl⟩; exact translation_mem_virasoroStab_const _ a

/-- Standard parabolic stabiliser isomorphism $\mathrm{Stab}_{S^1}(0) \cong S^1$. -/
noncomputable def virasoroStabCircle_parStd_equiv :
    virasoroStabCircle (fun _ ↦ (0 : ℝ)) ≃* Circle := by
  refine virasoroStabCircle_equiv_circle_of_translations fun f ↦ ⟨fun hf ↦ ?_, ?_⟩
  · obtain ⟨S, hS⟩ := (mem_virasoroStab_iff_exists_sl2 parStdBasis f).mp hf
    have hcomm := commute_monodromyMatrix_of_coadjointPullbackBasis_eq parStdBasis (fun _ ↦ rfl) f
      S hS
    rw [monodromyMatrix_parStdBasis] at hcomm
    obtain ⟨ε, t, hε, rfl⟩ :=
      exists_parabolicLowerModel_of_commute_parabolicLowerModel (Or.inl rfl) hcomm
    have hε1 : ε = 1 := by
      rcases hε with rfl | rfl
      · rfl
      · exfalso
        have h0 := (hS 0).1
        simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, neg_one_mul,
          coadjointPullbackBasis_ψ₁, ODE.smul_ψ₁, Matrix.SpecialLinearGroup.coe_neg,
          Matrix.neg_apply, parabolicLowerModel_apply_zero_zero,
          parabolicLowerModel_apply_zero_one, neg_zero, zero_mul, add_zero, parStdBasis_ψ₁] at h0
        have hposL : 0 < Real.sqrt (2 * Real.pi) / Real.sqrt (deriv f 0) :=
          div_pos (Real.sqrt_pos.mpr Real.two_pi_pos) (Real.sqrt_pos.mpr (f.deriv_pos 0))
        linarith [Real.sqrt_pos.mpr Real.two_pi_pos]
    subst hε1
    refine ⟨2 * Real.pi * t, Dynamics.CircleDiffLift.ext fun φ ↦ ?_⟩
    obtain ⟨e1, e2⟩ := hS φ
    simp only [↓reduceIte, one_mul, coadjointPullbackBasis_ψ₁, coadjointPullbackBasis_ψ₂,
      ODE.smul_ψ₁, ODE.smul_ψ₂, parabolicLowerModel_apply_zero_zero,
      parabolicLowerModel_apply_zero_one, parabolicLowerModel_apply_one_zero,
      parabolicLowerModel_apply_one_one, zero_mul, add_zero, parStdBasis_ψ₁, parStdBasis_ψ₂]
      at e1 e2
    have hs2 := Real.sqrt_ne_zero'.mpr Real.two_pi_pos
    have hsf1 : Real.sqrt (deriv f φ) = 1 :=
      mul_left_cancel₀ hs2
        (by linarith [(div_eq_iff (Real.sqrt_ne_zero'.mpr (f.deriv_pos φ))).mp e1])
    rw [hsf1, div_one] at e2
    rw [Dynamics.CircleDiffLift.translation_apply]
    have hmul := congrArg (fun x ↦ x * Real.sqrt (2 * Real.pi)) e2
    field_simp [hs2] at hmul; rw [Real.sq_sqrt Real.two_pi_pos.le] at hmul; linarith
  · rintro ⟨a, rfl⟩; exact translation_mem_virasoroStab_const _ a

/-! ### 5. Exotic Hyperbolic and Parabolic Stabilisers (Table A.1) -/

private lemma hillAngleLift_add_period_exotic {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) {n : ℕ} (hn : 1 ≤ n) (M : SL(2, ℝ))
    (hmono : Ψ.monodromyMatrix (2 * Real.pi) = (-1 : SL(2, ℝ)) ^ n * M)
    (hM_pi2 : sl2AngleLift M (Real.pi / 2) = Real.pi / 2)
    (hzero : ∀ φ : ℝ, Ψ.ψ₁ φ = 0 ↔ Real.cos ((n : ℝ) * φ / 2) = 0) :
    (∀ φ : ℝ, hillAngleLift Ψ (φ + 2 * Real.pi) =
      sl2AngleLift M (hillAngleLift Ψ φ) + (n : ℝ) * Real.pi) ∧
    Function.Surjective (hillAngleLift Ψ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcos_zero_iff (φ : ℝ) : Real.cos (hillAngleLift Ψ φ) = 0 ↔
      Real.cos ((n : ℝ) * φ / 2) = 0 := by
    rw [← hzero φ, hillBasis_ψ₁_eq_radius_mul_cos Ψ φ, mul_eq_zero,
      or_iff_right (hillRadius_pos Ψ φ).ne']
  have hcos_pin : Real.cos (hillAngleLift Ψ (Real.pi / n)) = 0 :=
    (hcos_zero_iff (Real.pi / n)).mpr (by
      rw [show (n : ℝ) * (Real.pi / n) / 2 = Real.pi / 2 by field_simp [hn_pos.ne'],
        Real.cos_pi_div_two])
  obtain ⟨m₀, hm₀⟩ := Real.cos_eq_zero_iff.mp hcos_pin
  have hodd : ∀ k : ℕ, hillAngleLift Ψ ((2 * (k : ℝ) + 1) * Real.pi / n) =
      (2 * ((m₀ + k : ℤ) : ℝ) + 1) * Real.pi / 2 := by
    intro k
    induction k with
    | zero => simpa using hm₀
    | succ k ih =>
      set x₁ : ℝ := (2 * (k : ℝ) + 1) * Real.pi / n
      set x₂ : ℝ := (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi / n
      set y₁ : ℝ := (2 * ((m₀ + k : ℤ) : ℝ) + 1) * Real.pi / 2
      set y₂ : ℝ := (2 * ((m₀ + (k + 1 : ℕ) : ℤ) : ℝ) + 1) * Real.pi / 2
      have hxlt : x₁ < x₂ := by
        dsimp [x₁, x₂]; push_cast
        exact div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hn_pos
      have hy_diff : y₂ - y₁ = Real.pi := by dsimp [y₁, y₂]; push_cast; ring
      have hcosy2 : Real.cos y₂ = 0 :=
        Real.cos_eq_zero_iff.mpr ⟨m₀ + (k + 1 : ℕ), by dsimp [y₂]⟩
      have hgt : y₁ < hillAngleLift Ψ x₂ := ih ▸ strictMono_hillAngleLift Ψ hxlt
      have hle : hillAngleLift Ψ x₂ ≤ y₂ := by
        by_contra hlt; push Not at hlt
        have hy2_mem : y₂ ∈ Set.Icc (hillAngleLift Ψ x₁) (hillAngleLift Ψ x₂) :=
          ⟨by rw [ih]; linarith [Real.pi_pos], hlt.le⟩
        obtain ⟨t, htIcc, ht⟩ := intermediate_value_Icc hxlt.le
          (contDiff_hillAngleLift Ψ).continuous.continuousOn hy2_mem
        have ht_gt : x₁ < t := lt_of_le_of_ne htIcc.1 fun hEq ↦ by
          rw [← hEq, ih] at ht; linarith [Real.pi_pos]
        have ht_lt : t < x₂ := lt_of_le_of_ne htIcc.2 fun hEq ↦ by rw [hEq] at ht; linarith
        obtain ⟨m, hm⟩ := Real.cos_eq_zero_iff.mp ((hcos_zero_iff t).mp (by rw [ht, hcosy2]))
        have hlo : (2 * (k : ℝ) + 1) * Real.pi / 2 < (n : ℝ) * t / 2 := by
          have h1 : (n : ℝ) * x₁ < (n : ℝ) * t := by gcongr
          rw [show (n : ℝ) * x₁ = (2 * (k : ℝ) + 1) * Real.pi by
            dsimp [x₁]; field_simp [hn_pos.ne']] at h1; linarith
        have hhi : (n : ℝ) * t / 2 < (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi / 2 := by
          have h1 : (n : ℝ) * t < (n : ℝ) * x₂ := by gcongr
          rw [show (n : ℝ) * x₂ = (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi by
            dsimp [x₂]; field_simp [hn_pos.ne']] at h1; linarith
        rw [hm] at hlo hhi; push_cast at hlo hhi
        have hi1 : (2 * (k : ℤ) + 1 : ℤ) < 2 * m + 1 := by
          exact_mod_cast (by nlinarith [Real.pi_pos] : (2 * (k : ℝ) + 1) < 2 * (m : ℝ) + 1)
        have hi2 : 2 * m + 1 < 2 * ((k : ℤ) + 1) + 1 := by
          exact_mod_cast (by nlinarith [Real.pi_pos] : 2 * (m : ℝ) + 1 < 2 * ((k : ℝ) + 1) + 1)
        omega
      have hcos_end : Real.cos (hillAngleLift Ψ x₂) = 0 :=
        (hcos_zero_iff x₂).mpr (by
          rw [Real.cos_eq_zero_iff]; refine ⟨(k + 1 : ℕ), ?_⟩
          dsimp [x₂]; push_cast; field_simp [hn_pos.ne'])
      obtain ⟨m, hm⟩ := Real.cos_eq_zero_iff.mp hcos_end
      rw [hm] at hgt hle; dsimp [y₁, y₂] at hgt hle; push_cast at hgt hle
      have hi1 : 2 * (m₀ + (k : ℤ)) + 1 < 2 * m + 1 := by
        exact_mod_cast (by nlinarith [Real.pi_pos] : 2 * ((m₀ : ℝ) + k) + 1 < 2 * (m : ℝ) + 1)
      have hi2 : 2 * m + 1 ≤ 2 * (m₀ + (k : ℤ) + 1) + 1 := by
        exact_mod_cast (by nlinarith [Real.pi_pos] : 2 * (m : ℝ) + 1 ≤ 2 * ((m₀ : ℝ) + k + 1) + 1)
      have hmeq : m = m₀ + (k + 1 : ℕ) := by omega
      rw [hm, hmeq]
  have hM_m₀ : sl2AngleLift M (hillAngleLift Ψ (Real.pi / n)) = hillAngleLift Ψ (Real.pi / n) := by
    rw [hm₀, show (2 * (m₀ : ℝ) + 1) * Real.pi / 2 = Real.pi / 2 + (m₀ : ℝ) * Real.pi by ring,
      sl2AngleLift_add_int_mul_pi, hM_pi2]
  have h_pi_n_add : hillAngleLift Ψ (Real.pi / n + 2 * Real.pi) =
      hillAngleLift Ψ (Real.pi / n) + (n : ℝ) * Real.pi := by
    have h := hodd n
    rw [show (2 * (n : ℝ) + 1) * Real.pi / n = Real.pi / n + 2 * Real.pi by
      field_simp [hn_pos.ne']; ring] at h
    rw [h, hm₀]; push_cast; ring
  obtain ⟨c, hc⟩ := hillAngleLift_add_period Ψ hper
  rw [hmono] at hc
  have hshift : ∃ m : ℤ, ∀ φ : ℝ,
      hillAngleLift Ψ (φ + 2 * Real.pi) = sl2AngleLift M (hillAngleLift Ψ φ) + m * Real.pi := by
    rcases Nat.even_or_odd n with he | ho
    · rw [he.neg_one_pow, one_mul] at hc
      exact ⟨2 * c, fun φ ↦ by push_cast; linarith [hc φ]⟩
    · rw [ho.neg_one_pow, neg_one_mul] at hc
      obtain ⟨j, hj⟩ := sl2AngleLift_neg M
      exact ⟨1 + 2 * j + 2 * c, fun φ ↦ by
        have h1 := hc φ; rw [hj] at h1; push_cast; linarith⟩
  obtain ⟨m, hm⟩ := hshift
  have hmn : (m : ℝ) = (n : ℝ) := by
    have h1 := hm (Real.pi / n); rw [h_pi_n_add, hM_m₀] at h1
    exact mul_right_cancel₀ Real.pi_pos.ne' (by linarith)
  have hper_eq : ∀ φ : ℝ, hillAngleLift Ψ (φ + 2 * Real.pi) =
      sl2AngleLift M (hillAngleLift Ψ φ) + (n : ℝ) * Real.pi := fun φ ↦ by rw [hm φ, hmn]
  refine ⟨hper_eq, ?_⟩
  have hgrid : ∀ z : ℤ, hillAngleLift Ψ (Real.pi / n + 2 * Real.pi * z) =
      hillAngleLift Ψ (Real.pi / n) + (z * n : ℤ) * Real.pi := fun z ↦ by
    induction z using Int.induction_on with
    | zero => simp
    | succ k ih =>
      push_cast at ih ⊢
      rw [show Real.pi / n + 2 * Real.pi * ((k : ℝ) + 1) =
          (Real.pi / n + 2 * Real.pi * k) + 2 * Real.pi by ring,
        hper_eq, ih, show hillAngleLift Ψ (Real.pi / n) + (k : ℝ) * (n : ℝ) * Real.pi =
          hillAngleLift Ψ (Real.pi / n) + ((k : ℤ) * (n : ℤ) : ℤ) * Real.pi by push_cast; ring,
        sl2AngleLift_add_int_mul_pi, hM_m₀]
      push_cast; ring
    | pred k ih =>
      have h1 := hper_eq (Real.pi / n + 2 * Real.pi * (-(k : ℤ) - 1 : ℤ))
      rw [show Real.pi / n + 2 * Real.pi * ((-(k : ℤ) - 1 : ℤ) : ℝ) + 2 * Real.pi =
          Real.pi / n + 2 * Real.pi * (-(k : ℤ) : ℤ) by push_cast; ring, ih] at h1
      have h2 : sl2AngleLift M (hillAngleLift Ψ (Real.pi / n) + ((-(k : ℤ) - 1) * n : ℤ) *
          Real.pi) + (n : ℝ) * Real.pi =
          hillAngleLift Ψ (Real.pi / n) + ((-(k : ℤ)) * n : ℤ) * Real.pi := by
        rw [sl2AngleLift_add_int_mul_pi, hM_m₀]; push_cast; ring
      exact (strictMono_sl2AngleLift M).injective (by linarith)
  intro y
  have hnpi : 0 < (n : ℝ) * Real.pi := mul_pos hn_pos Real.pi_pos
  set y₀ := hillAngleLift Ψ (Real.pi / n)
  let z₁ : ℤ := ⌊(y - y₀) / ((n : ℝ) * Real.pi)⌋
  let z₂ : ℤ := ⌈(y - y₀) / ((n : ℝ) * Real.pi)⌉
  have hz₁ : (z₁ : ℝ) * ((n : ℝ) * Real.pi) ≤ y - y₀ := (le_div_iff₀ hnpi).mp (Int.floor_le _)
  have hz₂ : y - y₀ ≤ (z₂ : ℝ) * ((n : ℝ) * Real.pi) := (div_le_iff₀ hnpi).mp (Int.le_ceil _)
  have hle_z : Real.pi / n + 2 * Real.pi * z₁ ≤ Real.pi / n + 2 * Real.pi * z₂ := by
    have : (z₁ : ℝ) ≤ (z₂ : ℝ) := by nlinarith [hnpi]
    nlinarith [Real.two_pi_pos]
  have hy_mem : y ∈ Set.Icc (hillAngleLift Ψ (Real.pi / n + 2 * Real.pi * z₁))
      (hillAngleLift Ψ (Real.pi / n + 2 * Real.pi * z₂)) :=
    ⟨by rw [hgrid z₁]; push_cast; linarith, by rw [hgrid z₂]; push_cast; linarith⟩
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hle_z
    (contDiff_hillAngleLift Ψ).continuous.continuousOn hy_mem
  exact ⟨x, hx⟩

private noncomputable def virasoroStabCircle_equiv_exotic {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) (n : ℕ) (hn : 1 ≤ n) (G : ℝ → SL(2, ℝ)) (s₀ : ℝ)
    (hG_zero : G 0 = 1) (hG_inj : ∀ t : ℝ, G t = 1 → t = 0)
    (hG_lift_add : ∀ t₁ t₂ x : ℝ,
      sl2AngleLift (G (t₁ + t₂)) x = sl2AngleLift (G t₁) (sl2AngleLift (G t₂) x))
    (hG_lift_pi2 : ∀ t : ℝ, sl2AngleLift (G t) (Real.pi / 2) = Real.pi / 2)
    (hθ_period : ∀ φ : ℝ,
      hillAngleLift Ψ (φ + 2 * Real.pi) = sl2AngleLift (G s₀) (hillAngleLift Ψ φ) +
        (n : ℝ) * Real.pi)
    (hθ_surj : Function.Surjective (hillAngleLift Ψ))
    (hcent : ∀ S : SL(2, ℝ),
      S * Ψ.monodromyMatrix (2 * Real.pi) = Ψ.monodromyMatrix (2 * Real.pi) * S →
      ∃ (t : ℝ) (k : ℤ), ∀ x : ℝ, sl2AngleLift S x = sl2AngleLift (G t) x + k * Real.pi) :
    virasoroStabCircle L ≃* Multiplicative ℝ × Multiplicative (ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let θ := hillAngleLift Ψ
  let o := StrictMono.orderIsoOfSurjective θ (strictMono_hillAngleLift Ψ) hθ_surj
  let e : ℝ ≃ ℝ := o.toEquiv
  have hinv := contDiff_of_strictMono_deriv_pos_inv (contDiff_hillAngleLift Ψ)
    (deriv_hillAngleLift_pos Ψ) hθ_surj
  have he_coe : ∀ x, e x = θ x := fun x ↦
    congrFun (StrictMono.coe_orderIsoOfSurjective θ (strictMono_hillAngleLift Ψ) hθ_surj) x
  have hθ_inv (y : ℝ) : θ (e.symm y) = y := by rw [← he_coe]; exact e.apply_symm_apply y
  have hinv_θ (x : ℝ) : e.symm (θ x) = x := by rw [← he_coe]; exact e.symm_apply_apply x
  have hinv_cd : ContDiff ℝ ∞ e.symm := hinv.1
  have hinv_deriv_pos (y : ℝ) : 0 < deriv e.symm y := by
    rw [hinv.2 y]; exact inv_pos.mpr (deriv_hillAngleLift_pos Ψ _)
  let H : ℝ → ℤ → ℝ → ℝ := fun t k x ↦ sl2AngleLift (G t) x + k * Real.pi
  have hH_zero (x : ℝ) : H 0 0 x = x := by simp [H, hG_zero, sl2AngleLift_one]
  have hH_comp (t₁ t₂ : ℝ) (k₁ k₂ : ℤ) (x : ℝ) :
      H t₁ k₁ (H t₂ k₂ x) = H (t₁ + t₂) (k₁ + k₂) x := by
    dsimp [H]; rw [sl2AngleLift_add_int_mul_pi, ← hG_lift_add]; push_cast; ring
  have hH_uniq : ∀ {t₁ t₂ : ℝ} {k₁ k₂ : ℤ}, (∀ x : ℝ, H t₁ k₁ x = H t₂ k₂ x) →
      t₁ = t₂ ∧ k₁ = k₂ := fun {t₁ t₂ k₁ k₂} hEq ↦ by
    have hpi := hEq (Real.pi / 2); dsimp [H] at hpi; rw [hG_lift_pi2, hG_lift_pi2] at hpi
    have hk_r : (k₁ : ℝ) = (k₂ : ℝ) := mul_right_cancel₀ Real.pi_pos.ne' (by linarith)
    have hk : k₁ = k₂ := by exact_mod_cast hk_r
    subst hk; refine ⟨?_, rfl⟩
    have hdiff : ∀ x : ℝ, sl2AngleLift (G (t₁ + -t₂)) x = x := fun x ↦ by
      rw [hG_lift_add]
      have h2 := hG_lift_add t₂ (-t₂) x
      rw [add_neg_cancel, hG_zero, sl2AngleLift_one] at h2
      have h3 := hEq (sl2AngleLift (G (-t₂)) x); dsimp [H] at h3; linarith
    have hM1 : universalPSL2RToSL
        ⟨sl2AngleLiftDiff (G (t₁ + -t₂)) 0, sl2AngleLiftDiff_mem_UniversalPSL2R _ 0⟩ = 1 := by
      rw [universalPSL2RToSL_apply_eq _ 1 0 (fun x ↦ by simp [sl2AngleLift_one, hdiff x])]; simp
    rw [universalPSL2RToSL_apply_eq _ (G (t₁ + -t₂)) 0 (fun _ ↦ rfl), zpow_zero, one_mul] at hM1
    linarith [hG_inj (t₁ + -t₂) hM1]
  have hθ_zperiod : ∀ (m : ℤ) (φ : ℝ), θ (φ + 2 * Real.pi * m) = H (m * s₀) (m * n) (θ φ) := by
    intro m
    induction m using Int.induction_on with
    | zero => intro φ; simp [hH_zero]
    | succ k ih =>
      intro φ
      rw [show φ + 2 * Real.pi * ((k + 1 : ℤ) : ℝ) = (φ + 2 * Real.pi * ((k : ℤ) : ℝ)) +
        2 * Real.pi by push_cast; ring]
      have hp : θ (φ + 2 * Real.pi * ((k : ℤ) : ℝ) + 2 * Real.pi) =
          H s₀ n (θ (φ + 2 * Real.pi * ((k : ℤ) : ℝ))) := hθ_period _
      rw [hp, ih φ, hH_comp]; congr 1 <;> push_cast <;> ring
    | pred k ih =>
      intro φ
      have h1 : θ (φ + 2 * Real.pi * (-(k : ℤ) : ℤ)) =
          sl2AngleLift (G s₀) (θ (φ + 2 * Real.pi * (-(k : ℤ) - 1 : ℤ))) +
            (n : ℝ) * Real.pi := by
        rw [show φ + 2 * Real.pi * ((-(k : ℤ) : ℤ) : ℝ) =
          (φ + 2 * Real.pi * ((-(k : ℤ) - 1 : ℤ) : ℝ)) + 2 * Real.pi by push_cast; ring]
        exact hθ_period _
      rw [ih φ] at h1
      have h2 : H s₀ n (H ((-(k : ℤ) - 1) * s₀) ((-(k : ℤ) - 1) * n) (θ φ)) =
          H ((-(k : ℤ)) * s₀) ((-(k : ℤ)) * n) (θ φ) := by
        rw [hH_comp]; congr 1 <;> push_cast <;> ring
      refine (strictMono_sl2AngleLift (G s₀)).injective ?_
      dsimp only [H] at h1 h2 ⊢; push_cast at h1 h2 ⊢; linarith
  let liftFn : ℝ → ℤ → Dynamics.CircleDiffLift (2 * Real.pi) := fun t k ↦
    { toFun := fun φ ↦ e.symm (H t k (θ φ))
      contDiff_toFun :=
        hinv_cd.comp (((contDiff_sl2AngleLift (G t)).add contDiff_const).comp
          (contDiff_hillAngleLift Ψ))
      add_period' := fun φ ↦ by
        have hstep : H t k (θ (φ + 2 * Real.pi)) = H s₀ n (H t k (θ φ)) := by
          have hp : θ (φ + 2 * Real.pi) = H s₀ n (θ φ) := hθ_period φ
          rw [hp, hH_comp, hH_comp, add_comm t s₀, add_comm k (n : ℤ)]
        rw [hstep, ← hθ_inv (H t k (θ φ))]
        have hp' : H s₀ n (θ (e.symm (H t k (θ φ)))) =
            θ (e.symm (H t k (θ φ)) + 2 * Real.pi) := (hθ_period _).symm
        rw [hp', hinv_θ, hinv_θ]
      deriv_pos' := fun φ ↦ by
        have hdH : HasDerivAt (H t k) (deriv (sl2AngleLift (G t)) (θ φ)) (θ φ) := by
          rw [(hasDerivAt_sl2AngleLift (G t) (θ φ)).deriv]
          exact (hasDerivAt_sl2AngleLift (G t) (θ φ)).add_const _
        have hd1 := hdH.comp φ ((contDiff_hillAngleLift Ψ).differentiable (by decide) φ).hasDerivAt
        have hd2 := ((hinv_cd.differentiable (by decide) _).hasDerivAt).comp φ hd1
        change 0 < deriv (⇑e.symm ∘ H t k ∘ θ) φ
        rw [hd2.deriv]
        exact mul_pos (hinv_deriv_pos _)
          (mul_pos (deriv_sl2AngleLift_pos (G t) _) (deriv_hillAngleLift_pos Ψ φ)) }
  have hlift_mem (t : ℝ) (k : ℤ) : liftFn t k ∈ virasoroStab L :=
    mem_virasoroStab_of_hillAngleLift_eq_sl2 Ψ (liftFn t k) (G t) k fun φ ↦ hθ_inv _
  let Φ : Multiplicative ℝ × Multiplicative ℤ →* virasoroStabCircle L :=
    { toFun := fun p ↦ ⟨circleDiffProj (liftFn p.1.toAdd p.2.toAdd),
        ⟨liftFn p.1.toAdd p.2.toAdd, hlift_mem _ _, rfl⟩⟩
      map_one' := by
        apply Subtype.ext; simp only [Subgroup.coe_one, Prod.fst_one, Prod.snd_one, toAdd_one,
          ← map_one circleDiffProj]
        congr 1; apply Dynamics.CircleDiffLift.ext; intro φ
        change e.symm (H 0 0 (θ φ)) = φ; rw [hH_zero, hinv_θ]
      map_mul' := fun p₁ p₂ ↦ by
        apply Subtype.ext; simp only [Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, toAdd_mul,
          ← map_mul]
        congr 1; apply Dynamics.CircleDiffLift.ext; intro φ
        change e.symm (H (p₁.1.toAdd + p₂.1.toAdd) (p₁.2.toAdd + p₂.2.toAdd) (θ φ)) =
          e.symm (H p₁.1.toAdd p₁.2.toAdd (θ (e.symm (H p₂.1.toAdd p₂.2.toAdd (θ φ)))))
        rw [hθ_inv, hH_comp] }
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨g, f, hf, rfl⟩
    obtain ⟨S, hS⟩ := (mem_virasoroStab_iff_exists_sl2 Ψ f).mp hf
    obtain ⟨t, k₁, ht⟩ :=
      hcent S (commute_monodromyMatrix_of_coadjointPullbackBasis_eq Ψ hper f S hS)
    obtain ⟨k₂, hk₂⟩ := hillAngleLift_eq_of_coadjointPullbackBasis_eq Ψ f S hS
    refine ⟨(Multiplicative.ofAdd t, Multiplicative.ofAdd (k₁ + 2 * k₂)), Subtype.ext ?_⟩
    change circleDiffProj (liftFn t (k₁ + 2 * k₂)) = circleDiffProj f
    congr 1; apply Dynamics.CircleDiffLift.ext; intro φ
    change e.symm (H t (k₁ + 2 * k₂) (θ φ)) = f φ
    have hEq : H t (k₁ + 2 * k₂) (θ φ) = θ (f φ) := by
      dsimp [H]; have h1 := hk₂ φ; rw [ht] at h1; push_cast; linarith
    rw [hEq, hinv_θ]
  let Q : Multiplicative ℝ × Multiplicative ℤ →* Multiplicative ℝ × Multiplicative (ZMod n) :=
    { toFun := fun p ↦ (Multiplicative.ofAdd (p.1.toAdd - (s₀ / (n : ℝ)) * p.2.toAdd),
        Multiplicative.ofAdd (p.2.toAdd : ZMod n))
      map_one' := by simp
      map_mul' := fun p₁ p₂ ↦ by
        apply Prod.ext
        · simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, ← ofAdd_add]; congr 1; push_cast; ring
        · simp }
  have hQ_surj : Function.Surjective Q := fun ⟨u, z⟩ ↦ by
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective z.toAdd
    refine ⟨(Multiplicative.ofAdd (u.toAdd + (s₀ / (n : ℝ)) * k), Multiplicative.ofAdd k), ?_⟩
    exact Prod.ext (by simp [Q]) (by simp [Q, hk])
  have hker : Φ.ker = Q.ker := by
    ext ⟨t, k⟩
    have hL : (t, k) ∈ Φ.ker ↔ liftFn t.toAdd k.toAdd ∈ circleDiffProj.ker := by
      rw [MonoidHom.mem_ker, MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one]; rfl
    have hR : (t, k) ∈ Q.ker ↔
        t.toAdd - (s₀ / (n : ℝ)) * k.toAdd = 0 ∧ (k.toAdd : ZMod n) = 0 := by
      rw [MonoidHom.mem_ker, Prod.ext_iff]
      simp only [Q, MonoidHom.coe_mk, OneHom.coe_mk, Prod.fst_one, Prod.snd_one, ← ofAdd_zero,
        EmbeddingLike.apply_eq_iff_eq]
    rw [hL, hR, mem_ker_circleDiffProj_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨m, hm⟩
      have hH_eq : ∀ x : ℝ, H t.toAdd k.toAdd x = H (m * s₀) (m * n) x := fun x ↦ by
        obtain ⟨φ, rfl⟩ := hθ_surj x
        have h1 := congrArg (fun g : Dynamics.CircleDiffLift (2 * Real.pi) ↦ θ (g φ)) hm
        rw [Dynamics.CircleDiffLift.translation_apply] at h1
        change θ (e.symm (H t.toAdd k.toAdd (θ φ))) = θ (φ + 2 * Real.pi * m) at h1
        rw [hθ_inv, hθ_zperiod m φ] at h1; exact h1
      obtain ⟨ht_eq, hk_eq⟩ := hH_uniq hH_eq
      exact ⟨by rw [ht_eq, hk_eq]; push_cast; field_simp [hn_ne]; ring, ⟨m, by linarith⟩⟩
    · rintro ⟨ht_eq, ⟨m, hm⟩⟩
      refine ⟨m, Dynamics.CircleDiffLift.ext fun φ ↦ ?_⟩
      rw [Dynamics.CircleDiffLift.translation_apply]
      change e.symm (H t.toAdd k.toAdd (θ φ)) = φ + 2 * Real.pi * m
      have hte : t.toAdd = m * s₀ := by
        have h1 : t.toAdd = (s₀ / (n : ℝ)) * k.toAdd := by linarith
        rw [h1, hm]; push_cast; field_simp [hn_ne]
      rw [hte, show k.toAdd = m * n by linarith, ← hθ_zperiod m φ, hinv_θ]
  exact (QuotientGroup.quotientKerEquivOfSurjective Φ hΦ_surj).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivOfSurjective Q hQ_surj))

/-- Exotic hyperbolic stabiliser isomorphism
$\mathrm{Stab}_{S^1}(L_{\ell, n}^{\mathrm{sm}}) \cong \mathbb{R} \times \mathbb{Z}/n\mathbb{Z}$
for all $n \ge 1$ and $\ell > 0$. -/
noncomputable def virasoroStabCircle_exoticHyp_equiv (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ) :
    virasoroStabCircle (smoothExoticHypPot ℓ n) ≃* Multiplicative ℝ × Multiplicative (ZMod n) := by
  let Ψ := smoothExoticHypBasis ℓ n hn hℓ
  obtain ⟨hθ_per, hθ_surj⟩ := hillAngleLift_add_period_exotic Ψ
    (periodic_smoothExoticHypPot ℓ hn hℓ) hn (hyperbolicModel ℓ)
    (monodromyMatrix_smoothExoticHypBasis ℓ n hn hℓ)
    (sl2AngleLift_hyperbolicModel_pi_div_two ℓ)
    (smoothExoticHypBasis_ψ₁_eq_zero_iff ℓ n hn hℓ)
  refine virasoroStabCircle_equiv_exotic Ψ (periodic_smoothExoticHypPot ℓ hn hℓ) n hn
    hyperbolicModel ℓ Matrix.SpecialLinearGroup.hyperbolicModel_zero
    (fun t ht ↦ ?_) sl2AngleLift_hyperbolicModel_add sl2AngleLift_hyperbolicModel_pi_div_two
    hθ_per hθ_surj (fun S hcomm ↦ ?_)
  · have h11 := congrArg (fun X : SL(2, ℝ) ↦ X 1 1) ht
    simp only [hyperbolicModel_apply_one_one, Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_apply_eq] at h11
    exact (mul_eq_zero.mp (Real.exp_injective (by simpa using h11))).resolve_left Real.pi_pos.ne'
  · rw [monodromyMatrix_smoothExoticHypBasis] at hcomm
    obtain ⟨ε, t, hε, h00, h01, h10, h11⟩ :=
      exists_diag_exp_of_commute_hyperbolicModel hℓ (commute_of_commute_neg_one_pow_mul hcomm)
    have hpt : Real.pi * (t / Real.pi) = t := mul_div_cancel₀ _ Real.pi_pos.ne'
    rcases hε with rfl | rfl
    · have hS_eq : S = hyperbolicModel (t / Real.pi) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11, hpt]
      exact ⟨t / Real.pi, 0, fun x ↦ by rw [hS_eq]; simp⟩
    · have hS_eq : S = -hyperbolicModel (t / Real.pi) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11, hpt]
      obtain ⟨j, hj⟩ := sl2AngleLift_neg (hyperbolicModel (t / Real.pi))
      exact ⟨t / Real.pi, 1 + 2 * j, fun x ↦ by rw [hS_eq, hj]; push_cast; ring⟩

/-- Exotic parabolic stabiliser isomorphism
$\mathrm{Stab}_{S^1}(L_{s, n}) \cong \mathbb{R} \times \mathbb{Z}/n\mathbb{Z}$
for all $n \ge 1$ and $s = \pm 1$. -/
noncomputable def virasoroStabCircle_exoticPar_equiv (s : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hs : s = 1 ∨ s = -1) :
    virasoroStabCircle (exoticParPot s n) ≃* Multiplicative ℝ × Multiplicative (ZMod n) := by
  have hst : -(Real.pi * n) < s * 1 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rcases hs with rfl | rfl <;> nlinarith [Real.pi_gt_three]
  have hL : exoticParPotDeformed s 1 n = exoticParPot s n :=
    funext fun φ ↦ by simp [exoticParPot_apply, exoticParPotDeformed_apply]
  let Ψ : ODE.HillBasis (exoticParPot s n) := hillBasisCast hL (exoticParBasis s 1 n hn hst)
  have hper : Function.Periodic (exoticParPot s n) (2 * Real.pi) :=
    hL ▸ periodic_exoticParPotDeformed s 1 n
  have hmono : Ψ.monodromyMatrix (2 * Real.pi) = (-1 : SL(2, ℝ)) ^ n * parabolicLowerModel s := by
    dsimp [Ψ]; rw [monodromyMatrix_hillBasisCast, monodromyMatrix_exoticParBasis, mul_one]
  obtain ⟨hθ_per, hθ_surj⟩ := hillAngleLift_add_period_exotic Ψ hper hn (parabolicLowerModel s)
    hmono (sl2AngleLift_parabolicLowerModel_pi_div_two s)
    (exoticParBasis_ψ₁_eq_zero_iff s 1 n hn hst)
  refine virasoroStabCircle_equiv_exotic Ψ hper n hn parabolicLowerModel s
    Matrix.SpecialLinearGroup.parabolicLowerModel_zero (fun t ht ↦ ?_)
    sl2AngleLift_parabolicLowerModel_add sl2AngleLift_parabolicLowerModel_pi_div_two
    hθ_per hθ_surj (fun S hcomm ↦ ?_)
  · have h10 := congrArg (fun X : SL(2, ℝ) ↦ X 1 0) ht
    simpa [parabolicLowerModel_apply_one_zero] using h10
  · rw [hmono] at hcomm
    obtain ⟨ε, t, hε, rfl⟩ := exists_parabolicLowerModel_of_commute_parabolicLowerModel hs
      (commute_of_commute_neg_one_pow_mul hcomm)
    rcases hε with rfl | rfl
    · exact ⟨t, 0, fun x ↦ by simp⟩
    · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, neg_one_mul]
      obtain ⟨j, hj⟩ := sl2AngleLift_neg (parabolicLowerModel t)
      exact ⟨t, 1 + 2 * j, fun x ↦ by rw [hj]; push_cast; ring⟩

end Papers.arxiv_2410_01302
