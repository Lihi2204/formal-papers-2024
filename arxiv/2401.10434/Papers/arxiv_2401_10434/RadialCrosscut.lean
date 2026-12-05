module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boyong Long, "Some coefficient estimates on
   complex valued kernel $\alpha$-harmonic mappings", arXiv:2401.10434v1,
   https://arxiv.org/abs/2401.10434v1, DOI: https://doi.org/10.1007/s00605-026-02245-8. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.JordanCurve.ArcCrossing
public import Papers.arxiv_2401_10434.RadialBoundary

import PaperLib.Topology.Circle.Geodesic
import PaperLib.Topology.JordanCurve.Enclosure
import PaperLib.Topology.JordanCurve.ThetaCurve.Basic
import PaperLib.Topology.JordanCurve.ThetaCurve.Crosscut
import PaperLib.Topology.Path.Arc
import TauCeti.Topology.Circle.Arc
import TauCeti.Topology.Path.Extend.Ioo

/-!
# Radial Crosscuts, Separation Preservation, and Interval Constancy

This module proves the plane-topology lemmas for univalent self-maps $u : \mathbb{D} \to \mathbb{D}$
with radial boundary limits $f : \mathbb{R} \to \partial\mathbb{D}$ on a boundary set $E$, used in
Section 2 of Boyong Long, *"Some coefficient estimates on complex valued kernel $\alpha$-harmonic
mappings"* (`arXiv:2401.10434`) to construct the monotone or antitone boundary angle lift $\theta$:

- `curveSeparates_sphere_unitCircleParam_iff`: characterization of `TauCeti.CurveSeparates` on the
  unit circle in terms of angular intervals.
- `not_curveSeparates_boundary_of_not_curveSeparates`: disjoint radial crosscuts mapped by $u$
  preserve non-separation of four distinct boundary values.
- `interval_constancy_of_eq`: if $f(a) = f(b) = w$ for $a < b < a + 2\pi$ in $E$, then $f \equiv w$
  either on $(a, b) \cap E$ or on $(b, a + 2\pi) \cap E$.

All declarations are formalized under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open TauCeti (filledHull)

namespace Papers.arxiv_2401_10434

/-! ### Unit Circle Parametrization Helpers -/

private lemma unitCircleParam_eq_coe_exp (x : ℝ) :
    Complex.unitCircleParam x = ((Circle.exp x : Circle) : ℂ) := by
  rw [Circle.coe_exp, Complex.unitCircleParam_def, mul_comm Complex.I]

private lemma unitCircleParam_eq_iff (x y : ℝ) :
    Complex.unitCircleParam x = Complex.unitCircleParam y ↔
      ∃ m : ℤ, x = y + (m : ℝ) * (2 * Real.pi) := by
  have hcoe :
      Complex.unitCircleParam x = Complex.unitCircleParam y ↔ Circle.exp x = Circle.exp y := by
    rw [unitCircleParam_eq_coe_exp, unitCircleParam_eq_coe_exp, Circle.coe_inj]
  exact hcoe.trans Circle.exp_eq_exp

private lemma unitCircleParam_add_two_pi (x : ℝ) :
    Complex.unitCircleParam (x + 2 * Real.pi) = Complex.unitCircleParam x :=
  (unitCircleParam_eq_iff _ _).mpr ⟨1, by ring⟩

private lemma unitCircleParam_sub_two_pi (x : ℝ) :
    Complex.unitCircleParam (x - 2 * Real.pi) = Complex.unitCircleParam x :=
  (unitCircleParam_eq_iff _ _).mpr ⟨-1, by push_cast; ring⟩

private lemma unitCircleParam_add_int_mul_two_pi (x : ℝ) (k : ℤ) :
    Complex.unitCircleParam (x + (k : ℝ) * (2 * Real.pi)) = Complex.unitCircleParam x :=
  (unitCircleParam_eq_iff _ _).mpr ⟨k, rfl⟩

private lemma unitCircleParam_mem_sphere (x : ℝ) :
    Complex.unitCircleParam x ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, Complex.norm_unitCircleParam]

private lemma unitCircleParam_injOn_Icc {a b : ℝ} (h : b - a < 2 * Real.pi) :
    Set.InjOn Complex.unitCircleParam (Set.Icc a b) := by
  intro x hx y hy hxy
  have he : Circle.exp x = Circle.exp y := by
    rw [← Circle.coe_inj, ← unitCircleParam_eq_coe_exp, ← unitCircleParam_eq_coe_exp]
    exact hxy
  exact Circle.exp_injOn_Icc h hx hy he

private lemma unitCircleParam_injOn_Ico (a : ℝ) :
    Set.InjOn Complex.unitCircleParam (Set.Ico a (a + 2 * Real.pi)) := by
  intro x hx y hy hxy
  have he : Circle.exp x = Circle.exp y := by
    rw [← Circle.coe_inj, ← unitCircleParam_eq_coe_exp, ← unitCircleParam_eq_coe_exp]
    exact hxy
  exact Circle.exp_injOn_Ico (by linarith) hx hy he

private lemma exists_shift_mem_Ico {a : ℝ} (x : ℝ) :
    ∃ k : ℤ, x + (k : ℝ) * (2 * Real.pi) ∈ Set.Ico a (a + 2 * Real.pi) := by
  let k : ℤ := -⌊(x - a) / (2 * Real.pi)⌋
  refine ⟨k, ?_⟩
  have h1 : ((⌊(x - a) / (2 * Real.pi)⌋ : ℤ) : ℝ) ≤ (x - a) / (2 * Real.pi) :=
    Int.floor_le _
  have h2 : (x - a) / (2 * Real.pi) < ((⌊(x - a) / (2 * Real.pi)⌋ : ℤ) : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have hlo : ((⌊(x - a) / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) ≤ x - a :=
    (le_div_iff₀ Real.two_pi_pos).mp h1
  have hhi : x - a < (((⌊(x - a) / (2 * Real.pi)⌋ : ℤ) : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ Real.two_pi_pos).mp h2
  dsimp only [k]
  push_cast
  exact ⟨by linarith, by linarith⟩

private lemma sphere_zero_one_eq_image_Icc (a : ℝ) :
    sphere (0 : ℂ) 1 = Complex.unitCircleParam '' Set.Icc a (a + 2 * Real.pi) := by
  ext z
  constructor
  · intro hz
    have hnorm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    obtain ⟨k, hk⟩ := exists_shift_mem_Ico (a := a) (Complex.arg z)
    refine ⟨Complex.arg z + (k : ℝ) * (2 * Real.pi), Set.Ico_subset_Icc_self hk, ?_⟩
    rw [unitCircleParam_add_int_mul_two_pi, Complex.unitCircleParam_def, mul_comm Complex.I]
    simpa [hnorm] using Complex.norm_mul_exp_arg_mul_I z
  · rintro ⟨t, _, rfl⟩
    exact unitCircleParam_mem_sphere t

private lemma periodic_add_int_mul {E : Type*} {f : ℝ → E} {T : ℝ}
    (hf : Function.Periodic f T) (x : ℝ) (k : ℤ) :
    f (x + (k : ℝ) * T) = f x := by
  rw [← zsmul_eq_mul, hf.zsmul]

private lemma eq_of_real_mul_unitCircleParam_eq {r₁ r₂ φ₁ φ₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (heq : (r₁ : ℂ) * Complex.unitCircleParam φ₁ = (r₂ : ℂ) * Complex.unitCircleParam φ₂) :
    r₁ = r₂ ∧ Complex.unitCircleParam φ₁ = Complex.unitCircleParam φ₂ := by
  have hnorm : r₁ = r₂ := by
    have := congrArg norm heq
    simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₁.le,
      Real.norm_of_nonneg hr₂.le, Complex.norm_unitCircleParam] using this
  subst hnorm
  have hr_ne : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
  exact ⟨rfl, mul_left_cancel₀ hr_ne heq⟩

/-! ### Circle Separation Characterization -/

/-- Characterization of four-point separation on `sphere (0 : ℂ) 1` in terms of real angular
intervals: when $a < b < a + 2\pi$ and $c, d \in (a, a + 2\pi) \setminus \{b\}$,
`CurveSeparates (sphere 0 1) e^{ia} e^{ib} e^{ic} e^{id}` holds iff $c$ and $d$ lie on opposite
open arcs $(a, b)$ and $(b, a + 2\pi)$. -/
theorem curveSeparates_sphere_unitCircleParam_iff {a b c d : ℝ} (hab : a < b)
    (hba : b < a + 2 * Real.pi)
    (hc : c ∈ Set.Ioo a (a + 2 * Real.pi)) (hd : d ∈ Set.Ioo a (a + 2 * Real.pi))
    (hcb : c ≠ b) (hdb : d ≠ b) :
    TauCeti.CurveSeparates (sphere (0 : ℂ) 1)
        (Complex.unitCircleParam a) (Complex.unitCircleParam b)
        (Complex.unitCircleParam c) (Complex.unitCircleParam d) ↔
      (c ∈ Set.Ioo a b ∧ d ∈ Set.Ioo b (a + 2 * Real.pi)) ∨
        (d ∈ Set.Ioo a b ∧ c ∈ Set.Ioo b (a + 2 * Real.pi)) := by
  let A : Set ℂ := Complex.unitCircleParam '' Set.Icc a b
  let B : Set ℂ := Complex.unitCircleParam '' Set.Icc b (a + 2 * Real.pi)
  have hA_closed : IsClosed A :=
    (isCompact_Icc.image Complex.continuous_unitCircleParam).isClosed
  have hB_closed : IsClosed B :=
    (isCompact_Icc.image Complex.continuous_unitCircleParam).isClosed
  have hAB : A ∪ B = sphere (0 : ℂ) 1 := by
    rw [← Set.image_union, Set.Icc_union_Icc_eq_Icc hab.le hba.le,
      ← sphere_zero_one_eq_image_Icc a]
  have hinter : A ∩ B ⊆ {Complex.unitCircleParam a, Complex.unitCircleParam b} := by
    rintro z ⟨⟨s, hs, rfl⟩, ⟨t, ht, hst⟩⟩
    obtain ⟨m, hm⟩ := (unitCircleParam_eq_iff s t).mp hst.symm
    have hm_bd : -2 * Real.pi ≤ (m : ℝ) * (2 * Real.pi) ∧ (m : ℝ) * (2 * Real.pi) ≤ 0 := by
      constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2]
    have hm_int : m = -1 ∨ m = 0 := by
      have hm1 : (-1 : ℝ) ≤ m := by nlinarith [Real.two_pi_pos]
      have hm2 : (m : ℝ) ≤ 0 := by nlinarith [Real.two_pi_pos]
      have h1 : (-1 : ℤ) ≤ m := by exact_mod_cast hm1
      have h2 : m ≤ (0 : ℤ) := by exact_mod_cast hm2
      omega
    rcases hm_int with rfl | rfl
    · have : s = a := by push_cast at hm; linarith [hs.1, ht.2]
      rw [this]; exact Or.inl rfl
    · have : s = b := by push_cast at hm; linarith [hs.2, ht.1]
      rw [this]; exact Or.inr rfl
  have hab_ne : Complex.unitCircleParam a ≠ Complex.unitCircleParam b := by
    intro h
    exact hab.ne (unitCircleParam_injOn_Ico a ⟨le_rfl, by linarith⟩ ⟨hab.le, hba⟩ h)
  have hnot_ab : ∀ x ∈ Set.Ioo a (a + 2 * Real.pi), x ≠ b →
      Complex.unitCircleParam x ∉
        ({Complex.unitCircleParam a, Complex.unitCircleParam b} : Set ℂ) := by
    intro x hx hxb hmem
    rcases hmem with h1 | h2
    · have hax := unitCircleParam_injOn_Ico a ⟨le_rfl, by linarith⟩ ⟨hx.1.le, hx.2⟩ h1.symm
      exact hx.1.ne hax
    · exact hxb (unitCircleParam_injOn_Ico a ⟨hx.1.le, hx.2⟩ ⟨hab.le, hba⟩ h2)
  have hc_not : Complex.unitCircleParam c ∉
      ({Complex.unitCircleParam a, Complex.unitCircleParam b} : Set ℂ) := hnot_ab c hc hcb
  have hd_not : Complex.unitCircleParam d ∉
      ({Complex.unitCircleParam a, Complex.unitCircleParam b} : Set ℂ) := hnot_ab d hd hdb
  constructor
  · intro hsep
    by_contra! hnot
    have hcomp_eq : connectedComponentIn (sphere (0 : ℂ) 1 \
          {Complex.unitCircleParam a, Complex.unitCircleParam b}) (Complex.unitCircleParam c) =
        connectedComponentIn (sphere (0 : ℂ) 1 \
          {Complex.unitCircleParam a, Complex.unitCircleParam b}) (Complex.unitCircleParam d) := by
      have hc_cases : c ∈ Set.Ioo a b ∨ c ∈ Set.Ioo b (a + 2 * Real.pi) := by
        rcases lt_or_gt_of_ne hcb with h | h
        · exact Or.inl ⟨hc.1, h⟩
        · exact Or.inr ⟨h, hc.2⟩
      rcases hc_cases with hc1 | hc2
      · have hd1 : d ∈ Set.Ioo a b := by
          rcases lt_or_gt_of_ne hdb with h | h
          · exact ⟨hd.1, h⟩
          · exact False.elim ((hnot.1 hc1) ⟨h, hd.2⟩)
        let S := Complex.unitCircleParam '' Set.Ioo a b
        have hS_pre : IsPreconnected S :=
          isPreconnected_Ioo.image Complex.unitCircleParam
            Complex.continuous_unitCircleParam.continuousOn
        have hS_sub : S ⊆ sphere (0 : ℂ) 1 \
            {Complex.unitCircleParam a, Complex.unitCircleParam b} := by
          rintro _ ⟨x, hx, rfl⟩
          exact ⟨unitCircleParam_mem_sphere x,
            hnot_ab x ⟨hx.1, hx.2.trans hba⟩ hx.2.ne⟩
        have hS_comp : S ⊆ connectedComponentIn (sphere (0 : ℂ) 1 \
            {Complex.unitCircleParam a, Complex.unitCircleParam b}) (Complex.unitCircleParam c) :=
          hS_pre.subset_connectedComponentIn ⟨c, hc1, rfl⟩ hS_sub
        exact connectedComponentIn_eq (hS_comp ⟨d, hd1, rfl⟩)
      · have hd2 : d ∈ Set.Ioo b (a + 2 * Real.pi) := by
          rcases lt_or_gt_of_ne hdb with h | h
          · exact False.elim ((hnot.2 ⟨hd.1, h⟩) hc2)
          · exact ⟨h, hd.2⟩
        let S := Complex.unitCircleParam '' Set.Ioo b (a + 2 * Real.pi)
        have hS_pre : IsPreconnected S :=
          isPreconnected_Ioo.image Complex.unitCircleParam
            Complex.continuous_unitCircleParam.continuousOn
        have hS_sub : S ⊆ sphere (0 : ℂ) 1 \
            {Complex.unitCircleParam a, Complex.unitCircleParam b} := by
          rintro _ ⟨x, hx, rfl⟩
          exact ⟨unitCircleParam_mem_sphere x,
            hnot_ab x ⟨hab.trans hx.1, hx.2⟩ hx.1.ne'⟩
        have hS_comp : S ⊆ connectedComponentIn (sphere (0 : ℂ) 1 \
            {Complex.unitCircleParam a, Complex.unitCircleParam b}) (Complex.unitCircleParam c) :=
          hS_pre.subset_connectedComponentIn ⟨c, hc2, rfl⟩ hS_sub
        exact connectedComponentIn_eq (hS_comp ⟨d, hd2, rfl⟩)
    exact hsep.connectedComponentIn_ne hcomp_eq
  · rintro (⟨hc1, hd2⟩ | ⟨hd1, hc2⟩)
    · exact TauCeti.curveSeparates_of_isClosed_cover hA_closed hB_closed hAB hinter
        (unitCircleParam_mem_sphere a) (unitCircleParam_mem_sphere b) hab_ne
        ⟨c, Set.Ioo_subset_Icc_self hc1, rfl⟩ hc_not
        ⟨d, Set.Ioo_subset_Icc_self hd2, rfl⟩ hd_not
    · rw [TauCeti.curveSeparates_swap_right]
      exact TauCeti.curveSeparates_of_isClosed_cover hA_closed hB_closed hAB hinter
        (unitCircleParam_mem_sphere a) (unitCircleParam_mem_sphere b) hab_ne
        ⟨d, Set.Ioo_subset_Icc_self hd1, rfl⟩ hd_not
        ⟨c, Set.Ioo_subset_Icc_self hc2, rfl⟩ hc_not

/-! ### Radial Crosscut Paths and Disjointness -/

private def radialCrosscutFn (ρ a b t : ℝ) : ℂ :=
  if t ≤ 1 / 3 then ((1 - 3 * (1 - ρ) * t : ℝ) : ℂ) * Complex.unitCircleParam a
  else if t ≤ 2 / 3 then (ρ : ℂ) * Complex.unitCircleParam (a + (3 * t - 1) * (b - a))
  else ((ρ + 3 * (1 - ρ) * (t - 2 / 3) : ℝ) : ℂ) * Complex.unitCircleParam b

private lemma continuous_radialCrosscutFn (ρ a b : ℝ) :
    Continuous (radialCrosscutFn ρ a b) := by
  have hc1 : Continuous fun t : ℝ ↦
      ((1 - 3 * (1 - ρ) * t : ℝ) : ℂ) * Complex.unitCircleParam a :=
    (Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const
  have hc2 : Continuous fun t : ℝ ↦
      (ρ : ℂ) * Complex.unitCircleParam (a + (3 * t - 1) * (b - a)) :=
    continuous_const.mul (Complex.continuous_unitCircleParam.comp (by fun_prop))
  have hc3 : Continuous fun t : ℝ ↦
      ((ρ + 3 * (1 - ρ) * (t - 2 / 3) : ℝ) : ℂ) * Complex.unitCircleParam b :=
    (Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const
  have h23 : Continuous (fun t : ℝ ↦
      if t ≤ 2 / 3 then (ρ : ℂ) * Complex.unitCircleParam (a + (3 * t - 1) * (b - a))
      else ((ρ + 3 * (1 - ρ) * (t - 2 / 3) : ℝ) : ℂ) * Complex.unitCircleParam b) := by
    refine Continuous.if_le hc2 hc3 continuous_id continuous_const fun t ht ↦ ?_
    subst ht
    simp only [show (3 : ℝ) * (2 / 3) - 1 = 1 by ring, one_mul, add_sub_cancel,
      sub_self, mul_zero, add_zero]
  refine Continuous.if_le hc1 h23 continuous_id continuous_const fun t ht ↦ ?_
  subst ht
  have hle : (1 / 3 : ℝ) ≤ 2 / 3 := by norm_num
  simp only [hle, ↓reduceIte, show (3 : ℝ) * (1 / 3) - 1 = 0 by ring, zero_mul, add_zero]
  congr 2
  ring

private lemma radialCrosscutFn_zero (ρ a b : ℝ) :
    radialCrosscutFn ρ a b 0 = Complex.unitCircleParam a := by
  simp [radialCrosscutFn]

private lemma radialCrosscutFn_one (ρ a b : ℝ) :
    radialCrosscutFn ρ a b 1 = Complex.unitCircleParam b := by
  have h1 : ¬ ((1 : ℝ) ≤ 1 / 3) := by norm_num
  have h2 : ¬ ((1 : ℝ) ≤ 2 / 3) := by norm_num
  dsimp only [radialCrosscutFn]
  rw [ite_eq_right h1, ite_eq_right h2,
    show ρ + 3 * (1 - ρ) * (1 - 2 / 3) = 1 by ring]
  simp

private lemma radialCrosscutFn_mem_polar {ρ a b t : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hab : a < b) (ht : t ∈ Set.Icc 0 1) :
    ∃ r φ : ℝ, ρ ≤ r ∧ r ≤ 1 ∧ φ ∈ Set.Icc a b ∧
      radialCrosscutFn ρ a b t = (r : ℂ) * Complex.unitCircleParam φ ∧
      (t ≤ 1 / 3 → φ = a ∧ r = 1 - 3 * (1 - ρ) * t) ∧
      (1 / 3 < t → t ≤ 2 / 3 → r = ρ ∧ φ = a + (3 * t - 1) * (b - a) ∧ φ ∈ Set.Ioc a b) ∧
      (2 / 3 < t → φ = b ∧ r = ρ + 3 * (1 - ρ) * (t - 2 / 3)) := by
  by_cases ht1 : t ≤ 1 / 3
  · refine ⟨1 - 3 * (1 - ρ) * t, a, ?_, ?_, ⟨le_rfl, hab.le⟩, ?_, ?_, ?_, ?_⟩
    · nlinarith [ht.1]
    · nlinarith [ht.1]
    · dsimp only [radialCrosscutFn]; rw [ite_eq_left ht1]
    · intro _; exact ⟨rfl, rfl⟩
    · intro h; exact (lt_irrefl _ (h.trans_le ht1)).elim
    · intro h; exact (lt_irrefl _ (h.trans_le (ht1.trans (by norm_num)))).elim
  · by_cases ht2 : t ≤ 2 / 3
    · have hgt : 1 / 3 < t := lt_of_not_ge ht1
      refine ⟨ρ, a + (3 * t - 1) * (b - a), le_rfl, hρ1.le, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · nlinarith [hab]
      · nlinarith [hab]
      · dsimp only [radialCrosscutFn]
        rw [ite_eq_right ht1, ite_eq_left ht2]
      · intro h; exact (lt_irrefl _ (hgt.trans_le h)).elim
      · intro _ _; refine ⟨rfl, rfl, ⟨by nlinarith [hab], by nlinarith [hab]⟩⟩
      · intro h; exact (lt_irrefl _ (h.trans_le ht2)).elim
    · have hgt : 2 / 3 < t := lt_of_not_ge ht2
      refine ⟨ρ + 3 * (1 - ρ) * (t - 2 / 3), b, ?_, ?_, ⟨hab.le, le_rfl⟩, ?_, ?_, ?_, ?_⟩
      · nlinarith [ht.2]
      · nlinarith [ht.2]
      · dsimp only [radialCrosscutFn]
        rw [ite_eq_right ht1, ite_eq_right ht2]
      · intro h; exact (lt_irrefl _ (hgt.trans_le (h.trans (by norm_num)))).elim
      · intro _ h; exact (lt_irrefl _ (hgt.trans_le h)).elim
      · intro _; exact ⟨rfl, rfl⟩

private lemma radialCrosscutFn_mem_openUnitDisk_of_mem_Ioo {ρ a b t : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (ht : t ∈ Set.Ioo 0 1) :
    radialCrosscutFn ρ a b t ∈ Complex.openUnitDisk := by
  rw [Complex.mem_openUnitDisk_iff]
  by_cases ht1 : t ≤ 1 / 3
  · dsimp only [radialCrosscutFn]
    rw [ite_eq_left ht1, norm_mul, Complex.norm_real,
      Complex.norm_unitCircleParam, mul_one, Real.norm_of_nonneg (by nlinarith [ht.1])]
    nlinarith [ht.1]
  · by_cases ht2 : t ≤ 2 / 3
    · dsimp only [radialCrosscutFn]
      rw [ite_eq_right ht1, ite_eq_left ht2,
        norm_mul, Complex.norm_real, Complex.norm_unitCircleParam,
        mul_one, Real.norm_of_nonneg hρ0.le]
      exact hρ1
    · dsimp only [radialCrosscutFn]
      have hgt : 2 / 3 < t := lt_of_not_ge ht2
      rw [ite_eq_right ht1, ite_eq_right ht2,
        norm_mul, Complex.norm_real, Complex.norm_unitCircleParam,
        mul_one, Real.norm_of_nonneg (by nlinarith [hρ0, hρ1, hgt])]
      nlinarith [ht.2]

private lemma injOn_radialCrosscutFn_Icc {ρ a b : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hab : a < b) (hba : b - a < 2 * Real.pi) :
    Set.InjOn (radialCrosscutFn ρ a b) (Set.Icc 0 1) := by
  intro s hs t ht heq
  obtain ⟨r₁, φ₁, hr₁ρ, _, hφ₁Icc, hrep₁, h1s, h2s, h3s⟩ :=
    radialCrosscutFn_mem_polar hρ0 hρ1 hab hs
  obtain ⟨r₂, φ₂, hr₂ρ, _, hφ₂Icc, hrep₂, h1t, h2t, h3t⟩ :=
    radialCrosscutFn_mem_polar hρ0 hρ1 hab ht
  have hr₁_pos : 0 < r₁ := hρ0.trans_le hr₁ρ
  have hr₂_pos : 0 < r₂ := hρ0.trans_le hr₂ρ
  obtain ⟨hr_eq, harg_eq⟩ := eq_of_real_mul_unitCircleParam_eq hr₁_pos hr₂_pos
    (hrep₁.symm.trans (heq.trans hrep₂))
  have hφ_eq : φ₁ = φ₂ := unitCircleParam_injOn_Icc hba hφ₁Icc hφ₂Icc harg_eq
  by_cases hs1 : s ≤ 1 / 3
  · obtain ⟨hφ₁a, hr₁val⟩ := h1s hs1
    by_cases ht1 : t ≤ 1 / 3
    · obtain ⟨_, hr₂val⟩ := h1t ht1
      nlinarith
    · by_cases ht2 : t ≤ 2 / 3
      · obtain ⟨hr₂val, hφ₂val, hφ₂Ioc⟩ := h2t (lt_of_not_ge ht1) ht2
        exfalso
        linarith [hφ₂Ioc.1]
      · obtain ⟨hφ₂b, _⟩ := h3t (lt_of_not_ge ht2)
        exfalso
        linarith
  · by_cases hs2 : s ≤ 2 / 3
    · obtain ⟨hr₁val, hφ₁val, hφ₁Ioc⟩ := h2s (lt_of_not_ge hs1) hs2
      by_cases ht1 : t ≤ 1 / 3
      · obtain ⟨hφ₂a, _⟩ := h1t ht1
        exfalso
        linarith [hφ₁Ioc.1]
      · by_cases ht2 : t ≤ 2 / 3
        · obtain ⟨_, hφ₂val, _⟩ := h2t (lt_of_not_ge ht1) ht2
          have : (3 * s - 1) * (b - a) = (3 * t - 1) * (b - a) := by linarith
          have : 3 * s - 1 = 3 * t - 1 := mul_right_cancel₀ (sub_ne_zero.mpr hab.ne') this
          linarith
        · obtain ⟨hφ₂b, hr₂val⟩ := h3t (lt_of_not_ge ht2)
          exfalso
          nlinarith [lt_of_not_ge ht2]
    · obtain ⟨hφ₁b, hr₁val⟩ := h3s (lt_of_not_ge hs2)
      by_cases ht1 : t ≤ 1 / 3
      · obtain ⟨hφ₂a, _⟩ := h1t ht1
        exfalso
        linarith
      · by_cases ht2 : t ≤ 2 / 3
        · obtain ⟨hr₂val, _, _⟩ := h2t (lt_of_not_ge ht1) ht2
          exfalso
          nlinarith [lt_of_not_ge hs2]
        · obtain ⟨_, hr₂val⟩ := h3t (lt_of_not_ge ht2)
          nlinarith

private lemma radialCrosscutFn_disjoint_of_disjoint_arc {ρ₁ ρ₂ a b c d : ℝ}
    (hρ₁0 : 0 < ρ₁) (hρ₁1 : ρ₁ < 1) (hρ₂0 : 0 < ρ₂) (hρ₂1 : ρ₂ < 1)
    (hab : a < b) (hcd : c < d)
    (harc : ∀ φ₁ ∈ Set.Icc a b, ∀ φ₂ ∈ Set.Icc c d,
      Complex.unitCircleParam φ₁ ≠ Complex.unitCircleParam φ₂) :
    Disjoint (radialCrosscutFn ρ₁ a b '' Set.Icc 0 1)
      (radialCrosscutFn ρ₂ c d '' Set.Icc 0 1) := by
  rw [Set.disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, heq⟩
  obtain ⟨r₁, φ₁, hr₁ρ, _, hφ₁Icc, hrep₁, _⟩ := radialCrosscutFn_mem_polar hρ₁0 hρ₁1 hab hs
  obtain ⟨r₂, φ₂, hr₂ρ, _, hφ₂Icc, hrep₂, _⟩ := radialCrosscutFn_mem_polar hρ₂0 hρ₂1 hcd ht
  obtain ⟨_, harg⟩ := eq_of_real_mul_unitCircleParam_eq (hρ₁0.trans_le hr₁ρ)
    (hρ₂0.trans_le hr₂ρ) (hrep₁.symm.trans (heq.symm.trans hrep₂))
  exact harc φ₁ hφ₁Icc φ₂ hφ₂Icc harg

private lemma radialCrosscutFn_disjoint_of_nested {ρ₁ ρ₂ a b c d : ℝ}
    (hρ₁0 : 0 < ρ₁) (hρ₁1 : ρ₁ < 1) (hρ₂0 : 0 < ρ₂) (hρ₂1 : ρ₂ < 1) (hρ : ρ₁ < ρ₂)
    (hac : a < c) (hcd : c < d) (hdb : d < b) (hba : b < a + 2 * Real.pi) :
    Disjoint (radialCrosscutFn ρ₁ a b '' Set.Icc 0 1)
      (radialCrosscutFn ρ₂ c d '' Set.Icc 0 1) := by
  have hba2 : b - a < 2 * Real.pi := by linarith
  rw [Set.disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, heq⟩
  obtain ⟨r₁, φ₁, hr₁ρ, _, hφ₁Icc, hrep₁, h1s, h2s, h3s⟩ :=
    radialCrosscutFn_mem_polar hρ₁0 hρ₁1 (hac.trans (hcd.trans hdb)) hs
  obtain ⟨r₂, φ₂, hr₂ρ, _, hφ₂Icc, hrep₂, _⟩ :=
    radialCrosscutFn_mem_polar hρ₂0 hρ₂1 hcd ht
  obtain ⟨hr_eq, harg_eq⟩ := eq_of_real_mul_unitCircleParam_eq (hρ₁0.trans_le hr₁ρ)
    (hρ₂0.trans_le hr₂ρ) (hrep₁.symm.trans (heq.symm.trans hrep₂))
  have hφ₂_sub : φ₂ ∈ Set.Icc a b := ⟨hac.le.trans hφ₂Icc.1, hφ₂Icc.2.trans hdb.le⟩
  have hφ_eq : φ₁ = φ₂ := unitCircleParam_injOn_Icc hba2 hφ₁Icc hφ₂_sub harg_eq
  by_cases hs1 : s ≤ 1 / 3
  · obtain ⟨hφ₁a, _⟩ := h1s hs1
    linarith [hφ₂Icc.1]
  · by_cases hs2 : s ≤ 2 / 3
    · obtain ⟨hr₁val, _, _⟩ := h2s (lt_of_not_ge hs1) hs2
      linarith
    · obtain ⟨hφ₁b, _⟩ := h3s (lt_of_not_ge hs2)
      linarith [hφ₂Icc.2]

private lemma tendsto_u_comp_radialCrosscutFn_zero {u : ℂ → ℂ} {f : ℝ → ℂ}
    {ρ a b : ℝ} (hρ1 : ρ < 1)
    (ha : Tendsto (fun r : ℝ ↦ u ((r : ℂ) * Complex.unitCircleParam a)) (𝓝[<] 1) (𝓝 (f a))) :
    Tendsto (fun t : ℝ ↦ u (radialCrosscutFn ρ a b t)) (𝓝[>] 0) (𝓝 (f a)) := by
  let g : ℝ → ℝ := fun t ↦ 1 - 3 * (1 - ρ) * t
  have hg : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hg_cont : Continuous g := by dsimp [g]; fun_prop
      have hg0 : g 0 = 1 := by simp [g]
      simpa [hg0] using (hg_cont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : (0 : ℝ) < t := ht
      change 1 - 3 * (1 - ρ) * t < 1
      nlinarith [ht0, hρ1]
  have hcomp := ha.comp hg
  refine hcomp.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 3)] with t ht
  dsimp only [Function.comp_apply, radialCrosscutFn]
  rw [ite_eq_left ht.2.le]

private lemma tendsto_u_comp_radialCrosscutFn_one {u : ℂ → ℂ} {f : ℝ → ℂ}
    {ρ a b : ℝ} (hρ1 : ρ < 1)
    (hb : Tendsto (fun r : ℝ ↦ u ((r : ℂ) * Complex.unitCircleParam b)) (𝓝[<] 1) (𝓝 (f b))) :
    Tendsto (fun t : ℝ ↦ u (radialCrosscutFn ρ a b t)) (𝓝[<] 1) (𝓝 (f b)) := by
  let g : ℝ → ℝ := fun t ↦ ρ + 3 * (1 - ρ) * (t - 2 / 3)
  have hg : Tendsto g (𝓝[<] (1 : ℝ)) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hg_cont : Continuous g := by dsimp [g]; fun_prop
      have h1 : g 1 = 1 := by dsimp [g]; ring
      simpa [h1] using (hg_cont.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht1 : t < 1 := ht
      change ρ + 3 * (1 - ρ) * (t - 2 / 3) < 1
      nlinarith [ht1, hρ1]
  have hcomp := hb.comp hg
  refine hcomp.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (2 / 3 : ℝ) < 1)] with t ht
  have ht1 : ¬ (t ≤ 1 / 3) := by linarith [ht.1]
  have ht2 : ¬ (t ≤ 2 / 3) := by linarith [ht.1]
  dsimp only [Function.comp_apply, radialCrosscutFn]
  rw [ite_eq_right ht1, ite_eq_right ht2]

/-! ### Non-Separation Preservation on the Boundary Set $E$ -/

private noncomputable def pathOfContinuousOnIooFn {p q : ℂ} (g : ℝ → ℂ) (t : unitInterval) : ℂ :=
  if (t : ℝ) = 0 then p
  else if (t : ℝ) = 1 then q
  else g (t : ℝ)

private lemma continuous_pathOfContinuousOnIooFn {p q : ℂ} {g : ℝ → ℂ}
    (hg_cont : ContinuousOn g (Set.Ioo 0 1))
    (hg_0 : Tendsto g (𝓝[>] 0) (𝓝 p)) (hg_1 : Tendsto g (𝓝[<] 1) (𝓝 q)) :
    Continuous (pathOfContinuousOnIooFn (p := p) (q := q) g) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
  · have ht_eq : t = 0 := Subtype.ext ht0.symm
    subst ht_eq
    have hval0 : pathOfContinuousOnIooFn (p := p) (q := q) g 0 = p := by
      simp [pathOfContinuousOnIooFn]
    rw [ContinuousAt, hval0, Metric.tendsto_nhds]
    intro ε hε
    have h0' : ∀ᶠ x : ℝ in 𝓝[>] 0, g x ∈ Metric.ball p ε := hg_0 (Metric.ball_mem_nhds p hε)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h0'
    obtain ⟨δ, hδ_pos, hδ⟩ := h0'
    let η : ℝ := min δ (1 / 2)
    have hη_pos : 0 < η := lt_min hδ_pos (by norm_num)
    rw [Metric.eventually_nhds_iff]
    refine ⟨η, hη_pos, fun t' ht' ↦ ?_⟩
    have ht'_lt : (t' : ℝ) < η := by
      have hd : dist (t' : ℝ) 0 < η := ht'
      rw [Real.dist_eq, sub_zero, abs_of_nonneg t'.2.1] at hd
      exact hd
    rcases eq_or_lt_of_le t'.2.1 with ht'0 | ht'0
    · simp [pathOfContinuousOnIooFn, ← ht'0, hε]
    · have ht'1 : (t' : ℝ) ≠ 1 := by
        linarith [ht'_lt, min_le_right δ (1 / 2)]
      have hmem : pathOfContinuousOnIooFn (p := p) (q := q) g t' = g (t' : ℝ) := by
        simp [pathOfContinuousOnIooFn, ht'0.ne', ht'1]
      rw [hmem]
      refine hδ ?_ ht'0
      rw [Real.dist_eq, sub_zero, abs_of_pos ht'0]
      exact lt_of_lt_of_le ht'_lt (min_le_left _ _)
  · rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
    · have ht_eq : t = 1 := Subtype.ext ht1
      subst ht_eq
      have hval1 : pathOfContinuousOnIooFn (p := p) (q := q) g 1 = q := by
        simp [pathOfContinuousOnIooFn]
      rw [ContinuousAt, hval1, Metric.tendsto_nhds]
      intro ε hε
      have h1' : ∀ᶠ x : ℝ in 𝓝[<] 1, g x ∈ Metric.ball q ε := hg_1 (Metric.ball_mem_nhds q hε)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1'
      obtain ⟨δ, hδ_pos, hδ⟩ := h1'
      let η : ℝ := min δ (1 / 2)
      have hη_pos : 0 < η := lt_min hδ_pos (by norm_num)
      rw [Metric.eventually_nhds_iff]
      refine ⟨η, hη_pos, fun t' ht' ↦ ?_⟩
      have ht'_gt : 1 - η < (t' : ℝ) := by
        have hd : dist (t' : ℝ) 1 < η := ht'
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr t'.2.2)] at hd
        linarith
      rcases eq_or_lt_of_le t'.2.2 with ht'1 | ht'1
      · simp [pathOfContinuousOnIooFn, ht'1, hε]
      · have ht'0 : (t' : ℝ) ≠ 0 := by
          linarith [ht'_gt, min_le_right δ (1 / 2)]
        have hmem : pathOfContinuousOnIooFn (p := p) (q := q) g t' = g (t' : ℝ) := by
          simp [pathOfContinuousOnIooFn, ht'0, ht'1.ne]
        rw [hmem]
        refine hδ ?_ ht'1
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr ht'1)]
        linarith [ht'_gt, min_le_left δ (1 / 2)]
    · have ht_ioo : (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht0, ht1⟩
      have hg_at : ContinuousAt g (t : ℝ) := hg_cont.continuousAt (isOpen_Ioo.mem_nhds ht_ioo)
      have hcomp : ContinuousAt (fun s : unitInterval ↦ g (s : ℝ)) t :=
        hg_at.comp continuous_subtype_val.continuousAt
      refine hcomp.congr ?_
      have hopen : IsOpen {s : unitInterval | (s : ℝ) ∈ Set.Ioo (0 : ℝ) 1} :=
        isOpen_Ioo.preimage continuous_subtype_val
      filter_upwards [hopen.mem_nhds ht_ioo] with s hs
      have hs0 : (s : ℝ) ≠ 0 := hs.1.ne'
      have hs1 : (s : ℝ) ≠ 1 := hs.2.ne
      simp [pathOfContinuousOnIooFn, hs0, hs1]

private noncomputable def pathOfContinuousOnIoo {p q : ℂ} {g : ℝ → ℂ}
    (hg_cont : ContinuousOn g (Set.Ioo 0 1))
    (hg_0 : Tendsto g (𝓝[>] 0) (𝓝 p)) (hg_1 : Tendsto g (𝓝[<] 1) (𝓝 q)) : Path p q where
  toFun := pathOfContinuousOnIooFn g
  continuous_toFun := continuous_pathOfContinuousOnIooFn hg_cont hg_0 hg_1
  source' := by simp [pathOfContinuousOnIooFn]
  target' := by simp [pathOfContinuousOnIooFn]

private lemma pathOfContinuousOnIoo_apply_of_mem_Ioo {p q : ℂ} {g : ℝ → ℂ}
    (hg_cont : ContinuousOn g (Set.Ioo 0 1))
    (hg_0 : Tendsto g (𝓝[>] 0) (𝓝 p)) (hg_1 : Tendsto g (𝓝[<] 1) (𝓝 q))
    {t : unitInterval} (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    pathOfContinuousOnIoo hg_cont hg_0 hg_1 t = g (t : ℝ) := by
  have ht0 : (t : ℝ) ≠ 0 := (show (0 : ℝ) < (t : ℝ) from ht.1).ne'
  have ht1 : (t : ℝ) ≠ 1 := (show (t : ℝ) < 1 from ht.2).ne
  simp [pathOfContinuousOnIoo, pathOfContinuousOnIooFn, ht0, ht1]

private lemma range_pathOfContinuousOnIoo {p q : ℂ} {g : ℝ → ℂ}
    (hg_cont : ContinuousOn g (Set.Ioo 0 1))
    (hg_0 : Tendsto g (𝓝[>] 0) (𝓝 p)) (hg_1 : Tendsto g (𝓝[<] 1) (𝓝 q)) :
    Set.range (pathOfContinuousOnIoo hg_cont hg_0 hg_1) = closure (g '' Set.Ioo 0 1) := by
  let Γ := pathOfContinuousOnIoo hg_cont hg_0 hg_1
  have himg_eq : Γ '' Set.Ioo (0 : unitInterval) 1 = g '' Set.Ioo 0 1 := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(t : ℝ), ⟨ht.1, ht.2⟩,
        (pathOfContinuousOnIoo_apply_of_mem_Ioo hg_cont hg_0 hg_1 ht).symm⟩
    · rintro ⟨x, hx, rfl⟩
      let t : unitInterval := ⟨x, hx.1.le, hx.2.le⟩
      exact ⟨t, ⟨hx.1, hx.2⟩,
        pathOfContinuousOnIoo_apply_of_mem_Ioo hg_cont hg_0 hg_1 ⟨hx.1, hx.2⟩⟩
  have hcl_Ioo : closure (Set.Ioo (0 : unitInterval) 1) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro t
    rw [Metric.mem_closure_iff]
    intro ε hε
    rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
    · let δ : ℝ := min (ε / 2) (1 / 2)
      have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
      have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      refine ⟨⟨δ, hδ0.le, hδ1.le⟩, ⟨hδ0, hδ1⟩, ?_⟩
      change dist (t : ℝ) δ < ε
      rw [← ht0, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hδ0]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
      · let δ : ℝ := min (ε / 2) (1 / 2)
        have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
        have hδ1 : 0 < 1 - δ := by linarith [min_le_right (ε / 2) (1 / 2)]
        refine ⟨⟨1 - δ, hδ1.le, by linarith⟩,
          ⟨Subtype.mk_lt_mk.mpr hδ1, Subtype.mk_lt_mk.mpr (by linarith)⟩, ?_⟩
        change dist (t : ℝ) (1 - δ) < ε
        rw [ht1, Real.dist_eq, show (1 : ℝ) - (1 - δ) = δ by ring, abs_of_pos hδ0]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      · exact ⟨t, ⟨ht0, ht1⟩, by simpa using hε⟩
  refine Subset.antisymm ?_ ?_
  · rw [← Set.image_univ, ← hcl_Ioo, ← himg_eq]
    exact image_closure_subset_closure_image Γ.continuous
  · have hclosed : IsClosed (Set.range Γ) :=
      (isCompact_range Γ.continuous).isClosed
    rw [← himg_eq]
    exact hclosed.closure_subset_iff.mpr (Set.image_subset_range _ _)

private lemma not_curveSeparates_ordered {u : ℂ → ℂ} {f : ℝ → ℂ}
    (hu_cont : ContinuousOn u Complex.openUnitDisk) (hinj : Set.InjOn u Complex.openUnitDisk)
    (himg : u '' Complex.openUnitDisk = Complex.openUnitDisk)
    {ρ₁ ρ₂ a b c d : ℝ} (hρ₁0 : 0 < ρ₁) (hρ₁1 : ρ₁ < 1) (hρ₂0 : 0 < ρ₂) (hρ₂1 : ρ₂ < 1)
    (hdisj : Disjoint (radialCrosscutFn ρ₁ a b '' Set.Icc 0 1)
      (radialCrosscutFn ρ₂ c d '' Set.Icc 0 1))
    (ha : Tendsto (fun r : ℝ ↦ u ((r : ℂ) * Complex.unitCircleParam a)) (𝓝[<] 1) (𝓝 (f a)))
    (hb : Tendsto (fun r : ℝ ↦ u ((r : ℂ) * Complex.unitCircleParam b)) (𝓝[<] 1) (𝓝 (f b)))
    (hc : Tendsto (fun r : ℝ ↦ u ((r : ℂ) * Complex.unitCircleParam c)) (𝓝[<] 1) (𝓝 (f c)))
    (hd : Tendsto (fun r : ℝ ↦ u ((r : ℂ) * Complex.unitCircleParam d)) (𝓝[<] 1) (𝓝 (f d))) :
    ¬ TauCeti.CurveSeparates (sphere (0 : ℂ) 1) (f a) (f b) (f c) (f d) := by
  let g₁ : ℝ → ℂ := fun t ↦ u (radialCrosscutFn ρ₁ a b t)
  let g₂ : ℝ → ℂ := fun t ↦ u (radialCrosscutFn ρ₂ c d t)
  have hg₁_cont : ContinuousOn g₁ (Set.Ioo 0 1) :=
    hu_cont.comp (continuous_radialCrosscutFn ρ₁ a b).continuousOn
      fun t ht ↦ radialCrosscutFn_mem_openUnitDisk_of_mem_Ioo hρ₁0 hρ₁1 ht
  have hg₂_cont : ContinuousOn g₂ (Set.Ioo 0 1) :=
    hu_cont.comp (continuous_radialCrosscutFn ρ₂ c d).continuousOn
      fun t ht ↦ radialCrosscutFn_mem_openUnitDisk_of_mem_Ioo hρ₂0 hρ₂1 ht
  have hg₁_0 : Tendsto g₁ (𝓝[>] 0) (𝓝 (f a)) := tendsto_u_comp_radialCrosscutFn_zero hρ₁1 ha
  have hg₁_1 : Tendsto g₁ (𝓝[<] 1) (𝓝 (f b)) := tendsto_u_comp_radialCrosscutFn_one hρ₁1 hb
  have hg₂_0 : Tendsto g₂ (𝓝[>] 0) (𝓝 (f c)) := tendsto_u_comp_radialCrosscutFn_zero hρ₂1 hc
  have hg₂_1 : Tendsto g₂ (𝓝[<] 1) (𝓝 (f d)) := tendsto_u_comp_radialCrosscutFn_one hρ₂1 hd
  let γ := pathOfContinuousOnIoo hg₁_cont hg₁_0 hg₁_1
  let δ := pathOfContinuousOnIoo hg₂_cont hg₂_0 hg₂_1
  have hfilled_sdiff : filledHull (sphere (0 : ℂ) 1) \ sphere (0 : ℂ) 1 = Complex.openUnitDisk := by
    rw [← TauCeti.jordanInside_def, TauCeti.jordanInside_sphere (0 : ℂ) zero_le_one]
    rfl
  have hγ_sub : γ '' Set.Ioo (0 : unitInterval) 1 ⊆
      filledHull (sphere (0 : ℂ) 1) \ sphere (0 : ℂ) 1 := by
    rw [hfilled_sdiff]
    rintro _ ⟨s, hs, rfl⟩
    rw [pathOfContinuousOnIoo_apply_of_mem_Ioo _ _ _ hs]
    have hs_real : (s : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2⟩
    have hm := radialCrosscutFn_mem_openUnitDisk_of_mem_Ioo (a := a) (b := b) hρ₁0 hρ₁1 hs_real
    exact himg ▸ Set.mem_image_of_mem u hm
  have hδ_sub : δ '' Set.Ioo (0 : unitInterval) 1 ⊆
      filledHull (sphere (0 : ℂ) 1) \ sphere (0 : ℂ) 1 := by
    rw [hfilled_sdiff]
    rintro _ ⟨t, ht, rfl⟩
    rw [pathOfContinuousOnIoo_apply_of_mem_Ioo _ _ _ ht]
    have ht_real : (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2⟩
    have hm := radialCrosscutFn_mem_openUnitDisk_of_mem_Ioo (a := c) (b := d) hρ₂0 hρ₂1 ht_real
    exact himg ▸ Set.mem_image_of_mem u hm
  intro hsep
  have hS_jc := TauCeti.isJordanCurve_sphere (c := (0 : ℂ)) one_pos
  obtain ⟨s, hs, t, ht, hst, _⟩ :=
    hS_jc.exists_mem_Ioo_eq_of_curveSeparates_filledHull_sdiff hsep hγ_sub hδ_sub
  rw [pathOfContinuousOnIoo_apply_of_mem_Ioo _ _ _ hs,
    pathOfContinuousOnIoo_apply_of_mem_Ioo _ _ _ ht] at hst
  have hs_real : (s : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2⟩
  have ht_real : (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2⟩
  have heq_pre : radialCrosscutFn ρ₁ a b s = radialCrosscutFn ρ₂ c d t :=
    hinj (radialCrosscutFn_mem_openUnitDisk_of_mem_Ioo (a := a) (b := b) hρ₁0 hρ₁1 hs_real)
      (radialCrosscutFn_mem_openUnitDisk_of_mem_Ioo (a := c) (b := d) hρ₂0 hρ₂1 ht_real) hst
  exact Set.disjoint_left.mp hdisj
    ⟨s, Set.Ioo_subset_Icc_self hs_real, rfl⟩
    ⟨t, Set.Ioo_subset_Icc_self ht_real, heq_pre.symm⟩

/-- Non-separation transfer under radial limits: if four points $a, b, c, d \in \mathbb{R}$ have
pairwise distinct radial boundary limits $f(a), f(b), f(c), f(d)$ and their basepoints
$e^{ia}, e^{ib}$ do not separate $e^{ic}, e^{id}$ on the unit circle, then $f(a), f(b)$ do not
separate $f(c), f(d)$ on the unit circle. -/
theorem not_curveSeparates_boundary_of_not_curveSeparates {u : ℂ → ℂ} {f : ℝ → ℂ}
    (hu_cont : ContinuousOn u Complex.openUnitDisk) (hinj : Set.InjOn u Complex.openUnitDisk)
    (himg : u '' Complex.openUnitDisk = Complex.openUnitDisk)
    (hf_per : Function.Periodic f (2 * Real.pi))
    {a b c d : ℝ}
    (ha : Tendsto (fun r : ℝ ↦ u ((r : ℂ) * Complex.unitCircleParam a)) (𝓝[<] 1) (𝓝 (f a)))
    (hb : Tendsto (fun r : ℝ ↦ u ((r : ℂ) * Complex.unitCircleParam b)) (𝓝[<] 1) (𝓝 (f b)))
    (hc : Tendsto (fun r : ℝ ↦ u ((r : ℂ) * Complex.unitCircleParam c)) (𝓝[<] 1) (𝓝 (f c)))
    (hd : Tendsto (fun r : ℝ ↦ u ((r : ℂ) * Complex.unitCircleParam d)) (𝓝[<] 1) (𝓝 (f d)))
    (hab_ne : f a ≠ f b) (hac_ne : f a ≠ f c) (had_ne : f a ≠ f d)
    (hbc_ne : f b ≠ f c) (hbd_ne : f b ≠ f d) (hcd_ne : f c ≠ f d)
    (hnot : ¬ TauCeti.CurveSeparates (sphere (0 : ℂ) 1)
      (Complex.unitCircleParam a) (Complex.unitCircleParam b)
      (Complex.unitCircleParam c) (Complex.unitCircleParam d)) :
    ¬ TauCeti.CurveSeparates (sphere (0 : ℂ) 1) (f a) (f b) (f c) (f d) := by
  obtain ⟨kb, hkb⟩ := exists_shift_mem_Ico (a := a) b
  obtain ⟨kc, hkc⟩ := exists_shift_mem_Ico (a := a) c
  obtain ⟨kd, hkd⟩ := exists_shift_mem_Ico (a := a) d
  let b' := b + (kb : ℝ) * (2 * Real.pi)
  let c' := c + (kc : ℝ) * (2 * Real.pi)
  let d' := d + (kd : ℝ) * (2 * Real.pi)
  have hfb : f b' = f b := periodic_add_int_mul hf_per b kb
  have hfc : f c' = f c := periodic_add_int_mul hf_per c kc
  have hfd : f d' = f d := periodic_add_int_mul hf_per d kd
  have hub : Complex.unitCircleParam b' = Complex.unitCircleParam b :=
    unitCircleParam_add_int_mul_two_pi b kb
  have huc : Complex.unitCircleParam c' = Complex.unitCircleParam c :=
    unitCircleParam_add_int_mul_two_pi c kc
  have hud : Complex.unitCircleParam d' = Complex.unitCircleParam d :=
    unitCircleParam_add_int_mul_two_pi d kd
  have hlim (x : ℝ) (k : ℤ)
      (hx : Tendsto (fun r : ℝ ↦ u ((r : ℂ) * Complex.unitCircleParam x)) (𝓝[<] 1) (𝓝 (f x))) :
      Tendsto (fun r : ℝ ↦ u ((r : ℂ) * Complex.unitCircleParam (x + (k : ℝ) * (2 * Real.pi))))
        (𝓝[<] 1) (𝓝 (f (x + (k : ℝ) * (2 * Real.pi)))) := by
    rw [unitCircleParam_add_int_mul_two_pi, periodic_add_int_mul hf_per]
    exact hx
  have hb' : Tendsto (fun r : ℝ ↦ u ((r : ℂ) * Complex.unitCircleParam b')) (𝓝[<] 1) (𝓝 (f b')) :=
    hlim b kb hb
  have hc' : Tendsto (fun r : ℝ ↦ u ((r : ℂ) * Complex.unitCircleParam c')) (𝓝[<] 1) (𝓝 (f c')) :=
    hlim c kc hc
  have hd' : Tendsto (fun r : ℝ ↦ u ((r : ℂ) * Complex.unitCircleParam d')) (𝓝[<] 1) (𝓝 (f d')) :=
    hlim d kd hd
  have hne_of_f {x y : ℝ} (hxy : f x ≠ f y)
      (hx : Tendsto (fun r : ℝ ↦ u ((r : ℂ) * Complex.unitCircleParam x)) (𝓝[<] 1) (𝓝 (f x)))
      (hy : Tendsto (fun r : ℝ ↦ u ((r : ℂ) * Complex.unitCircleParam y)) (𝓝[<] 1) (𝓝 (f y))) :
      x ≠ y := by
    rintro rfl
    exact hxy (tendsto_nhds_unique hx hy)
  have hab_lt : a < b' := lt_of_le_of_ne hkb.1 (hne_of_f (hfb.symm ▸ hab_ne) ha hb')
  have hac_lt : a < c' := lt_of_le_of_ne hkc.1 (hne_of_f (hfc.symm ▸ hac_ne) ha hc')
  have had_lt : a < d' := lt_of_le_of_ne hkd.1 (hne_of_f (hfd.symm ▸ had_ne) ha hd')
  have hcb_ne : c' ≠ b' := hne_of_f (by rw [hfc, hfb]; exact hbc_ne.symm) hc' hb'
  have hdb_ne : d' ≠ b' := hne_of_f (by rw [hfd, hfb]; exact hbd_ne.symm) hd' hb'
  have hcd_ne' : c' ≠ d' := hne_of_f (by rw [hfc, hfd]; exact hcd_ne) hc' hd'
  have hnot' : ¬ TauCeti.CurveSeparates (sphere (0 : ℂ) 1)
      (Complex.unitCircleParam a) (Complex.unitCircleParam b')
      (Complex.unitCircleParam c') (Complex.unitCircleParam d') := by
    simpa [hub, huc, hud] using hnot
  rw [curveSeparates_sphere_unitCircleParam_iff hab_lt hkb.2 ⟨hac_lt, hkc.2⟩ ⟨had_lt, hkd.2⟩
    hcb_ne hdb_ne] at hnot'
  have hcases : (c' ∈ Set.Ioo a b' ∧ d' ∈ Set.Ioo a b') ∨
      (c' ∈ Set.Ioo b' (a + 2 * Real.pi) ∧ d' ∈ Set.Ioo b' (a + 2 * Real.pi)) := by
    rcases lt_or_gt_of_ne hcb_ne with hc1 | hc2
    · rcases lt_or_gt_of_ne hdb_ne with hd1 | hd2
      · exact Or.inl ⟨⟨hac_lt, hc1⟩, ⟨had_lt, hd1⟩⟩
      · exact False.elim (hnot' (Or.inl ⟨⟨hac_lt, hc1⟩, ⟨hd2, hkd.2⟩⟩))
    · rcases lt_or_gt_of_ne hdb_ne with hd1 | hd2
      · exact False.elim (hnot' (Or.inr ⟨⟨had_lt, hd1⟩, ⟨hc2, hkc.2⟩⟩))
      · exact Or.inr ⟨⟨hc2, hkc.2⟩, ⟨hd2, hkd.2⟩⟩
  rw [← hfb, ← hfc, ← hfd]
  rcases hcases with ⟨hc1, hd1⟩ | ⟨hc2, hd2⟩
  · rcases lt_or_gt_of_ne hcd_ne' with hcd_lt | hdc_lt
    · exact not_curveSeparates_ordered hu_cont hinj himg (ρ₁ := (1 / 3 : ℝ)) (ρ₂ := (2 / 3 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (radialCrosscutFn_disjoint_of_nested (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) hc1.1 hcd_lt hd1.2 hkb.2)
        ha hb' hc' hd'
    · rw [TauCeti.curveSeparates_swap_right]
      exact not_curveSeparates_ordered hu_cont hinj himg (ρ₁ := (1 / 3 : ℝ)) (ρ₂ := (2 / 3 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (radialCrosscutFn_disjoint_of_nested (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) hd1.1 hdc_lt hc1.2 hkb.2)
        ha hb' hd' hc'
  · have harc_disj : ∀ x y : ℝ, b' < x → x < y → y < a + 2 * Real.pi →
        ∀ φ₁ ∈ Set.Icc a b', ∀ φ₂ ∈ Set.Icc x y,
          Complex.unitCircleParam φ₁ ≠ Complex.unitCircleParam φ₂ := by
      intro x y hbx _ hya φ₁ h1 φ₂ h2 hφ
      have h2' : φ₂ ∈ Set.Ioo a (a + 2 * Real.pi) :=
        ⟨hab_lt.trans (hbx.trans_le h2.1), h2.2.trans_lt hya⟩
      have hφeq := unitCircleParam_injOn_Ico a ⟨h1.1, h1.2.trans_lt hkb.2⟩
        ⟨h2'.1.le, h2'.2⟩ hφ
      linarith [h1.2, hbx, h2.1]
    rcases lt_or_gt_of_ne hcd_ne' with hcd_lt | hdc_lt
    · exact not_curveSeparates_ordered hu_cont hinj himg (ρ₁ := (1 / 2 : ℝ)) (ρ₂ := (1 / 2 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (radialCrosscutFn_disjoint_of_disjoint_arc (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) hab_lt hcd_lt (harc_disj c' d' hc2.1 hcd_lt hd2.2))
        ha hb' hc' hd'
    · rw [TauCeti.curveSeparates_swap_right]
      exact not_curveSeparates_ordered hu_cont hinj himg (ρ₁ := (1 / 2 : ℝ)) (ρ₂ := (1 / 2 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (radialCrosscutFn_disjoint_of_disjoint_arc (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) hab_lt hdc_lt (harc_disj d' c' hd2.1 hdc_lt hc2.2))
        ha hb' hd' hc'

/-! ### Interval Constancy Lemma via Planar Crosscut Splitting -/

/-- Interval constancy lemma: if $a < b < a + 2\pi$ both have radial limits $f(a) = f(b) = w$
along $u$, then either $f(\varphi) = w$ for every $\varphi \in (a, b) \cap E$ or $f(\varphi) = w$
for every $\varphi \in (b, a + 2\pi) \cap E$. -/
theorem interval_constancy_of_eq {u : ℂ → ℂ} {f : ℝ → ℂ}
    (hu_cont : ContinuousOn u Complex.openUnitDisk) (hinj : Set.InjOn u Complex.openUnitDisk)
    (himg : u '' Complex.openUnitDisk = Complex.openUnitDisk)
    (hf_norm : ∀ θ : ℝ, ‖f θ‖ = 1)
    {E : Set ℝ}
    (hE : ∀ θ ∈ E, Tendsto (fun r : ℝ ↦ u ((r : ℂ) * Complex.unitCircleParam θ)) (𝓝[<] 1)
      (𝓝 (f θ)))
    {a b : ℝ} (ha : a ∈ E) (hb : b ∈ E) (hab : a < b) (hba : b < a + 2 * Real.pi)
    (hfab : f a = f b) :
    (∀ φ ∈ Set.Ioo a b ∩ E, f φ = f a) ∨
      (∀ φ ∈ Set.Ioo b (a + 2 * Real.pi) ∩ E, f φ = f a) := by
  let w := f a
  have hw_sphere : w ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact hf_norm a
  have hba2 : b - a < 2 * Real.pi := by linarith
  have hba2' : a + 2 * Real.pi - b < 2 * Real.pi := by linarith
  let ρ : ℝ := 1 / 2
  have hρ0 : (0 : ℝ) < ρ := by norm_num
  have hρ1 : ρ < 1 := by norm_num
  let g : ℝ → ℂ := fun t ↦ u (radialCrosscutFn ρ a b t)
  have hg_cont : ContinuousOn g (Set.Ioo 0 1) :=
    hu_cont.comp (continuous_radialCrosscutFn ρ a b).continuousOn
      fun t ht ↦ radialCrosscutFn_mem_openUnitDisk_of_mem_Ioo hρ0 hρ1 ht
  have hg_inj : Set.InjOn g (Set.Ioo 0 1) := by
    intro s hs t ht hst
    exact injOn_radialCrosscutFn_Icc hρ0 hρ1 hab hba2 (Set.Ioo_subset_Icc_self hs)
      (Set.Ioo_subset_Icc_self ht)
      (hinj (radialCrosscutFn_mem_openUnitDisk_of_mem_Ioo hρ0 hρ1 hs)
        (radialCrosscutFn_mem_openUnitDisk_of_mem_Ioo hρ0 hρ1 ht) hst)
  have hg_0 : Tendsto g (𝓝[>] 0) (𝓝 w) := tendsto_u_comp_radialCrosscutFn_zero hρ1 (hE a ha)
  have hg_1 : Tendsto g (𝓝[<] 1) (𝓝 w) := by
    simpa [w, hfab] using tendsto_u_comp_radialCrosscutFn_one hρ1 (hE b hb)
  have hw_notMem : w ∉ g '' Set.Ioo 0 1 := by
    rintro ⟨t, ht, hgt⟩
    have hmem : g t ∈ Complex.openUnitDisk :=
      himg ▸ Set.mem_image_of_mem u (radialCrosscutFn_mem_openUnitDisk_of_mem_Ioo hρ0 hρ1 ht)
    rw [hgt, Complex.mem_openUnitDisk_iff] at hmem
    have : ‖w‖ = 1 := hf_norm a
    linarith
  let C : Set ℂ := closure (g '' Set.Ioo 0 1)
  have hC : TauCeti.IsJordanCurve C :=
    TauCeti.Path.isJordanCurve_closure_image_Ioo zero_lt_one hg_cont hg_inj hg_0 hg_1 hw_notMem
  let Γ := pathOfContinuousOnIoo hg_cont hg_0 hg_1
  have hC_eq_range : C = Set.range Γ :=
    (range_pathOfContinuousOnIoo hg_cont hg_0 hg_1).symm
  have hΓ_sub_disk : Γ '' Set.Ioo (0 : unitInterval) 1 ⊆ Complex.openUnitDisk := by
    rintro _ ⟨t, ht, rfl⟩
    rw [pathOfContinuousOnIoo_apply_of_mem_Ioo _ _ _ ht]
    exact himg ▸ Set.mem_image_of_mem u
      (radialCrosscutFn_mem_openUnitDisk_of_mem_Ioo hρ0 hρ1 ⟨ht.1, ht.2⟩)
  have hC_sub_closed : C ⊆ closedBall (0 : ℂ) 1 := by
    have hg_sub : g '' Set.Ioo 0 1 ⊆ closedBall (0 : ℂ) 1 := by
      rintro _ ⟨t, ht, rfl⟩
      have hmem : g t ∈ Complex.openUnitDisk := himg ▸ Set.mem_image_of_mem u
        (radialCrosscutFn_mem_openUnitDisk_of_mem_Ioo hρ0 hρ1 ht)
      exact ball_subset_closedBall hmem
    exact isClosed_closedBall.closure_subset_iff.mpr hg_sub
  have hfilled_sphere : filledHull (sphere (0 : ℂ) 1) = closedBall (0 : ℂ) 1 := by
    rw [← TauCeti.jordanInside_union_self, TauCeti.jordanInside_sphere (0 : ℂ) zero_le_one]
    exact ball_union_sphere
  have hfilledC_sub : filledHull C ⊆ closedBall (0 : ℂ) 1 := by
    rw [← hfilled_sphere]
    exact TauCeti.subset_filledHull_iff.mp (hfilled_sphere.symm ▸ hC_sub_closed)
  have hjordanInsideC_sub : TauCeti.jordanInside C ⊆ Complex.openUnitDisk := by
    change TauCeti.jordanInside C ⊆ ball (0 : ℂ) 1
    rw [← interior_closedBall (0 : ℂ) (one_ne_zero : (1 : ℝ) ≠ 0)]
    exact hC.isOpen_jordanInside.subset_interior_iff.mpr
      ((TauCeti.jordanInside_subset_filledHull C).trans hfilledC_sub)
  have hC_inter_sphere : C ∩ sphere (0 : ℂ) 1 ⊆ {w} := by
    rintro z ⟨hzC, hzs⟩
    rw [hC_eq_range] at hzC
    obtain ⟨t, rfl⟩ := hzC
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [Γ]
    · rcases eq_or_ne t 1 with rfl | ht1
      · simp [Γ]
      · have ht_ioo : t ∈ Set.Ioo (0 : unitInterval) 1 :=
          ⟨lt_of_le_of_ne t.2.1 ht0.symm, lt_of_le_of_ne t.2.2 ht1⟩
        have hdisk := hΓ_sub_disk ⟨t, ht_ioo, rfl⟩
        rw [Complex.mem_openUnitDisk_iff] at hdisk
        rw [mem_sphere_zero_iff_norm] at hzs
        linarith
  have hfilledC_inter_sphere : filledHull C ∩ sphere (0 : ℂ) 1 ⊆ {w} := by
    rintro z ⟨hzH, hzs⟩
    have hzC : z ∈ C := by
      by_contra hz_notC
      have hdisk := hjordanInsideC_sub (TauCeti.mem_jordanInside_iff.mpr ⟨hzH, hz_notC⟩)
      rw [Complex.mem_openUnitDisk_iff] at hdisk
      rw [mem_sphere_zero_iff_norm] at hzs
      linarith
    exact hC_inter_sphere ⟨hzC, hzs⟩
  let p := Complex.unitCircleParam a
  let q := Complex.unitCircleParam b
  let α₁ : Path p q :=
    ⟨⟨fun t : unitInterval ↦ Complex.unitCircleParam (a + (t : ℝ) * (b - a)),
      Complex.continuous_unitCircleParam.comp (by fun_prop)⟩, by simp [p], by simp [q]⟩
  let α₂ : Path p q :=
    ⟨⟨fun t : unitInterval ↦ Complex.unitCircleParam (a - (t : ℝ) * (a + 2 * Real.pi - b)),
      Complex.continuous_unitCircleParam.comp (by fun_prop)⟩, by simp [p], by
        dsimp [q]
        rw [show a - (1 : ℝ) * (a + 2 * Real.pi - b) = b - 2 * Real.pi by ring,
          unitCircleParam_sub_two_pi]⟩
  let γ₀ : Path p q :=
    ⟨⟨fun t : unitInterval ↦ radialCrosscutFn ρ a b (t : ℝ),
      (continuous_radialCrosscutFn ρ a b).comp continuous_subtype_val⟩,
      by simp [p, radialCrosscutFn_zero], by simp [q, radialCrosscutFn_one]⟩
  have hα₁_inj : Function.Injective α₁ := by
    intro s t hst
    have hlin := unitCircleParam_injOn_Icc hba2
      ⟨by nlinarith [s.2.1, hab], by nlinarith [s.2.2, hab]⟩
      ⟨by nlinarith [t.2.1, hab], by nlinarith [t.2.2, hab]⟩ hst
    have hmul : (s : ℝ) * (b - a) = (t : ℝ) * (b - a) := by linarith
    exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.mpr hab.ne') hmul)
  have hα₂_inj : Function.Injective α₂ := by
    intro s t hst
    have hlin := unitCircleParam_injOn_Icc (show a - (b - 2 * Real.pi) < 2 * Real.pi by linarith)
      (a := b - 2 * Real.pi) (b := a)
      ⟨by nlinarith [s.2.2, hba], by nlinarith [s.2.1, hba]⟩
      ⟨by nlinarith [t.2.2, hba], by nlinarith [t.2.1, hba]⟩ hst
    have hmul : (s : ℝ) * (a + 2 * Real.pi - b) = (t : ℝ) * (a + 2 * Real.pi - b) := by linarith
    exact Subtype.ext (mul_right_cancel₀ (by linarith) hmul)
  have hγ₀_inj : Function.Injective γ₀ := fun s t hst ↦
    Subtype.ext (injOn_radialCrosscutFn_Icc hρ0 hρ1 hab hba2 s.2 t.2 hst)
  have hγ₀_Ioo : γ₀ '' Set.Ioo (0 : unitInterval) 1 ⊆ Complex.openUnitDisk := by
    rintro _ ⟨t, ht, rfl⟩
    exact radialCrosscutFn_mem_openUnitDisk_of_mem_Ioo hρ0 hρ1 ⟨ht.1, ht.2⟩
  have hα₁_range : Set.range α₁ = Complex.unitCircleParam '' Set.Icc a b := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨a + (t : ℝ) * (b - a), ⟨by nlinarith [t.2.1, hab], by nlinarith [t.2.2, hab]⟩, rfl⟩
    · rintro ⟨φ, hφ, rfl⟩
      have hmem : (φ - a) / (b - a) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hφ.1) (sub_pos.mpr hab).le,
          (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hφ.2 a)⟩
      refine ⟨⟨(φ - a) / (b - a), hmem⟩, ?_⟩
      simp [α₁, (sub_pos.mpr hab).ne']
  have hα₂_range : Set.range α₂ = Complex.unitCircleParam '' Set.Icc b (a + 2 * Real.pi) := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨a + 2 * Real.pi - (t : ℝ) * (a + 2 * Real.pi - b),
        ⟨by nlinarith [t.2.2, hba], by nlinarith [t.2.1, hba]⟩, ?_⟩
      dsimp [α₂]
      rw [show a + 2 * Real.pi - (t : ℝ) * (a + 2 * Real.pi - b) =
        (a - (t : ℝ) * (a + 2 * Real.pi - b)) + 2 * Real.pi by ring,
        unitCircleParam_add_two_pi]
    · rintro ⟨φ, hφ, rfl⟩
      have hden : 0 < a + 2 * Real.pi - b := by linarith
      have hmem : (a + 2 * Real.pi - φ) / (a + 2 * Real.pi - b) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hφ.2]) hden.le, (div_le_one hden).mpr (by linarith [hφ.1])⟩
      refine ⟨⟨(a + 2 * Real.pi - φ) / (a + 2 * Real.pi - b), hmem⟩, ?_⟩
      dsimp [α₂]
      rw [show a - (a + 2 * Real.pi - φ) / (a + 2 * Real.pi - b) * (a + 2 * Real.pi - b) =
        φ - 2 * Real.pi by rw [div_mul_cancel₀ _ hden.ne']; ring,
        unitCircleParam_sub_two_pi]
  have hinter_sphere : Set.range α₁ ∩ Set.range α₂ = {p, q} := by
    rw [hα₁_range, hα₂_range]
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨⟨s, hs, rfl⟩, ⟨t, ht, hst⟩⟩
      obtain ⟨m, hm⟩ := (unitCircleParam_eq_iff s t).mp hst.symm
      have hm_bd : -2 * Real.pi ≤ (m : ℝ) * (2 * Real.pi) ∧ (m : ℝ) * (2 * Real.pi) ≤ 0 := by
        constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2]
      have hm_int : m = -1 ∨ m = 0 := by
        have hm1 : (-1 : ℝ) ≤ m := by nlinarith [Real.two_pi_pos]
        have hm2 : (m : ℝ) ≤ 0 := by nlinarith [Real.two_pi_pos]
        have h1 : (-1 : ℤ) ≤ m := by exact_mod_cast hm1
        have h2 : m ≤ (0 : ℤ) := by exact_mod_cast hm2
        omega
      rcases hm_int with rfl | rfl
      · have : s = a := by push_cast at hm; linarith [hs.1, ht.2]
        rw [this]; exact Or.inl rfl
      · have : s = b := by push_cast at hm; linarith [hs.2, ht.1]
        rw [this]; exact Or.inr rfl
    · rintro z (rfl | rfl)
      · exact ⟨⟨a, ⟨le_rfl, hab.le⟩, rfl⟩,
          ⟨a + 2 * Real.pi, ⟨hba.le, le_rfl⟩, unitCircleParam_add_two_pi a⟩⟩
      · exact ⟨⟨b, ⟨hab.le, le_rfl⟩, rfl⟩, ⟨b, ⟨le_rfl, hba.le⟩, rfl⟩⟩
  have hinter_crosscut (α : Path p q) (hα_sphere : Set.range α ⊆ sphere (0 : ℂ) 1) :
      Set.range α ∩ Set.range γ₀ = {p, q} := by
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨hzα, ⟨t, rfl⟩⟩
      rcases eq_or_ne t 0 with rfl | ht0
      · simp [γ₀, p]
      · rcases eq_or_ne t 1 with rfl | ht1
        · simp [γ₀, q]
        · have ht_ioo : t ∈ Set.Ioo (0 : unitInterval) 1 :=
            ⟨lt_of_le_of_ne t.2.1 ht0.symm, lt_of_le_of_ne t.2.2 ht1⟩
          have h1 := hγ₀_Ioo ⟨t, ht_ioo, rfl⟩
          have h2 := hα_sphere hzα
          rw [Complex.mem_openUnitDisk_iff] at h1
          rw [mem_sphere_zero_iff_norm] at h2
          linarith
    · rintro z (rfl | rfl)
      · exact ⟨⟨0, α.source⟩, ⟨0, γ₀.source⟩⟩
      · exact ⟨⟨1, α.target⟩, ⟨1, γ₀.target⟩⟩
  have hα₁_sphere : Set.range α₁ ⊆ sphere (0 : ℂ) 1 := by
    rintro _ ⟨t, rfl⟩; exact unitCircleParam_mem_sphere _
  have hα₂_sphere : Set.range α₂ ⊆ sphere (0 : ℂ) 1 := by
    rintro _ ⟨t, rfl⟩; exact unitCircleParam_mem_sphere _
  have htriad : TauCeti.IsThetaTriad α₁ γ₀ α₂ :=
    TauCeti.isThetaTriad_iff.mpr ⟨hα₁_inj, hγ₀_inj, hα₂_inj, hinter_crosscut α₁ hα₁_sphere,
      (Set.inter_comm _ _).trans (hinter_crosscut α₂ hα₂_sphere), hinter_sphere⟩
  have houter_eq : Set.range α₁ ∪ Set.range α₂ = sphere (0 : ℂ) 1 := by
    rw [hα₁_range, hα₂_range, ← Set.image_union, Set.Icc_union_Icc_eq_Icc hab.le hba.le,
      ← sphere_zero_one_eq_image_Icc a]
  have hcross : γ₀ '' Set.Ioo (0 : unitInterval) 1 ⊆
      filledHull (Set.range α₁ ∪ Set.range α₂) \ (Set.range α₁ ∪ Set.range α₂) := by
    rw [houter_eq, hfilled_sphere]
    rintro z hz
    have hdisk := hγ₀_Ioo hz
    exact ⟨ball_subset_closedBall hdisk, fun hzs ↦ by
      rw [Complex.mem_openUnitDisk_iff] at hdisk
      rw [mem_sphere_zero_iff_norm] at hzs
      linarith⟩
  let L := TauCeti.jordanInside (Set.range α₁ ∪ Set.range γ₀)
  let R := TauCeti.jordanInside (Set.range α₂ ∪ Set.range γ₀)
  have hsplit : Complex.openUnitDisk \ Set.range γ₀ = L ∪ R := by
    have hs := htriad.inside_sdiff_range_eq_union_of_crosscut hcross
    rw [houter_eq, hfilled_sphere,
      show closedBall (0 : ℂ) 1 \ sphere (0 : ℂ) 1 = Complex.openUnitDisk by
        ext z; simp [Complex.mem_openUnitDisk_iff],
      ← TauCeti.jordanInside_def, ← TauCeti.jordanInside_def] at hs
    exact hs
  have hL_conn : IsConnected L := htriad.isJordanCurve_union_left.isConnected_jordanInside
  have hR_conn : IsConnected R := htriad.symm₂₃.isJordanCurve_union_mid.isConnected_jordanInside
  have huL_sub : u '' L ⊆ Cᶜ := by
    rintro _ ⟨x, hxL, rfl⟩ hzC
    have hx_sdiff : x ∈ Complex.openUnitDisk \ Set.range γ₀ := hsplit ▸ Or.inl hxL
    have hx_disk : x ∈ Complex.openUnitDisk := hx_sdiff.1
    rw [hC_eq_range] at hzC
    obtain ⟨t, ht⟩ := hzC
    rcases eq_or_ne t 0 with rfl | ht0
    · have ht0 : Γ 0 = w := Γ.source
      have : ‖u x‖ = 1 := by rw [← ht, ht0]; exact hf_norm a
      have hdisk := himg ▸ Set.mem_image_of_mem u hx_disk
      rw [Complex.mem_openUnitDisk_iff] at hdisk; linarith
    · rcases eq_or_ne t 1 with rfl | ht1
      · have ht1 : Γ 1 = w := Γ.target
        have : ‖u x‖ = 1 := by rw [← ht, ht1]; exact hf_norm a
        have hdisk := himg ▸ Set.mem_image_of_mem u hx_disk
        rw [Complex.mem_openUnitDisk_iff] at hdisk; linarith
      · have ht_ioo : t ∈ Set.Ioo (0 : unitInterval) 1 :=
          ⟨lt_of_le_of_ne t.2.1 ht0.symm, lt_of_le_of_ne t.2.2 ht1⟩
        rw [pathOfContinuousOnIoo_apply_of_mem_Ioo _ _ _ ht_ioo] at ht
        have hgt_disk := radialCrosscutFn_mem_openUnitDisk_of_mem_Ioo (a := a) (b := b)
          hρ0 hρ1 ⟨ht_ioo.1, ht_ioo.2⟩
        have hxeq : x = γ₀ t := hinj hx_disk hgt_disk ht.symm
        exact hx_sdiff.2 ⟨t, hxeq.symm⟩
  have huR_sub : u '' R ⊆ Cᶜ := by
    rintro _ ⟨x, hxR, rfl⟩ hzC
    have hx_sdiff : x ∈ Complex.openUnitDisk \ Set.range γ₀ := hsplit ▸ Or.inr hxR
    have hx_disk : x ∈ Complex.openUnitDisk := hx_sdiff.1
    rw [hC_eq_range] at hzC
    obtain ⟨t, ht⟩ := hzC
    rcases eq_or_ne t 0 with rfl | ht0
    · have ht0 : Γ 0 = w := Γ.source
      have : ‖u x‖ = 1 := by rw [← ht, ht0]; exact hf_norm a
      have hdisk := himg ▸ Set.mem_image_of_mem u hx_disk
      rw [Complex.mem_openUnitDisk_iff] at hdisk; linarith
    · rcases eq_or_ne t 1 with rfl | ht1
      · have ht1 : Γ 1 = w := Γ.target
        have : ‖u x‖ = 1 := by rw [← ht, ht1]; exact hf_norm a
        have hdisk := himg ▸ Set.mem_image_of_mem u hx_disk
        rw [Complex.mem_openUnitDisk_iff] at hdisk; linarith
      · have ht_ioo : t ∈ Set.Ioo (0 : unitInterval) 1 :=
          ⟨lt_of_le_of_ne t.2.1 ht0.symm, lt_of_le_of_ne t.2.2 ht1⟩
        rw [pathOfContinuousOnIoo_apply_of_mem_Ioo _ _ _ ht_ioo] at ht
        have hgt_disk := radialCrosscutFn_mem_openUnitDisk_of_mem_Ioo (a := a) (b := b)
          hρ0 hρ1 ⟨ht_ioo.1, ht_ioo.2⟩
        have hxeq : x = γ₀ t := hinj hx_disk hgt_disk ht.symm
        exact hx_sdiff.2 ⟨t, hxeq.symm⟩
  have hL_sub_disk : L ⊆ Complex.openUnitDisk := fun x hx ↦
    (show x ∈ Complex.openUnitDisk \ Set.range γ₀ by rw [hsplit]; exact Or.inl hx).1
  have hR_sub_disk : R ⊆ Complex.openUnitDisk := fun x hx ↦
    (show x ∈ Complex.openUnitDisk \ Set.range γ₀ by rw [hsplit]; exact Or.inr hx).1
  have huL_conn : IsPreconnected (u '' L) :=
    hL_conn.isPreconnected.image u (hu_cont.mono hL_sub_disk)
  have huR_conn : IsPreconnected (u '' R) :=
    hR_conn.isPreconnected.image u (hu_cont.mono hR_sub_disk)
  have huL_split := hC.subset_jordanInside_or_jordanOutside huL_conn
    (disjoint_compl_left.mono_left huL_sub)
  have huR_split := hC.subset_jordanInside_or_jordanOutside huR_conn
    (disjoint_compl_left.mono_left huR_sub)
  have hLR_in : u '' L ⊆ TauCeti.jordanInside C ∨ u '' R ⊆ TauCeti.jordanInside C := by
    by_contra! hboth
    rcases huL_split with hL_in | hL_out
    · exact hboth.1 hL_in
    · rcases huR_split with hR_in | hR_out
      · exact hboth.2 hR_in
      · obtain ⟨z₀, hz₀⟩ := hC.jordanInside_nonempty
        have hz₀_disk : z₀ ∈ Complex.openUnitDisk := hjordanInsideC_sub hz₀
        obtain ⟨x₀, hx₀_disk, rfl⟩ := himg ▸ hz₀_disk
        have hx₀_not_γ : x₀ ∉ Set.range γ₀ := by
          rintro ⟨t, rfl⟩
          rcases eq_or_ne t 0 with rfl | ht0
          · have : ‖γ₀ 0‖ = 1 := by rw [γ₀.source]; exact Complex.norm_unitCircleParam a
            rw [Complex.mem_openUnitDisk_iff] at hx₀_disk; linarith
          · rcases eq_or_ne t 1 with rfl | ht1
            · have : ‖γ₀ 1‖ = 1 := by rw [γ₀.target]; exact Complex.norm_unitCircleParam b
              rw [Complex.mem_openUnitDisk_iff] at hx₀_disk; linarith
            · have ht_ioo : t ∈ Set.Ioo (0 : unitInterval) 1 :=
                ⟨lt_of_le_of_ne t.2.1 ht0.symm, lt_of_le_of_ne t.2.2 ht1⟩
              have hC_mem : u (γ₀ t) ∈ C := by
                rw [hC_eq_range]
                refine ⟨t, ?_⟩
                rw [pathOfContinuousOnIoo_apply_of_mem_Ioo _ _ _ ht_ioo]
                rfl
              exact (TauCeti.mem_jordanInside_iff.mp hz₀).2 hC_mem
        have hx₀_LR : x₀ ∈ L ∪ R := by rw [← hsplit]; exact ⟨hx₀_disk, hx₀_not_γ⟩
        rcases hx₀_LR with hx₀L | hx₀R
        · exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside C) hz₀
            (hL_out ⟨x₀, hx₀L, rfl⟩)
        · exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside C) hz₀
            (hR_out ⟨x₀, hx₀R, rfl⟩)
  have hJC₁ : TauCeti.IsJordanCurve (Set.range α₁ ∪ Set.range γ₀) :=
    htriad.isJordanCurve_union_left
  have hJC₂ : TauCeti.IsJordanCurve (Set.range α₂ ∪ Set.range γ₀) :=
    htriad.symm₂₃.isJordanCurve_union_mid
  have hnot_gamma : ∀ {φ : ℝ}, Complex.unitCircleParam φ ≠ p →
      Complex.unitCircleParam φ ≠ q → ∀ {r : ℝ}, 1 / 2 < r →
      (r : ℂ) * Complex.unitCircleParam φ ∉ Set.range γ₀ := by
    intro φ hφa hφb r hr12 ⟨t, ht_eq⟩
    obtain ⟨r₁, φ₁, hr₁ρ, _, _, hrep₁, h1t, h2t, h3t⟩ :=
      radialCrosscutFn_mem_polar hρ0 hρ1 hab t.2
    obtain ⟨hr_eq, harg_eq⟩ := eq_of_real_mul_unitCircleParam_eq (by linarith)
      (hρ0.trans_le hr₁ρ) (ht_eq.symm.trans hrep₁)
    by_cases ht1 : (t : ℝ) ≤ 1 / 3
    · exact hφa (harg_eq.trans (by rw [(h1t ht1).1]))
    · by_cases ht2 : (t : ℝ) ≤ 2 / 3
      · have hr_val : r₁ = 1 / 2 := (h2t (lt_of_not_ge ht1) ht2).1
        linarith [hr12, hr_eq, hr_val]
      · exact hφb (harg_eq.trans (by rw [(h3t (lt_of_not_ge ht2)).1]))
  have hfinish_of_not_mem_closure : ∀ {φ : ℝ} {S : Set ℂ}, φ ∈ E →
      S ⊆ Complex.openUnitDisk → u '' ((Complex.openUnitDisk \ Set.range γ₀) \ S) ⊆
        TauCeti.jordanInside C → Complex.unitCircleParam φ ∉ closure S →
      Complex.unitCircleParam φ ≠ p → Complex.unitCircleParam φ ≠ q → f φ = w := by
    intro φ S hφE _ hu_other hφ_not_cl hφa hφb
    have htend : Tendsto (fun r : ℝ ↦ (r : ℂ) * Complex.unitCircleParam φ) (𝓝[<] 1)
        (𝓝 (Complex.unitCircleParam φ)) := by
      have hc : Continuous (fun r : ℝ ↦ (r : ℂ) * Complex.unitCircleParam φ) := by fun_prop
      have h1 : (fun r : ℝ ↦ (r : ℂ) * Complex.unitCircleParam φ) 1 =
          Complex.unitCircleParam φ := by simp
      simpa [h1] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    have hev_notS : ∀ᶠ r : ℝ in 𝓝[<] 1, (r : ℂ) * Complex.unitCircleParam φ ∉ closure S :=
      htend (isClosed_closure.isOpen_compl.mem_nhds hφ_not_cl)
    have hev_r : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
      Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)
    have hev_u : ∀ᶠ r : ℝ in 𝓝[<] 1, u ((r : ℂ) * Complex.unitCircleParam φ) ∈ filledHull C := by
      filter_upwards [hev_notS, hev_r] with r hr_notS hr_r
      have hr_disk : (r : ℂ) * Complex.unitCircleParam φ ∈ Complex.openUnitDisk := by
        rw [Complex.mem_openUnitDisk_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [hr_r.1]), Complex.norm_unitCircleParam, mul_one]
        exact hr_r.2
      have hr_not_γ : (r : ℂ) * Complex.unitCircleParam φ ∉ Set.range γ₀ :=
        hnot_gamma hφa hφb hr_r.1
      have hr_in : (r : ℂ) * Complex.unitCircleParam φ ∈
          (Complex.openUnitDisk \ Set.range γ₀) \ S :=
        ⟨⟨hr_disk, hr_not_γ⟩, fun hS ↦ hr_notS (subset_closure hS)⟩
      exact TauCeti.jordanInside_subset_filledHull C (hu_other ⟨_, hr_in, rfl⟩)
    have hf_filled : f φ ∈ filledHull C :=
      hC.isClosed.isClosed_filledHull.mem_of_tendsto (hE φ hφE) hev_u
    have hf_sph : f φ ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      exact hf_norm φ
    exact hfilledC_inter_sphere ⟨hf_filled, hf_sph⟩
  rcases hLR_in with hL_in | hR_in
  · refine Or.inl fun φ ⟨hφ_ioo, hφ_E⟩ ↦ ?_
    have hφa : Complex.unitCircleParam φ ≠ p := fun h ↦
      hφ_ioo.1.ne' (unitCircleParam_injOn_Ico a ⟨hφ_ioo.1.le, hφ_ioo.2.trans hba⟩
        ⟨le_rfl, by linarith⟩ h)
    have hφb : Complex.unitCircleParam φ ≠ q := fun h ↦
      hφ_ioo.2.ne (unitCircleParam_injOn_Icc hba2 ⟨hφ_ioo.1.le, hφ_ioo.2.le⟩
        ⟨hab.le, le_rfl⟩ h)
    have hφ_not_clR : Complex.unitCircleParam φ ∉ closure R := by
      rw [hJC₂.closure_jordanInside, ← TauCeti.jordanInside_union_self]
      rintro (hzR | hzC₂)
      · have hdisk := hR_sub_disk hzR
        rw [Complex.mem_openUnitDisk_iff, Complex.norm_unitCircleParam] at hdisk
        linarith
      · have hden : 0 < b - a := sub_pos.mpr hab
        let t₀ : unitInterval := ⟨(φ - a) / (b - a),
          ⟨div_nonneg (sub_nonneg.mpr hφ_ioo.1.le) hden.le,
            (div_le_one hden).mpr (sub_le_sub_right hφ_ioo.2.le a)⟩⟩
        have ht₀_ioo : t₀ ∈ Set.Ioo (0 : unitInterval) 1 :=
          ⟨Subtype.mk_lt_mk.mpr (div_pos (sub_pos.mpr hφ_ioo.1) hden),
            Subtype.mk_lt_mk.mpr ((div_lt_one hden).mpr (sub_lt_sub_right hφ_ioo.2 a))⟩
        have hα₁_eq : α₁ t₀ = Complex.unitCircleParam φ := by
          dsimp [α₁, t₀]
          rw [div_mul_cancel₀ _ hden.ne', add_sub_cancel]
        have hmem_α₁ : Complex.unitCircleParam φ ∈ α₁ '' Set.Ioo (0 : unitInterval) 1 :=
          ⟨t₀, ht₀_ioo, hα₁_eq⟩
        have hmem_mid : Complex.unitCircleParam φ ∈ Set.range γ₀ ∪ Set.range α₂ :=
          Set.union_comm (Set.range α₂) (Set.range γ₀) ▸ hzC₂
        exact Set.disjoint_left.mp htriad.disjoint_image_Ioo_left_union hmem_α₁ hmem_mid
    have hu_other : u '' ((Complex.openUnitDisk \ Set.range γ₀) \ R) ⊆
        TauCeti.jordanInside C := by
      rintro _ ⟨z, ⟨hz_sdiff, hz_notR⟩, rfl⟩
      have hz_LR : z ∈ L ∪ R := by rw [← hsplit]; exact hz_sdiff
      rcases hz_LR with hzL | hzR
      · exact hL_in ⟨z, hzL, rfl⟩
      · exact (hz_notR hzR).elim
    exact hfinish_of_not_mem_closure hφ_E hR_sub_disk hu_other hφ_not_clR hφa hφb
  · refine Or.inr fun φ ⟨hφ_ioo, hφ_E⟩ ↦ ?_
    have hφa : Complex.unitCircleParam φ ≠ p := fun h ↦
      (hab.trans hφ_ioo.1).ne' (unitCircleParam_injOn_Ico a
        ⟨(hab.trans hφ_ioo.1).le, hφ_ioo.2⟩ ⟨le_rfl, by linarith⟩ h)
    have hφb : Complex.unitCircleParam φ ≠ q := fun h ↦
      hφ_ioo.1.ne' (unitCircleParam_injOn_Ico a
        ⟨(hab.trans hφ_ioo.1).le, hφ_ioo.2⟩ ⟨hab.le, hba⟩ h)
    have hφ_not_clL : Complex.unitCircleParam φ ∉ closure L := by
      rw [hJC₁.closure_jordanInside, ← TauCeti.jordanInside_union_self]
      rintro (hzL | hzC₁)
      · have hdisk := hL_sub_disk hzL
        rw [Complex.mem_openUnitDisk_iff, Complex.norm_unitCircleParam] at hdisk
        linarith
      · have hden : 0 < a + 2 * Real.pi - b := by linarith
        let t₀ : unitInterval := ⟨(a + 2 * Real.pi - φ) / (a + 2 * Real.pi - b),
          ⟨div_nonneg (by linarith [hφ_ioo.2]) hden.le,
            (div_le_one hden).mpr (by linarith [hφ_ioo.1])⟩⟩
        have ht₀_ioo : t₀ ∈ Set.Ioo (0 : unitInterval) 1 :=
          ⟨Subtype.mk_lt_mk.mpr (div_pos (by linarith [hφ_ioo.2]) hden),
            Subtype.mk_lt_mk.mpr ((div_lt_one hden).mpr (by linarith [hφ_ioo.1]))⟩
        have hα₂_eq : α₂ t₀ = Complex.unitCircleParam φ := by
          dsimp [α₂, t₀]
          rw [show a - (a + 2 * Real.pi - φ) / (a + 2 * Real.pi - b) * (a + 2 * Real.pi - b) =
            φ - 2 * Real.pi by rw [div_mul_cancel₀ _ hden.ne']; ring,
            unitCircleParam_sub_two_pi]
        have hmem_α₂ : Complex.unitCircleParam φ ∈ α₂ '' Set.Ioo (0 : unitInterval) 1 :=
          ⟨t₀, ht₀_ioo, hα₂_eq⟩
        exact Set.disjoint_left.mp htriad.disjoint_image_Ioo_right_union hmem_α₂ hzC₁
    have hu_other : u '' ((Complex.openUnitDisk \ Set.range γ₀) \ L) ⊆
        TauCeti.jordanInside C := by
      rintro _ ⟨z, ⟨hz_sdiff, hz_notL⟩, rfl⟩
      have hz_LR : z ∈ L ∪ R := by rw [← hsplit]; exact hz_sdiff
      rcases hz_LR with hzL | hzR
      · exact (hz_notL hzL).elim
      · exact hR_in ⟨z, hzR, rfl⟩
    exact hfinish_of_not_mem_closure hφ_E hL_sub_disk hu_other hφ_not_clL hφa hφb

end Papers.arxiv_2401_10434
