module
/- Source paper attribution (adapted work):
   Adapted from Lanjing Bao et al. (https://arxiv.org/abs/2404.06291); copyright (c) 2024 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv-2404.06291/README.md. -/
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# One-Dimensional Auxiliary Envelope Maps and Worst-Case-Scenario Interval Cobwebbing

This module formalizes Section 6 (`\label{AuxiMapSection}`) of *Computer-Assisted Global Analysis
for Vibro-Impact Dynamics: Reduced-Order Modeling and Application of the Auxiliary Map Method*
(`SIADS_computer_assisted_global_analysis.tex`), developing 1D
upper and lower envelope maps of planar return maps on compact rectangles, worst-case-scenario
(WCS) interval cobwebbing, conservative trajectory trapping and limiting attracting boxes, sharp
repaired attracting-domain theorems, and compiling disproofs for the Section 6.3 errata.

## Main declarations

* **Auxiliary envelope maps (`\eqref{auxv}`, `\eqref{auxphi}`)**:
  `auxUpperV`, `auxLowerV`, `auxUpperPhi`, `auxLowerPhi`, swap identities, compact attainment
  (`isGreatest_auxUpperV`, `exists_eq_auxUpperV`, `isLeast_auxLowerV`, `exists_eq_auxLowerV`,
  `isGreatest_auxUpperPhi`, `exists_eq_auxUpperPhi`, `isLeast_auxLowerPhi`,
  `exists_eq_auxLowerPhi`), sandwich bounds (`auxLowerV_le_apply`, `apply_le_auxUpperV`,
  `auxLowerV_le_and_le_auxUpperV`, `auxLowerV_le_auxUpperV`, `auxLowerPhi_le_apply`,
  `apply_le_auxUpperPhi`, `auxLowerPhi_le_and_le_auxUpperPhi`, `auxLowerPhi_le_auxUpperPhi`),
  domain contraction (`auxLowerV_mono_domain`, `auxUpperV_anti_domain`,
  `auxLowerPhi_mono_domain`, `auxUpperPhi_anti_domain`), continuity (`continuous_auxUpperV`,
  `continuous_auxLowerV`, `continuous_auxUpperPhi`, `continuous_auxLowerPhi`), and antitone
  closed forms (`auxUpperV_eq_of_antitoneOn`, `auxLowerV_eq_of_antitoneOn`,
  `auxUpperPhi_eq_of_antitoneOn`, `auxLowerPhi_eq_of_antitoneOn`) in `Papers.arxiv_2404_06291`.
* **WCS cobwebbing and limiting attracting box (`\eqref{WCS1}`, `\label{WCS attracting-domain}`,
  `\eqref{WCScobweb-v}`, `\eqref{WCScobweb-phi}`)**:
  `wcsStep`, `wcsIter`, `wcsLimit`, `wcsStep_mono_Icc`, `monotone_wcsIter_fst`,
  `antitone_wcsIter_snd`, `wcsIter_fst_le_snd`, `Icc_wcsIter_subset_Icc`,
  `Icc_wcsIter_succ_subset`, `mem_Icc_prod_wcsIter_of_mem_Icc_prod`,
  `mem_Icc_prod_wcsStep_of_one_le`, `le_wcsLimit_fst_and_wcsLimit_snd_le`,
  `wcsLimit_fst_le_snd`, `Icc_wcsLimit_subset_Icc`, `tendsto_wcsIter_fst`,
  `tendsto_wcsIter_snd`, `wcsStep_wcsLimit`, `mapsTo_Icc_prod_wcsLimit`,
  `exists_forall_mem_Ioo_prod_wcsLimit`, `eventually_mem_Ioo_prod_wcsLimit` in
  `Papers.arxiv_2404_06291`.
* **Attracting-domain bounds, repairs, and counterexamples (`\label{attracting-domain-bounds}`,
  `\label{proof}`)**:
  `wcsStep_strict_contract_of_disjoint_extrema`, `wcsIter_strict_contract_of_disjoint_extrema`,
  `errataPart1MapF`, `errataPart1MapG`, `errataPart1_domain_subset_r1Plus`,
  `auxUpperV_errataPart1MapF`, `auxLowerV_errataPart1MapF`, `wcsIter_errataPart1MapF`,
  `errataPart1MapF_strict_inward_and_disjoint_extrema`,
  `wcsLimit_errataPart1MapF_and_refute_pvqv`, `errataPart1_joint_disproof`,
  `lt_and_ne_self_of_strictAntiOn_eq`, `altCobweb2nd`, `wcsIter_succ_eq_of_antitoneOn`,
  `wcsIter_add_two_fst_eq_altCobweb2nd`, `wcsLimit_two_cycle_of_antitoneOn`,
  `altCobweb2nd_unique_fixed_and_tendsto`,
  `wcsLimit_prod_two_cycle_and_attracting_of_antitoneOn`, `errataPart2MapF`, `errataPart2MapG`,
  `errataPart2_stationary_not_attracting`, `wcsIter_eq_of_succ_eq`,
  `wcsLimit_eq_wcsIter_of_succ_eq`, `wcsIter_prod_eq_and_mapsTo_of_succ_eq` in
  `Papers.arxiv_2404_06291`.

## Source correspondence

* `SIADS_computer_assisted_global_analysis.tex`:
  - Section 6.1 (`\label{AuxiMapSection}`, `\label{S6.1auxiliary}`, `\eqref{auxv}`,
    `\eqref{auxphi}`, `\eqref{An}`, `\eqref{Bn}`): envelope definitions, attainment, sandwich,
    domain-contraction, continuity, and antitone evaluation theorems.
  - Section 6.2 (`\label{S6.2}`, `\label{R1+FP}`, `\eqref{WCS1}`, `\label{WCS attracting-domain}`,
    `\eqref{WCScobweb-v}`, `\eqref{WCScobweb-phi}`): `Papers.arxiv_2404_06291.wcsStep`,
    `Papers.arxiv_2404_06291.wcsIter`, `Papers.arxiv_2404_06291.wcsLimit`, and conservative 2D
    trajectory trapping.
  - Section 6.3 (`\label{S6.3GD}`, `\eqref{WCSsecond-v}`, `\eqref{WCSsecond-phi}`,
    `\eqref{auxv2nd}`, `\eqref{pvqv_modified}`, `\eqref{auxphi2nd}`, `\eqref{pphiqphi_modified}`,
    `\eqref{WCSsecond-CD-v}`, `\eqref{WCSsecond-CD-phi}`, `\label{attracting-domain-bounds}`,
    `\eqref{part1-v}`, `\eqref{part1-phi}`, `\label{proof}`):
    `Papers.arxiv_2404_06291.wcsStep_wcsLimit`, `Papers.arxiv_2404_06291.altCobweb2nd`, strict
    endpoint contraction, and repaired Parts 1 and 2 (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2404_06291

private lemma isGreatest_sSup_image_Icc {a b : ℝ} {h : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn h (Set.Icc a b)) :
    IsGreatest (h '' Set.Icc a b) (sSup (h '' Set.Icc a b)) :=
  have hK := isCompact_Icc.image_of_continuousOn hc
  ⟨hK.sSup_mem ((Set.nonempty_Icc.mpr hab).image h), fun _ hy ↦ le_csSup hK.bddAbove hy⟩

private lemma isLeast_sInf_image_Icc {a b : ℝ} {h : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn h (Set.Icc a b)) :
    IsLeast (h '' Set.Icc a b) (sInf (h '' Set.Icc a b)) :=
  have hK := isCompact_Icc.image_of_continuousOn hc
  ⟨hK.sInf_mem ((Set.nonempty_Icc.mpr hab).image h), fun _ hy ↦ csInf_le hK.bddBelow hy⟩

private lemma sSup_image_Icc_eq_left_of_antitoneOn {a b : ℝ} {h : ℝ → ℝ}
    (hanti : AntitoneOn h (Set.Icc a b)) (hab : a ≤ b) : sSup (h '' Set.Icc a b) = h a :=
  IsGreatest.csSup_eq ⟨⟨a, ⟨le_rfl, hab⟩, rfl⟩,
    by rintro _ ⟨x, hx, rfl⟩; exact hanti ⟨le_rfl, hab⟩ hx hx.1⟩

private lemma sInf_image_Icc_eq_right_of_antitoneOn {a b : ℝ} {h : ℝ → ℝ}
    (hanti : AntitoneOn h (Set.Icc a b)) (hab : a ≤ b) : sInf (h '' Set.Icc a b) = h b :=
  IsLeast.csInf_eq ⟨⟨b, ⟨hab, le_rfl⟩, rfl⟩,
    by rintro _ ⟨x, hx, rfl⟩; exact hanti hx ⟨hab, le_rfl⟩ hx.2⟩

private lemma sSup_image_Icc_eq_right_of_monotoneOn {a b : ℝ} {h : ℝ → ℝ}
    (hmono : MonotoneOn h (Set.Icc a b)) (hab : a ≤ b) : sSup (h '' Set.Icc a b) = h b :=
  IsGreatest.csSup_eq ⟨⟨b, ⟨hab, le_rfl⟩, rfl⟩,
    by rintro _ ⟨x, hx, rfl⟩; exact hmono hx ⟨hab, le_rfl⟩ hx.2⟩

private lemma sInf_image_Icc_eq_left_of_monotoneOn {a b : ℝ} {h : ℝ → ℝ}
    (hmono : MonotoneOn h (Set.Icc a b)) (hab : a ≤ b) : sInf (h '' Set.Icc a b) = h a :=
  IsLeast.csInf_eq ⟨⟨a, ⟨le_rfl, hab⟩, rfl⟩,
    by rintro _ ⟨x, hx, rfl⟩; exact hmono ⟨le_rfl, hab⟩ hx hx.1⟩

private lemma continuous_uncurry_swap {g : ℝ → ℝ → ℝ} (hg : Continuous (Function.uncurry g)) :
    Continuous (Function.uncurry (Function.swap g)) := by
  change Continuous (Function.uncurry g ∘ Prod.swap)
  exact hg.comp continuous_swap

private lemma continuousOn_slice_snd {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    (v a b : ℝ) : ContinuousOn (fun φ ↦ f v φ) (Set.Icc a b) :=
  (hf.comp (continuous_const.prodMk continuous_id)).continuousOn

/-! ### 1. Auxiliary upper and lower envelope maps -/

/-- Upper velocity envelope $\xi_U(v) = \sup_{\phi \in [\phi_{\min}, \phi_{\max}]} f(v, \phi)$. -/
noncomputable def auxUpperV (f : ℝ → ℝ → ℝ) (φMin φMax v : ℝ) : ℝ :=
  sSup ((fun φ ↦ f v φ) '' Set.Icc φMin φMax)

/-- Lower velocity envelope $\xi_L(v) = \inf_{\phi \in [\phi_{\min}, \phi_{\max}]} f(v, \phi)$. -/
noncomputable def auxLowerV (f : ℝ → ℝ → ℝ) (φMin φMax v : ℝ) : ℝ :=
  sInf ((fun φ ↦ f v φ) '' Set.Icc φMin φMax)

/-- Upper 1D phase envelope $\eta_U(\phi) = \sup_{v \in [v_{\min}, v_{\max}]} g(v, \phi)$. -/
noncomputable def auxUpperPhi (g : ℝ → ℝ → ℝ) (vMin vMax φ : ℝ) : ℝ :=
  sSup ((fun v ↦ g v φ) '' Set.Icc vMin vMax)

/-- Lower 1D phase envelope $\eta_L(\phi) = \inf_{v \in [v_{\min}, v_{\max}]} g(v, \phi)$. -/
noncomputable def auxLowerPhi (g : ℝ → ℝ → ℝ) (vMin vMax φ : ℝ) : ℝ :=
  sInf ((fun v ↦ g v φ) '' Set.Icc vMin vMax)

theorem auxUpperV_def (f : ℝ → ℝ → ℝ) (φMin φMax v : ℝ) :
    auxUpperV f φMin φMax v = sSup ((fun φ ↦ f v φ) '' Set.Icc φMin φMax) := rfl

theorem auxLowerV_def (f : ℝ → ℝ → ℝ) (φMin φMax v : ℝ) :
    auxLowerV f φMin φMax v = sInf ((fun φ ↦ f v φ) '' Set.Icc φMin φMax) := rfl

theorem auxUpperPhi_def (g : ℝ → ℝ → ℝ) (vMin vMax φ : ℝ) :
    auxUpperPhi g vMin vMax φ = sSup ((fun v ↦ g v φ) '' Set.Icc vMin vMax) := rfl

theorem auxLowerPhi_def (g : ℝ → ℝ → ℝ) (vMin vMax φ : ℝ) :
    auxLowerPhi g vMin vMax φ = sInf ((fun v ↦ g v φ) '' Set.Icc vMin vMax) := rfl

@[simp] theorem auxUpperV_same (f : ℝ → ℝ → ℝ) (φ v : ℝ) : auxUpperV f φ φ v = f v φ := by
  simp [auxUpperV]

@[simp] theorem auxLowerV_same (f : ℝ → ℝ → ℝ) (φ v : ℝ) : auxLowerV f φ φ v = f v φ := by
  simp [auxLowerV]

@[simp] theorem auxUpperPhi_same (g : ℝ → ℝ → ℝ) (v φ : ℝ) : auxUpperPhi g v v φ = g v φ := by
  simp [auxUpperPhi]

@[simp] theorem auxLowerPhi_same (g : ℝ → ℝ → ℝ) (v φ : ℝ) : auxLowerPhi g v v φ = g v φ := by
  simp [auxLowerPhi]

/-- Coordinate-swap symmetry identifying `auxUpperPhi` with `auxUpperV (Function.swap g)`. -/
theorem auxUpperPhi_eq_auxUpperV_swap (g : ℝ → ℝ → ℝ) (vMin vMax φ : ℝ) :
    auxUpperPhi g vMin vMax φ = auxUpperV (Function.swap g) vMin vMax φ := rfl

/-- Coordinate-swap symmetry identifying `auxLowerPhi` with `auxLowerV (Function.swap g)`. -/
theorem auxLowerPhi_eq_auxLowerV_swap (g : ℝ → ℝ → ℝ) (vMin vMax φ : ℝ) :
    auxLowerPhi g vMin vMax φ = auxLowerV (Function.swap g) vMin vMax φ := rfl

/-- For jointly continuous $f$ and $\phi_{\min} \le \phi_{\max}$, `auxUpperV` is the greatest value
of $\phi \mapsto f(v, \phi)$ on $[\phi_{\min}, \phi_{\max}]$. -/
theorem isGreatest_auxUpperV {f : ℝ → ℝ → ℝ} {φMin φMax : ℝ}
    (hf : Continuous (Function.uncurry f)) (hφ : φMin ≤ φMax) (v : ℝ) :
    IsGreatest ((fun φ ↦ f v φ) '' Set.Icc φMin φMax) (auxUpperV f φMin φMax v) :=
  isGreatest_sSup_image_Icc hφ (continuousOn_slice_snd hf v φMin φMax)

/-- For jointly continuous $f$ and $\phi_{\min} \le \phi_{\max}$, `auxUpperV` is attained at some
$\phi \in [\phi_{\min}, \phi_{\max}]$. -/
theorem exists_eq_auxUpperV {f : ℝ → ℝ → ℝ} {φMin φMax : ℝ}
    (hf : Continuous (Function.uncurry f)) (hφ : φMin ≤ φMax) (v : ℝ) :
    ∃ φ ∈ Set.Icc φMin φMax, f v φ = auxUpperV f φMin φMax v :=
  (isGreatest_auxUpperV hf hφ v).1

/-- For jointly continuous $f$ and $\phi_{\min} \le \phi_{\max}$, `auxLowerV` is the least value of
$\phi \mapsto f(v, \phi)$ on $[\phi_{\min}, \phi_{\max}]$. -/
theorem isLeast_auxLowerV {f : ℝ → ℝ → ℝ} {φMin φMax : ℝ}
    (hf : Continuous (Function.uncurry f)) (hφ : φMin ≤ φMax) (v : ℝ) :
    IsLeast ((fun φ ↦ f v φ) '' Set.Icc φMin φMax) (auxLowerV f φMin φMax v) :=
  isLeast_sInf_image_Icc hφ (continuousOn_slice_snd hf v φMin φMax)

/-- For jointly continuous $f$ and $\phi_{\min} \le \phi_{\max}$, `auxLowerV` is attained at some
$\phi \in [\phi_{\min}, \phi_{\max}]$. -/
theorem exists_eq_auxLowerV {f : ℝ → ℝ → ℝ} {φMin φMax : ℝ}
    (hf : Continuous (Function.uncurry f)) (hφ : φMin ≤ φMax) (v : ℝ) :
    ∃ φ ∈ Set.Icc φMin φMax, f v φ = auxLowerV f φMin φMax v :=
  (isLeast_auxLowerV hf hφ v).1

/-- For jointly continuous $g$ and $v_{\min} \le v_{\max}$, `auxUpperPhi` is the greatest value of
$v \mapsto g(v, \phi)$ on $[v_{\min}, v_{\max}]$. -/
theorem isGreatest_auxUpperPhi {g : ℝ → ℝ → ℝ} {vMin vMax : ℝ}
    (hg : Continuous (Function.uncurry g)) (hv : vMin ≤ vMax) (φ : ℝ) :
    IsGreatest ((fun v ↦ g v φ) '' Set.Icc vMin vMax) (auxUpperPhi g vMin vMax φ) :=
  isGreatest_auxUpperV (continuous_uncurry_swap hg) hv φ

/-- For jointly continuous $g$ and $v_{\min} \le v_{\max}$, `auxUpperPhi` is attained at some
$v \in [v_{\min}, v_{\max}]$. -/
theorem exists_eq_auxUpperPhi {g : ℝ → ℝ → ℝ} {vMin vMax : ℝ}
    (hg : Continuous (Function.uncurry g)) (hv : vMin ≤ vMax) (φ : ℝ) :
    ∃ v ∈ Set.Icc vMin vMax, g v φ = auxUpperPhi g vMin vMax φ :=
  (isGreatest_auxUpperPhi hg hv φ).1

/-- For jointly continuous $g$ and $v_{\min} \le v_{\max}$, `auxLowerPhi` is the least value of
$v \mapsto g(v, \phi)$ on $[v_{\min}, v_{\max}]$. -/
theorem isLeast_auxLowerPhi {g : ℝ → ℝ → ℝ} {vMin vMax : ℝ}
    (hg : Continuous (Function.uncurry g)) (hv : vMin ≤ vMax) (φ : ℝ) :
    IsLeast ((fun v ↦ g v φ) '' Set.Icc vMin vMax) (auxLowerPhi g vMin vMax φ) :=
  isLeast_auxLowerV (continuous_uncurry_swap hg) hv φ

/-- For jointly continuous $g$ and $v_{\min} \le v_{\max}$, `auxLowerPhi` is attained at some
$v \in [v_{\min}, v_{\max}]$. -/
theorem exists_eq_auxLowerPhi {g : ℝ → ℝ → ℝ} {vMin vMax : ℝ}
    (hg : Continuous (Function.uncurry g)) (hv : vMin ≤ vMax) (φ : ℝ) :
    ∃ v ∈ Set.Icc vMin vMax, g v φ = auxLowerPhi g vMin vMax φ :=
  (isLeast_auxLowerPhi hg hv φ).1

/-- Pointwise lower bound $\xi_L(v) \le f(v, \phi)$ for jointly continuous $f$ and
$\phi \in [\phi_{\min}, \phi_{\max}]$. -/
theorem auxLowerV_le_apply {f : ℝ → ℝ → ℝ} {φMin φMax v φ : ℝ}
    (hf : Continuous (Function.uncurry f)) (hφ : φ ∈ Set.Icc φMin φMax) :
    auxLowerV f φMin φMax v ≤ f v φ :=
  (isLeast_auxLowerV hf (hφ.1.trans hφ.2) v).2 ⟨φ, hφ, rfl⟩

/-- Pointwise upper bound $f(v, \phi) \le \xi_U(v)$ for jointly continuous $f$ and
$\phi \in [\phi_{\min}, \phi_{\max}]$. -/
theorem apply_le_auxUpperV {f : ℝ → ℝ → ℝ} {φMin φMax v φ : ℝ}
    (hf : Continuous (Function.uncurry f)) (hφ : φ ∈ Set.Icc φMin φMax) :
    f v φ ≤ auxUpperV f φMin φMax v :=
  (isGreatest_auxUpperV hf (hφ.1.trans hφ.2) v).2 ⟨φ, hφ, rfl⟩

/-- Sandwich bound $\xi_L(v) \le f(v, \phi) \le \xi_U(v)$ for jointly continuous $f$ and
$\phi \in [\phi_{\min}, \phi_{\max}]$. -/
theorem auxLowerV_le_and_le_auxUpperV {f : ℝ → ℝ → ℝ} {φMin φMax v φ : ℝ}
    (hf : Continuous (Function.uncurry f)) (hφ : φ ∈ Set.Icc φMin φMax) :
    auxLowerV f φMin φMax v ≤ f v φ ∧ f v φ ≤ auxUpperV f φMin φMax v :=
  ⟨auxLowerV_le_apply hf hφ, apply_le_auxUpperV hf hφ⟩

/-- For jointly continuous $f$ on a nonempty $[\phi_{\min}, \phi_{\max}]$, `auxLowerV` never
exceeds `auxUpperV`. -/
theorem auxLowerV_le_auxUpperV {f : ℝ → ℝ → ℝ} {φMin φMax : ℝ}
    (hf : Continuous (Function.uncurry f)) (hφ : φMin ≤ φMax) (v : ℝ) :
    auxLowerV f φMin φMax v ≤ auxUpperV f φMin φMax v :=
  (auxLowerV_le_apply hf ⟨le_rfl, hφ⟩).trans (apply_le_auxUpperV hf ⟨le_rfl, hφ⟩)

/-- Pointwise lower bound $\eta_L(\phi) \le g(v, \phi)$ for jointly continuous $g$ and
$v \in [v_{\min}, v_{\max}]$. -/
theorem auxLowerPhi_le_apply {g : ℝ → ℝ → ℝ} {vMin vMax v φ : ℝ}
    (hg : Continuous (Function.uncurry g)) (hv : v ∈ Set.Icc vMin vMax) :
    auxLowerPhi g vMin vMax φ ≤ g v φ :=
  auxLowerV_le_apply (continuous_uncurry_swap hg) hv

/-- Pointwise upper bound $g(v, \phi) \le \eta_U(\phi)$ for jointly continuous $g$ and
$v \in [v_{\min}, v_{\max}]$. -/
theorem apply_le_auxUpperPhi {g : ℝ → ℝ → ℝ} {vMin vMax v φ : ℝ}
    (hg : Continuous (Function.uncurry g)) (hv : v ∈ Set.Icc vMin vMax) :
    g v φ ≤ auxUpperPhi g vMin vMax φ :=
  apply_le_auxUpperV (continuous_uncurry_swap hg) hv

/-- Sandwich bound $\eta_L(\phi) \le g(v, \phi) \le \eta_U(\phi)$ for jointly continuous $g$ and
$v \in [v_{\min}, v_{\max}]$. -/
theorem auxLowerPhi_le_and_le_auxUpperPhi {g : ℝ → ℝ → ℝ} {vMin vMax v φ : ℝ}
    (hg : Continuous (Function.uncurry g)) (hv : v ∈ Set.Icc vMin vMax) :
    auxLowerPhi g vMin vMax φ ≤ g v φ ∧ g v φ ≤ auxUpperPhi g vMin vMax φ :=
  ⟨auxLowerPhi_le_apply hg hv, apply_le_auxUpperPhi hg hv⟩

/-- For jointly continuous $g$ on a nonempty $[v_{\min}, v_{\max}]$, `auxLowerPhi` never exceeds
`auxUpperPhi`. -/
theorem auxLowerPhi_le_auxUpperPhi {g : ℝ → ℝ → ℝ} {vMin vMax : ℝ}
    (hg : Continuous (Function.uncurry g)) (hv : vMin ≤ vMax) (φ : ℝ) :
    auxLowerPhi g vMin vMax φ ≤ auxUpperPhi g vMin vMax φ :=
  auxLowerV_le_auxUpperV (continuous_uncurry_swap hg) hv φ

/-- Contracting a nonempty interval $[\phi'_{\min}, \phi'_{\max}] \subseteq
[\phi_{\min}, \phi_{\max}]$ raises `auxLowerV` for jointly continuous $f$. -/
theorem auxLowerV_mono_domain {f : ℝ → ℝ → ℝ} {φMin φMax φMin' φMax' : ℝ}
    (hf : Continuous (Function.uncurry f)) (h₁ : φMin ≤ φMin') (h₂ : φMin' ≤ φMax')
    (h₃ : φMax' ≤ φMax) (v : ℝ) :
    auxLowerV f φMin φMax v ≤ auxLowerV f φMin' φMax' v := by
  obtain ⟨φ, hφ, hφeq⟩ := exists_eq_auxLowerV hf h₂ v
  exact hφeq ▸ auxLowerV_le_apply hf ⟨h₁.trans hφ.1, hφ.2.trans h₃⟩

/-- Contracting a nonempty interval $[\phi'_{\min}, \phi'_{\max}] \subseteq
[\phi_{\min}, \phi_{\max}]$ lowers `auxUpperV` for jointly continuous $f$. -/
theorem auxUpperV_anti_domain {f : ℝ → ℝ → ℝ} {φMin φMax φMin' φMax' : ℝ}
    (hf : Continuous (Function.uncurry f)) (h₁ : φMin ≤ φMin') (h₂ : φMin' ≤ φMax')
    (h₃ : φMax' ≤ φMax) (v : ℝ) :
    auxUpperV f φMin' φMax' v ≤ auxUpperV f φMin φMax v := by
  obtain ⟨φ, hφ, hφeq⟩ := exists_eq_auxUpperV hf h₂ v
  exact hφeq ▸ apply_le_auxUpperV hf ⟨h₁.trans hφ.1, hφ.2.trans h₃⟩

/-- Contracting a nonempty interval $[v'_{\min}, v'_{\max}] \subseteq [v_{\min}, v_{\max}]$ raises
`auxLowerPhi` for jointly continuous $g$. -/
theorem auxLowerPhi_mono_domain {g : ℝ → ℝ → ℝ} {vMin vMax vMin' vMax' : ℝ}
    (hg : Continuous (Function.uncurry g)) (h₁ : vMin ≤ vMin') (h₂ : vMin' ≤ vMax')
    (h₃ : vMax' ≤ vMax) (φ : ℝ) :
    auxLowerPhi g vMin vMax φ ≤ auxLowerPhi g vMin' vMax' φ :=
  auxLowerV_mono_domain (continuous_uncurry_swap hg) h₁ h₂ h₃ φ

/-- Contracting a nonempty interval $[v'_{\min}, v'_{\max}] \subseteq [v_{\min}, v_{\max}]$ lowers
`auxUpperPhi` for jointly continuous $g$. -/
theorem auxUpperPhi_anti_domain {g : ℝ → ℝ → ℝ} {vMin vMax vMin' vMax' : ℝ}
    (hg : Continuous (Function.uncurry g)) (h₁ : vMin ≤ vMin') (h₂ : vMin' ≤ vMax')
    (h₃ : vMax' ≤ vMax) (φ : ℝ) :
    auxUpperPhi g vMin' vMax' φ ≤ auxUpperPhi g vMin vMax φ :=
  auxUpperV_anti_domain (continuous_uncurry_swap hg) h₁ h₂ h₃ φ

/-- Continuity of `auxUpperV` for jointly continuous $f$ and $\phi_{\min} \le \phi_{\max}$. -/
theorem continuous_auxUpperV {f : ℝ → ℝ → ℝ} {φMin φMax : ℝ}
    (hf : Continuous (Function.uncurry f)) (hφ : φMin ≤ φMax) :
    Continuous (auxUpperV f φMin φMax) := by
  rw [Metric.continuous_iff]
  intro v₀ ε hε
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (s := Set.Icc (v₀ - 1) (v₀ + 1) ×ˢ Set.Icc φMin φMax) hf.continuousOn)
    (ε / 2) (half_pos hε)
  refine ⟨min 1 δ, lt_min one_pos hδ, fun v hv ↦ ?_⟩
  have hv1 : |v - v₀| < 1 := by simpa [Real.dist_eq] using lt_of_lt_of_le hv (min_le_left _ _)
  have hvδ : dist v v₀ < δ := lt_of_lt_of_le hv (min_le_right _ _)
  have hvI : v ∈ Set.Icc (v₀ - 1) (v₀ + 1) :=
    ⟨by linarith [abs_lt.mp hv1], by linarith [abs_lt.mp hv1]⟩
  have hv₀I : v₀ ∈ Set.Icc (v₀ - 1) (v₀ + 1) := ⟨by linarith, by linarith⟩
  obtain ⟨φ₁, hφ₁, h₁⟩ := exists_eq_auxUpperV hf hφ v
  obtain ⟨φ₂, hφ₂, h₂⟩ := exists_eq_auxUpperV hf hφ v₀
  have hd₁ : |f v φ₁ - f v₀ φ₁| < ε / 2 := by
    simpa [Real.dist_eq] using hdist (v, φ₁) ⟨hvI, hφ₁⟩ (v₀, φ₁) ⟨hv₀I, hφ₁⟩
      (by simpa [Prod.dist_eq] using hvδ)
  have hd₂ : |f v₀ φ₂ - f v φ₂| < ε / 2 := by
    simpa [Real.dist_eq] using hdist (v₀, φ₂) ⟨hv₀I, hφ₂⟩ (v, φ₂) ⟨hvI, hφ₂⟩
      (by simpa [Prod.dist_eq, dist_comm] using hvδ)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [abs_lt.mp hd₂, apply_le_auxUpperV hf hφ₂ (v := v)],
    by linarith [abs_lt.mp hd₁, apply_le_auxUpperV hf hφ₁ (v := v₀)]⟩

/-- Continuity of `auxLowerV` for jointly continuous $f$ and $\phi_{\min} \le \phi_{\max}$. -/
theorem continuous_auxLowerV {f : ℝ → ℝ → ℝ} {φMin φMax : ℝ}
    (hf : Continuous (Function.uncurry f)) (hφ : φMin ≤ φMax) :
    Continuous (auxLowerV f φMin φMax) := by
  have hneg : Continuous (Function.uncurry fun v φ ↦ -f v φ) := hf.neg
  have heq : auxLowerV f φMin φMax = fun v ↦ -auxUpperV (fun v φ ↦ -f v φ) φMin φMax v := by
    funext v
    obtain ⟨φ₁, hφ₁, h₁⟩ := exists_eq_auxLowerV hf hφ v
    obtain ⟨φ₂, hφ₂, h₂⟩ := exists_eq_auxUpperV hneg hφ v
    linarith [auxLowerV_le_apply hf hφ₂ (v := v), apply_le_auxUpperV hneg hφ₁ (v := v)]
  exact heq ▸ (continuous_auxUpperV hneg hφ).neg

/-- Continuity of `auxUpperPhi` for jointly continuous $g$ and $v_{\min} \le v_{\max}$. -/
theorem continuous_auxUpperPhi {g : ℝ → ℝ → ℝ} {vMin vMax : ℝ}
    (hg : Continuous (Function.uncurry g)) (hv : vMin ≤ vMax) :
    Continuous (auxUpperPhi g vMin vMax) :=
  continuous_auxUpperV (continuous_uncurry_swap hg) hv

/-- Continuity of `auxLowerPhi` for jointly continuous $g$ and $v_{\min} \le v_{\max}$. -/
theorem continuous_auxLowerPhi {g : ℝ → ℝ → ℝ} {vMin vMax : ℝ}
    (hg : Continuous (Function.uncurry g)) (hv : vMin ≤ vMax) :
    Continuous (auxLowerPhi g vMin vMax) :=
  continuous_auxLowerV (continuous_uncurry_swap hg) hv

/-- If $\phi \mapsto f(v, \phi)$ is antitone on a nonempty $[\phi_{\min}, \phi_{\max}]$, then
$\xi_U(v) = f(v, \phi_{\min})$. -/
theorem auxUpperV_eq_of_antitoneOn {f : ℝ → ℝ → ℝ} {φMin φMax v : ℝ}
    (hanti : AntitoneOn (fun φ ↦ f v φ) (Set.Icc φMin φMax)) (hφ : φMin ≤ φMax) :
    auxUpperV f φMin φMax v = f v φMin :=
  sSup_image_Icc_eq_left_of_antitoneOn hanti hφ

/-- If $\phi \mapsto f(v, \phi)$ is antitone on a nonempty $[\phi_{\min}, \phi_{\max}]$, then
$\xi_L(v) = f(v, \phi_{\max})$. -/
theorem auxLowerV_eq_of_antitoneOn {f : ℝ → ℝ → ℝ} {φMin φMax v : ℝ}
    (hanti : AntitoneOn (fun φ ↦ f v φ) (Set.Icc φMin φMax)) (hφ : φMin ≤ φMax) :
    auxLowerV f φMin φMax v = f v φMax :=
  sInf_image_Icc_eq_right_of_antitoneOn hanti hφ

/-- If $v \mapsto g(v, \phi)$ is antitone on a nonempty $[v_{\min}, v_{\max}]$, then
$\eta_U(\phi) = g(v_{\min}, \phi)$. -/
theorem auxUpperPhi_eq_of_antitoneOn {g : ℝ → ℝ → ℝ} {vMin vMax φ : ℝ}
    (hanti : AntitoneOn (fun v ↦ g v φ) (Set.Icc vMin vMax)) (hv : vMin ≤ vMax) :
    auxUpperPhi g vMin vMax φ = g vMin φ :=
  sSup_image_Icc_eq_left_of_antitoneOn hanti hv

/-- If $v \mapsto g(v, \phi)$ is antitone on a nonempty $[v_{\min}, v_{\max}]$, then
$\eta_L(\phi) = g(v_{\max}, \phi)$. -/
theorem auxLowerPhi_eq_of_antitoneOn {g : ℝ → ℝ → ℝ} {vMin vMax φ : ℝ}
    (hanti : AntitoneOn (fun v ↦ g v φ) (Set.Icc vMin vMax)) (hv : vMin ≤ vMax) :
    auxLowerPhi g vMin vMax φ = g vMax φ :=
  sInf_image_Icc_eq_right_of_antitoneOn hanti hv

/-! ### 2. Worst-case-scenario (WCS) interval cobwebbing and limiting attracting box -/

/-- One WCS step mapping $I = [a, b]$ to $\bigl[\inf_{[a, b]} \xi_L, \sup_{[a, b]} \xi_U\bigr]$. -/
noncomputable def wcsStep (ξL ξU : ℝ → ℝ) (I : ℝ × ℝ) : ℝ × ℝ :=
  (sInf (ξL '' Set.Icc I.1 I.2), sSup (ξU '' Set.Icc I.1 I.2))

/-- The $k$-th WCS interval iterate `(wcsStep ξL ξU)^[k] I₀`. -/
noncomputable def wcsIter (ξL ξU : ℝ → ℝ) (I₀ : ℝ × ℝ) (k : ℕ) : ℝ × ℝ :=
  (wcsStep ξL ξU)^[k] I₀

/-- Limiting WCS bounding interval $\bigl(\sup_k (I_k)_1, \inf_k (I_k)_2\bigr)$. -/
noncomputable def wcsLimit (ξL ξU : ℝ → ℝ) (I₀ : ℝ × ℝ) : ℝ × ℝ :=
  (⨆ k, (wcsIter ξL ξU I₀ k).1, ⨅ k, (wcsIter ξL ξU I₀ k).2)

theorem wcsStep_def (ξL ξU : ℝ → ℝ) (I : ℝ × ℝ) :
    wcsStep ξL ξU I = (sInf (ξL '' Set.Icc I.1 I.2), sSup (ξU '' Set.Icc I.1 I.2)) := rfl

@[simp] theorem wcsStep_fst (ξL ξU : ℝ → ℝ) (I : ℝ × ℝ) :
    (wcsStep ξL ξU I).1 = sInf (ξL '' Set.Icc I.1 I.2) := rfl

@[simp] theorem wcsStep_snd (ξL ξU : ℝ → ℝ) (I : ℝ × ℝ) :
    (wcsStep ξL ξU I).2 = sSup (ξU '' Set.Icc I.1 I.2) := rfl

@[simp] theorem wcsStep_same (ξL ξU : ℝ → ℝ) (x : ℝ) : wcsStep ξL ξU (x, x) = (ξL x, ξU x) := by
  simp [wcsStep]

theorem wcsIter_def (ξL ξU : ℝ → ℝ) (I₀ : ℝ × ℝ) (k : ℕ) :
    wcsIter ξL ξU I₀ k = (wcsStep ξL ξU)^[k] I₀ := rfl

@[simp] theorem wcsIter_zero (ξL ξU : ℝ → ℝ) (I₀ : ℝ × ℝ) : wcsIter ξL ξU I₀ 0 = I₀ := rfl

@[simp] theorem wcsIter_succ (ξL ξU : ℝ → ℝ) (I₀ : ℝ × ℝ) (k : ℕ) :
    wcsIter ξL ξU I₀ (k + 1) = wcsStep ξL ξU (wcsIter ξL ξU I₀ k) :=
  Function.iterate_succ_apply' (wcsStep ξL ξU) k I₀

theorem wcsLimit_def (ξL ξU : ℝ → ℝ) (I₀ : ℝ × ℝ) :
    wcsLimit ξL ξU I₀ = (⨆ k, (wcsIter ξL ξU I₀ k).1, ⨅ k, (wcsIter ξL ξU I₀ k).2) := rfl

@[simp] theorem wcsLimit_fst (ξL ξU : ℝ → ℝ) (I₀ : ℝ × ℝ) :
    (wcsLimit ξL ξU I₀).1 = ⨆ k, (wcsIter ξL ξU I₀ k).1 := rfl

@[simp] theorem wcsLimit_snd (ξL ξU : ℝ → ℝ) (I₀ : ℝ × ℝ) :
    (wcsLimit ξL ξU I₀).2 = ⨅ k, (wcsIter ξL ξU I₀ k).2 := rfl

/-- Inclusion monotonicity of `wcsStep` for continuous $\xi_L, \xi_U$ on nonempty compact intervals
$[I_1, I_2] \subseteq [J_1, J_2]$. -/
theorem wcsStep_mono_Icc {ξL ξU : ℝ → ℝ} {I J : ℝ × ℝ}
    (hI : I.1 ≤ I.2) (hJ : J.1 ≤ J.2) (hIJ : Set.Icc I.1 I.2 ⊆ Set.Icc J.1 J.2)
    (hcontL : ContinuousOn ξL (Set.Icc J.1 J.2)) (hcontU : ContinuousOn ξU (Set.Icc J.1 J.2)) :
    (wcsStep ξL ξU J).1 ≤ (wcsStep ξL ξU I).1 ∧ (wcsStep ξL ξU I).2 ≤ (wcsStep ξL ξU J).2 := by
  obtain ⟨x, hx, hxeq⟩ := (isLeast_sInf_image_Icc hI (hcontL.mono hIJ)).1
  obtain ⟨y, hy, hyeq⟩ := (isGreatest_sSup_image_Icc hI (hcontU.mono hIJ)).1
  exact ⟨by simpa [wcsStep, ← hxeq] using (isLeast_sInf_image_Icc hJ hcontL).2 ⟨x, hIJ hx, rfl⟩,
    by simpa [wcsStep, ← hyeq] using (isGreatest_sSup_image_Icc hJ hcontU).2 ⟨y, hIJ hy, rfl⟩⟩

section WCS1D

variable {ξL ξU : ℝ → ℝ} {I₀ : ℝ × ℝ}

private lemma wcsIter_invariant (hI₀ : I₀.1 ≤ I₀.2)
    (hcontL : ContinuousOn ξL (Set.Icc I₀.1 I₀.2)) (hcontU : ContinuousOn ξU (Set.Icc I₀.1 I₀.2))
    (hLU : ∀ x ∈ Set.Icc I₀.1 I₀.2, ξL x ≤ ξU x)
    (htrap : I₀.1 ≤ (wcsStep ξL ξU I₀).1 ∧ (wcsStep ξL ξU I₀).2 ≤ I₀.2) (k : ℕ) :
    I₀.1 ≤ (wcsIter ξL ξU I₀ k).1 ∧ (wcsIter ξL ξU I₀ k).1 ≤ (wcsIter ξL ξU I₀ (k + 1)).1 ∧
      (wcsIter ξL ξU I₀ (k + 1)).2 ≤ (wcsIter ξL ξU I₀ k).2 ∧ (wcsIter ξL ξU I₀ k).2 ≤ I₀.2 ∧
      (wcsIter ξL ξU I₀ k).1 ≤ (wcsIter ξL ξU I₀ k).2 := by
  induction k with
  | zero => exact ⟨le_rfl, htrap.1, htrap.2, le_rfl, hI₀⟩
  | succ k ih =>
    rcases ih with ⟨h1, h2, h3, h4, h5⟩
    have hsub : Set.Icc (wcsIter ξL ξU I₀ k).1 (wcsIter ξL ξU I₀ k).2 ⊆ Set.Icc I₀.1 I₀.2 :=
      Set.Icc_subset_Icc h1 h4
    have hx : (wcsIter ξL ξU I₀ k).1 ∈ Set.Icc (wcsIter ξL ξU I₀ k).1 (wcsIter ξL ξU I₀ k).2 :=
      ⟨le_rfl, h5⟩
    have hwf : (wcsIter ξL ξU I₀ (k + 1)).1 ≤ (wcsIter ξL ξU I₀ (k + 1)).2 := by
      rw [wcsIter_succ]
      exact ((isLeast_sInf_image_Icc h5 (hcontL.mono hsub)).2 ⟨_, hx, rfl⟩).trans
        ((hLU _ (hsub hx)).trans
          ((isGreatest_sSup_image_Icc h5 (hcontU.mono hsub)).2 ⟨_, hx, rfl⟩))
    have hm := wcsStep_mono_Icc hwf h5 (Set.Icc_subset_Icc h2 h3) (hcontL.mono hsub)
      (hcontU.mono hsub)
    exact ⟨h1.trans h2, by simpa only [wcsIter_succ] using hm.1,
      by simpa only [wcsIter_succ] using hm.2, h3.trans h4, hwf⟩

/-- For continuous envelopes $\xi_L \le \xi_U$ on nonempty $I_0$ with one-step inward trapping, the
lower WCS endpoints form a monotone sequence. -/
theorem monotone_wcsIter_fst (hI₀ : I₀.1 ≤ I₀.2)
    (hcontL : ContinuousOn ξL (Set.Icc I₀.1 I₀.2)) (hcontU : ContinuousOn ξU (Set.Icc I₀.1 I₀.2))
    (hLU : ∀ x ∈ Set.Icc I₀.1 I₀.2, ξL x ≤ ξU x)
    (htrap : I₀.1 ≤ (wcsStep ξL ξU I₀).1 ∧ (wcsStep ξL ξU I₀).2 ≤ I₀.2) :
    Monotone (fun k ↦ (wcsIter ξL ξU I₀ k).1) :=
  monotone_nat_of_le_succ fun k ↦ (wcsIter_invariant hI₀ hcontL hcontU hLU htrap k).2.1

/-- For continuous envelopes $\xi_L \le \xi_U$ on nonempty $I_0$ with one-step inward trapping, the
upper WCS endpoints form an antitone sequence. -/
theorem antitone_wcsIter_snd (hI₀ : I₀.1 ≤ I₀.2)
    (hcontL : ContinuousOn ξL (Set.Icc I₀.1 I₀.2)) (hcontU : ContinuousOn ξU (Set.Icc I₀.1 I₀.2))
    (hLU : ∀ x ∈ Set.Icc I₀.1 I₀.2, ξL x ≤ ξU x)
    (htrap : I₀.1 ≤ (wcsStep ξL ξU I₀).1 ∧ (wcsStep ξL ξU I₀).2 ≤ I₀.2) :
    Antitone (fun k ↦ (wcsIter ξL ξU I₀ k).2) :=
  antitone_nat_of_succ_le fun k ↦ (wcsIter_invariant hI₀ hcontL hcontU hLU htrap k).2.2.1

/-- For continuous envelopes $\xi_L \le \xi_U$ on nonempty $I_0$ with one-step inward trapping,
every WCS iterate $I_k$ satisfies $(I_k)_1 \le (I_k)_2$. -/
theorem wcsIter_fst_le_snd (hI₀ : I₀.1 ≤ I₀.2)
    (hcontL : ContinuousOn ξL (Set.Icc I₀.1 I₀.2)) (hcontU : ContinuousOn ξU (Set.Icc I₀.1 I₀.2))
    (hLU : ∀ x ∈ Set.Icc I₀.1 I₀.2, ξL x ≤ ξU x)
    (htrap : I₀.1 ≤ (wcsStep ξL ξU I₀).1 ∧ (wcsStep ξL ξU I₀).2 ≤ I₀.2) (k : ℕ) :
    (wcsIter ξL ξU I₀ k).1 ≤ (wcsIter ξL ξU I₀ k).2 :=
  (wcsIter_invariant hI₀ hcontL hcontU hLU htrap k).2.2.2.2

/-- For continuous envelopes $\xi_L \le \xi_U$ on nonempty $I_0$ with one-step inward trapping,
every WCS interval iterate $I_k$ stays inside $I_0$. -/
theorem Icc_wcsIter_subset_Icc (hI₀ : I₀.1 ≤ I₀.2)
    (hcontL : ContinuousOn ξL (Set.Icc I₀.1 I₀.2)) (hcontU : ContinuousOn ξU (Set.Icc I₀.1 I₀.2))
    (hLU : ∀ x ∈ Set.Icc I₀.1 I₀.2, ξL x ≤ ξU x)
    (htrap : I₀.1 ≤ (wcsStep ξL ξU I₀).1 ∧ (wcsStep ξL ξU I₀).2 ≤ I₀.2) (k : ℕ) :
    Set.Icc (wcsIter ξL ξU I₀ k).1 (wcsIter ξL ξU I₀ k).2 ⊆ Set.Icc I₀.1 I₀.2 :=
  let h := wcsIter_invariant hI₀ hcontL hcontU hLU htrap k
  Set.Icc_subset_Icc h.1 h.2.2.2.1

/-- For continuous envelopes $\xi_L \le \xi_U$ on nonempty $I_0$ with one-step inward trapping,
consecutive WCS interval iterates satisfy $I_{k+1} \subseteq I_k$. -/
theorem Icc_wcsIter_succ_subset (hI₀ : I₀.1 ≤ I₀.2)
    (hcontL : ContinuousOn ξL (Set.Icc I₀.1 I₀.2)) (hcontU : ContinuousOn ξU (Set.Icc I₀.1 I₀.2))
    (hLU : ∀ x ∈ Set.Icc I₀.1 I₀.2, ξL x ≤ ξU x)
    (htrap : I₀.1 ≤ (wcsStep ξL ξU I₀).1 ∧ (wcsStep ξL ξU I₀).2 ≤ I₀.2) (k : ℕ) :
    Set.Icc (wcsIter ξL ξU I₀ (k + 1)).1 (wcsIter ξL ξU I₀ (k + 1)).2 ⊆
      Set.Icc (wcsIter ξL ξU I₀ k).1 (wcsIter ξL ξU I₀ k).2 :=
  let h := wcsIter_invariant hI₀ hcontL hcontU hLU htrap k
  Set.Icc_subset_Icc h.2.1 h.2.2.1

private lemma wcsIter_fst_le_snd_all (hI₀ : I₀.1 ≤ I₀.2)
    (hcontL : ContinuousOn ξL (Set.Icc I₀.1 I₀.2)) (hcontU : ContinuousOn ξU (Set.Icc I₀.1 I₀.2))
    (hLU : ∀ x ∈ Set.Icc I₀.1 I₀.2, ξL x ≤ ξU x)
    (htrap : I₀.1 ≤ (wcsStep ξL ξU I₀).1 ∧ (wcsStep ξL ξU I₀).2 ≤ I₀.2) (k m : ℕ) :
    (wcsIter ξL ξU I₀ k).1 ≤ (wcsIter ξL ξU I₀ m).2 :=
  (monotone_wcsIter_fst hI₀ hcontL hcontU hLU htrap (le_max_left k m)).trans
    ((wcsIter_fst_le_snd hI₀ hcontL hcontU hLU htrap (max k m)).trans
      (antitone_wcsIter_snd hI₀ hcontL hcontU hLU htrap (le_max_right k m)))

private lemma bddAbove_wcsIter_fst (hI₀ : I₀.1 ≤ I₀.2)
    (hcontL : ContinuousOn ξL (Set.Icc I₀.1 I₀.2)) (hcontU : ContinuousOn ξU (Set.Icc I₀.1 I₀.2))
    (hLU : ∀ x ∈ Set.Icc I₀.1 I₀.2, ξL x ≤ ξU x)
    (htrap : I₀.1 ≤ (wcsStep ξL ξU I₀).1 ∧ (wcsStep ξL ξU I₀).2 ≤ I₀.2) :
    BddAbove (Set.range fun k ↦ (wcsIter ξL ξU I₀ k).1) :=
  ⟨I₀.2, by rintro _ ⟨k, rfl⟩; exact wcsIter_fst_le_snd_all hI₀ hcontL hcontU hLU htrap k 0⟩

private lemma bddBelow_wcsIter_snd (hI₀ : I₀.1 ≤ I₀.2)
    (hcontL : ContinuousOn ξL (Set.Icc I₀.1 I₀.2)) (hcontU : ContinuousOn ξU (Set.Icc I₀.1 I₀.2))
    (hLU : ∀ x ∈ Set.Icc I₀.1 I₀.2, ξL x ≤ ξU x)
    (htrap : I₀.1 ≤ (wcsStep ξL ξU I₀).1 ∧ (wcsStep ξL ξU I₀).2 ≤ I₀.2) :
    BddBelow (Set.range fun k ↦ (wcsIter ξL ξU I₀ k).2) :=
  ⟨I₀.1, by rintro _ ⟨k, rfl⟩; exact wcsIter_fst_le_snd_all hI₀ hcontL hcontU hLU htrap 0 k⟩

/-- For continuous envelopes $\xi_L \le \xi_U$ on nonempty $I_0$ with one-step inward trapping,
every WCS iterate $I_k$ encloses `wcsLimit ξL ξU I₀`. -/
theorem le_wcsLimit_fst_and_wcsLimit_snd_le (hI₀ : I₀.1 ≤ I₀.2)
    (hcontL : ContinuousOn ξL (Set.Icc I₀.1 I₀.2)) (hcontU : ContinuousOn ξU (Set.Icc I₀.1 I₀.2))
    (hLU : ∀ x ∈ Set.Icc I₀.1 I₀.2, ξL x ≤ ξU x)
    (htrap : I₀.1 ≤ (wcsStep ξL ξU I₀).1 ∧ (wcsStep ξL ξU I₀).2 ≤ I₀.2) (k : ℕ) :
    (wcsIter ξL ξU I₀ k).1 ≤ (wcsLimit ξL ξU I₀).1 ∧
      (wcsLimit ξL ξU I₀).2 ≤ (wcsIter ξL ξU I₀ k).2 :=
  ⟨le_ciSup (bddAbove_wcsIter_fst hI₀ hcontL hcontU hLU htrap) k,
    ciInf_le (bddBelow_wcsIter_snd hI₀ hcontL hcontU hLU htrap) k⟩

/-- For continuous envelopes $\xi_L \le \xi_U$ on nonempty $I_0$ with one-step inward trapping, the
limiting WCS interval is nonempty ($p \le q$). -/
theorem wcsLimit_fst_le_snd (hI₀ : I₀.1 ≤ I₀.2)
    (hcontL : ContinuousOn ξL (Set.Icc I₀.1 I₀.2)) (hcontU : ContinuousOn ξU (Set.Icc I₀.1 I₀.2))
    (hLU : ∀ x ∈ Set.Icc I₀.1 I₀.2, ξL x ≤ ξU x)
    (htrap : I₀.1 ≤ (wcsStep ξL ξU I₀).1 ∧ (wcsStep ξL ξU I₀).2 ≤ I₀.2) :
    (wcsLimit ξL ξU I₀).1 ≤ (wcsLimit ξL ξU I₀).2 :=
  le_ciInf fun m ↦ ciSup_le fun k ↦ wcsIter_fst_le_snd_all hI₀ hcontL hcontU hLU htrap k m

/-- For continuous envelopes $\xi_L \le \xi_U$ on nonempty $I_0$ with one-step inward trapping, the
limiting WCS interval $[p, q]$ lies inside $I_0$. -/
theorem Icc_wcsLimit_subset_Icc (hI₀ : I₀.1 ≤ I₀.2)
    (hcontL : ContinuousOn ξL (Set.Icc I₀.1 I₀.2)) (hcontU : ContinuousOn ξU (Set.Icc I₀.1 I₀.2))
    (hLU : ∀ x ∈ Set.Icc I₀.1 I₀.2, ξL x ≤ ξU x)
    (htrap : I₀.1 ≤ (wcsStep ξL ξU I₀).1 ∧ (wcsStep ξL ξU I₀).2 ≤ I₀.2) :
    Set.Icc (wcsLimit ξL ξU I₀).1 (wcsLimit ξL ξU I₀).2 ⊆ Set.Icc I₀.1 I₀.2 :=
  let h := le_wcsLimit_fst_and_wcsLimit_snd_le hI₀ hcontL hcontU hLU htrap 0
  Set.Icc_subset_Icc h.1 h.2

/-- For continuous envelopes $\xi_L \le \xi_U$ on nonempty $I_0$ with one-step inward trapping, the
lower WCS endpoints converge to `(wcsLimit ξL ξU I₀).1` as $k \to \infty$. -/
theorem tendsto_wcsIter_fst (hI₀ : I₀.1 ≤ I₀.2)
    (hcontL : ContinuousOn ξL (Set.Icc I₀.1 I₀.2)) (hcontU : ContinuousOn ξU (Set.Icc I₀.1 I₀.2))
    (hLU : ∀ x ∈ Set.Icc I₀.1 I₀.2, ξL x ≤ ξU x)
    (htrap : I₀.1 ≤ (wcsStep ξL ξU I₀).1 ∧ (wcsStep ξL ξU I₀).2 ≤ I₀.2) :
    Filter.Tendsto (fun k ↦ (wcsIter ξL ξU I₀ k).1) Filter.atTop (nhds (wcsLimit ξL ξU I₀).1) :=
  tendsto_atTop_ciSup (monotone_wcsIter_fst hI₀ hcontL hcontU hLU htrap)
    (bddAbove_wcsIter_fst hI₀ hcontL hcontU hLU htrap)

/-- For continuous envelopes $\xi_L \le \xi_U$ on nonempty $I_0$ with one-step inward trapping, the
upper WCS endpoints converge to `(wcsLimit ξL ξU I₀).2` as $k \to \infty$. -/
theorem tendsto_wcsIter_snd (hI₀ : I₀.1 ≤ I₀.2)
    (hcontL : ContinuousOn ξL (Set.Icc I₀.1 I₀.2)) (hcontU : ContinuousOn ξU (Set.Icc I₀.1 I₀.2))
    (hLU : ∀ x ∈ Set.Icc I₀.1 I₀.2, ξL x ≤ ξU x)
    (htrap : I₀.1 ≤ (wcsStep ξL ξU I₀).1 ∧ (wcsStep ξL ξU I₀).2 ≤ I₀.2) :
    Filter.Tendsto (fun k ↦ (wcsIter ξL ξU I₀ k).2) Filter.atTop (nhds (wcsLimit ξL ξU I₀).2) :=
  tendsto_atTop_ciInf (antitone_wcsIter_snd hI₀ hcontL hcontU hLU htrap)
    (bddBelow_wcsIter_snd hI₀ hcontL hcontU hLU htrap)

private lemma exists_mem_Icc_wcsLimit_apply {h : ℝ → ℝ} {c : ℕ → ℝ} {r : ℝ}
    (hI₀ : I₀.1 ≤ I₀.2) (hc : ContinuousOn h (Set.Icc I₀.1 I₀.2))
    (hcontL : ContinuousOn ξL (Set.Icc I₀.1 I₀.2)) (hcontU : ContinuousOn ξU (Set.Icc I₀.1 I₀.2))
    (hLU : ∀ x ∈ Set.Icc I₀.1 I₀.2, ξL x ≤ ξU x)
    (htrap : I₀.1 ≤ (wcsStep ξL ξU I₀).1 ∧ (wcsStep ξL ξU I₀).2 ≤ I₀.2)
    (hex : ∀ k, ∃ x ∈ Set.Icc (wcsIter ξL ξU I₀ k).1 (wcsIter ξL ξU I₀ k).2, h x = c k)
    (hr : Filter.Tendsto c Filter.atTop (nhds r)) :
    ∃ xStar ∈ Set.Icc (wcsLimit ξL ξU I₀).1 (wcsLimit ξL ξU I₀).2, h xStar = r := by
  choose x hx hxeq using hex
  have hx₀ : ∀ k, x k ∈ Set.Icc I₀.1 I₀.2 := fun k ↦
    Icc_wcsIter_subset_Icc hI₀ hcontL hcontU hLU htrap k (hx k)
  obtain ⟨xStar, hxStar₀, φ, hφ, hxconv⟩ := isCompact_Icc.tendsto_subseq hx₀
  have htL := tendsto_wcsIter_fst hI₀ hcontL hcontU hLU htrap
  have htU := tendsto_wcsIter_snd hI₀ hcontL hcontU hLU htrap
  refine ⟨xStar, ⟨le_of_tendsto_of_tendsto (htL.comp hφ.tendsto_atTop) hxconv
    (Filter.Eventually.of_forall fun n ↦ (hx (φ n)).1),
    le_of_tendsto_of_tendsto hxconv (htU.comp hφ.tendsto_atTop)
    (Filter.Eventually.of_forall fun n ↦ (hx (φ n)).2)⟩, ?_⟩
  have hconv : Filter.Tendsto (fun n ↦ h (x (φ n))) Filter.atTop (nhds (h xStar)) :=
    (hc xStar hxStar₀).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hxconv (Filter.Eventually.of_forall fun n ↦ hx₀ (φ n)))
  have hlim : Filter.Tendsto (fun n ↦ h (x (φ n))) Filter.atTop (nhds r) := by
    simp_rw [hxeq]
    exact hr.comp hφ.tendsto_atTop
  exact tendsto_nhds_unique hconv hlim

/-- Limiting WCS fixed-interval identity: for continuous envelopes $\xi_L \le \xi_U$ on a nonempty
compact interval $I_0$ satisfying one-step inward trapping, $(p, q) = \mathrm{wcsLimit}(\xi_L,
\xi_U, I_0)$ is a fixed point of `wcsStep ξL ξU`, i.e., $p = \inf_{[p, q]} \xi_L$ and
$q = \sup_{[p, q]} \xi_U$. -/
theorem wcsStep_wcsLimit (hI₀ : I₀.1 ≤ I₀.2)
    (hcontL : ContinuousOn ξL (Set.Icc I₀.1 I₀.2)) (hcontU : ContinuousOn ξU (Set.Icc I₀.1 I₀.2))
    (hLU : ∀ x ∈ Set.Icc I₀.1 I₀.2, ξL x ≤ ξU x)
    (htrap : I₀.1 ≤ (wcsStep ξL ξU I₀).1 ∧ (wcsStep ξL ξU I₀).2 ≤ I₀.2) :
    wcsStep ξL ξU (wcsLimit ξL ξU I₀) = wcsLimit ξL ξU I₀ := by
  let L := wcsLimit ξL ξU I₀
  have hLwf := wcsLimit_fst_le_snd hI₀ hcontL hcontU hLU htrap
  have hLsub := Icc_wcsLimit_subset_Icc hI₀ hcontL hcontU hLU htrap
  have hbd : ∀ k, (wcsIter ξL ξU I₀ (k + 1)).1 ≤ (wcsStep ξL ξU L).1 ∧
      (wcsStep ξL ξU L).2 ≤ (wcsIter ξL ξU I₀ (k + 1)).2 := fun k ↦ by
    have hb := le_wcsLimit_fst_and_wcsLimit_snd_le hI₀ hcontL hcontU hLU htrap k
    have hsubk := Icc_wcsIter_subset_Icc hI₀ hcontL hcontU hLU htrap k
    simpa only [wcsIter_succ] using wcsStep_mono_Icc hLwf
      (wcsIter_fst_le_snd hI₀ hcontL hcontU hLU htrap k) (Set.Icc_subset_Icc hb.1 hb.2)
      (hcontL.mono hsubk) (hcontU.mono hsubk)
  have htL1 := (tendsto_wcsIter_fst hI₀ hcontL hcontU hLU htrap).comp
    (Filter.tendsto_add_atTop_nat 1)
  have htU1 := (tendsto_wcsIter_snd hI₀ hcontL hcontU hLU htrap).comp
    (Filter.tendsto_add_atTop_nat 1)
  have hp_le : L.1 ≤ (wcsStep ξL ξU L).1 :=
    le_of_tendsto htL1 (Filter.Eventually.of_forall fun k ↦ (hbd k).1)
  have hq_ge : (wcsStep ξL ξU L).2 ≤ L.2 :=
    ge_of_tendsto htU1 (Filter.Eventually.of_forall fun k ↦ (hbd k).2)
  obtain ⟨xStar, hxStarL, hvalL⟩ := exists_mem_Icc_wcsLimit_apply hI₀ hcontL hcontL hcontU hLU htrap
    (fun k ↦ by
      simp only [Function.comp_apply, wcsIter_succ]
      exact (isLeast_sInf_image_Icc (wcsIter_fst_le_snd hI₀ hcontL hcontU hLU htrap k)
        (hcontL.mono (Icc_wcsIter_subset_Icc hI₀ hcontL hcontU hLU htrap k))).1) htL1
  obtain ⟨yStar, hyStarL, hvalU⟩ := exists_mem_Icc_wcsLimit_apply hI₀ hcontU hcontL hcontU hLU htrap
    (fun k ↦ by
      simp only [Function.comp_apply, wcsIter_succ]
      exact (isGreatest_sSup_image_Icc (wcsIter_fst_le_snd hI₀ hcontL hcontU hLU htrap k)
        (hcontU.mono (Icc_wcsIter_subset_Icc hI₀ hcontL hcontU hLU htrap k))).1) htU1
  have hp_ge : (wcsStep ξL ξU L).1 ≤ L.1 :=
    hvalL ▸ (isLeast_sInf_image_Icc hLwf (hcontL.mono hLsub)).2 ⟨xStar, hxStarL, rfl⟩
  have hq_le : L.2 ≤ (wcsStep ξL ξU L).2 :=
    hvalU ▸ (isGreatest_sSup_image_Icc hLwf (hcontU.mono hLsub)).2 ⟨yStar, hyStarL, rfl⟩
  exact Prod.ext (le_antisymm hp_ge hp_le) (le_antisymm hq_ge hq_le)

end WCS1D

private lemma auxV_contOn_and_le {f : ℝ → ℝ → ℝ} {vMin vMax φMin φMax : ℝ}
    (hf : Continuous (Function.uncurry f)) (hφ : φMin ≤ φMax) :
    ContinuousOn (auxLowerV f φMin φMax) (Set.Icc vMin vMax) ∧
      ContinuousOn (auxUpperV f φMin φMax) (Set.Icc vMin vMax) ∧
      ∀ v ∈ Set.Icc vMin vMax, auxLowerV f φMin φMax v ≤ auxUpperV f φMin φMax v :=
  ⟨(continuous_auxLowerV hf hφ).continuousOn, (continuous_auxUpperV hf hφ).continuousOn,
    fun v _ ↦ auxLowerV_le_auxUpperV hf hφ v⟩

private lemma auxPhi_contOn_and_le {g : ℝ → ℝ → ℝ} {vMin vMax φMin φMax : ℝ}
    (hg : Continuous (Function.uncurry g)) (hv : vMin ≤ vMax) :
    ContinuousOn (auxLowerPhi g vMin vMax) (Set.Icc φMin φMax) ∧
      ContinuousOn (auxUpperPhi g vMin vMax) (Set.Icc φMin φMax) ∧
      ∀ φ ∈ Set.Icc φMin φMax, auxLowerPhi g vMin vMax φ ≤ auxUpperPhi g vMin vMax φ :=
  auxV_contOn_and_le (continuous_uncurry_swap hg) hv

/-- Conservative planar trajectory bounding: for jointly continuous $(f, g)$ under one-step WCS
inward trapping on nonempty $[v_{\min}, v_{\max}] \times [\phi_{\min}, \phi_{\max}]$, every planar
orbit starting in that rectangle lies in $I_{kv} \times I_{k\phi}$ for all $k \in \mathbb{N}$. -/
theorem mem_Icc_prod_wcsIter_of_mem_Icc_prod {f g : ℝ → ℝ → ℝ} {vMin vMax φMin φMax : ℝ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (hv : vMin ≤ vMax) (hφ : φMin ≤ φMax)
    (htrapV : vMin ≤ (wcsStep (auxLowerV f φMin φMax) (auxUpperV f φMin φMax) (vMin, vMax)).1 ∧
      (wcsStep (auxLowerV f φMin φMax) (auxUpperV f φMin φMax) (vMin, vMax)).2 ≤ vMax)
    (htrapPhi :
      φMin ≤ (wcsStep (auxLowerPhi g vMin vMax) (auxUpperPhi g vMin vMax) (φMin, φMax)).1 ∧
        (wcsStep (auxLowerPhi g vMin vMax) (auxUpperPhi g vMin vMax) (φMin, φMax)).2 ≤ φMax)
    {v₀ φ₀ : ℝ} (hp₀ : (v₀, φ₀) ∈ Set.Icc vMin vMax ×ˢ Set.Icc φMin φMax) (k : ℕ) :
    ((fun p : ℝ × ℝ ↦ (f p.1 p.2, g p.1 p.2))^[k] (v₀, φ₀)) ∈
      Set.Icc (wcsIter (auxLowerV f φMin φMax) (auxUpperV f φMin φMax) (vMin, vMax) k).1
          (wcsIter (auxLowerV f φMin φMax) (auxUpperV f φMin φMax) (vMin, vMax) k).2 ×ˢ
        Set.Icc (wcsIter (auxLowerPhi g vMin vMax) (auxUpperPhi g vMin vMax) (φMin, φMax) k).1
          (wcsIter (auxLowerPhi g vMin vMax) (auxUpperPhi g vMin vMax) (φMin, φMax) k).2 := by
  rcases auxV_contOn_and_le (vMin := vMin) (vMax := vMax) hf hφ with ⟨hcVL, hcVU, hLUV⟩
  rcases auxV_contOn_and_le (vMin := φMin) (vMax := φMax) (continuous_uncurry_swap hg) hv with
    ⟨hcPL, hcPU, hLUP⟩
  induction k with
  | zero => exact hp₀
  | succ k ih =>
    rw [Function.iterate_succ_apply', wcsIter_succ, wcsIter_succ]
    rcases ih with ⟨ihV, ihP⟩
    have hsubV := Icc_wcsIter_subset_Icc (I₀ := (vMin, vMax)) hv hcVL hcVU hLUV htrapV k
    have hsubP := Icc_wcsIter_subset_Icc (I₀ := (φMin, φMax)) hφ hcPL hcPU hLUP htrapPhi k
    have hwfV := wcsIter_fst_le_snd (I₀ := (vMin, vMax)) hv hcVL hcVU hLUV htrapV k
    have hwfP := wcsIter_fst_le_snd (I₀ := (φMin, φMax)) hφ hcPL hcPU hLUP htrapPhi k
    exact ⟨⟨((isLeast_sInf_image_Icc hwfV (hcVL.mono hsubV)).2 ⟨_, ihV, rfl⟩).trans
        (auxLowerV_le_apply hf (hsubP ihP)),
      (apply_le_auxUpperV hf (hsubP ihP)).trans
        ((isGreatest_sSup_image_Icc hwfV (hcVU.mono hsubV)).2 ⟨_, ihV, rfl⟩)⟩,
      ⟨((isLeast_sInf_image_Icc hwfP (hcPL.mono hsubP)).2 ⟨_, ihP, rfl⟩).trans
        (auxLowerPhi_le_apply hg (hsubV ihV)),
      (apply_le_auxUpperPhi hg (hsubV ihV)).trans
        ((isGreatest_sSup_image_Icc hwfP (hcPU.mono hsubP)).2 ⟨_, ihP, rfl⟩)⟩⟩

/-- One-iterate conservative attracting-domain bound: under joint continuity and one-step WCS
inward trapping on nonempty $[v_{\min}, v_{\max}] \times [\phi_{\min}, \phi_{\max}]$, every planar
iterate with $k \ge 1$ starting in that rectangle lies in $I_{1v} \times I_{1\phi}$. -/
theorem mem_Icc_prod_wcsStep_of_one_le {f g : ℝ → ℝ → ℝ} {vMin vMax φMin φMax : ℝ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (hv : vMin ≤ vMax) (hφ : φMin ≤ φMax)
    (htrapV : vMin ≤ (wcsStep (auxLowerV f φMin φMax) (auxUpperV f φMin φMax) (vMin, vMax)).1 ∧
      (wcsStep (auxLowerV f φMin φMax) (auxUpperV f φMin φMax) (vMin, vMax)).2 ≤ vMax)
    (htrapPhi :
      φMin ≤ (wcsStep (auxLowerPhi g vMin vMax) (auxUpperPhi g vMin vMax) (φMin, φMax)).1 ∧
        (wcsStep (auxLowerPhi g vMin vMax) (auxUpperPhi g vMin vMax) (φMin, φMax)).2 ≤ φMax)
    {v₀ φ₀ : ℝ} (hp₀ : (v₀, φ₀) ∈ Set.Icc vMin vMax ×ˢ Set.Icc φMin φMax) {k : ℕ} (hk : 1 ≤ k) :
    ((fun p : ℝ × ℝ ↦ (f p.1 p.2, g p.1 p.2))^[k] (v₀, φ₀)) ∈
      Set.Icc (wcsStep (auxLowerV f φMin φMax) (auxUpperV f φMin φMax) (vMin, vMax)).1
          (wcsStep (auxLowerV f φMin φMax) (auxUpperV f φMin φMax) (vMin, vMax)).2 ×ˢ
        Set.Icc (wcsStep (auxLowerPhi g vMin vMax) (auxUpperPhi g vMin vMax) (φMin, φMax)).1
          (wcsStep (auxLowerPhi g vMin vMax) (auxUpperPhi g vMin vMax) (φMin, φMax)).2 := by
  have hmem := mem_Icc_prod_wcsIter_of_mem_Icc_prod hf hg hv hφ htrapV htrapPhi hp₀ k
  rcases auxV_contOn_and_le (vMin := vMin) (vMax := vMax) hf hφ with ⟨hcVL, hcVU, hLUV⟩
  rcases auxV_contOn_and_le (vMin := φMin) (vMax := φMax) (continuous_uncurry_swap hg) hv with
    ⟨hcPL, hcPU, hLUP⟩
  exact ⟨⟨(monotone_wcsIter_fst (I₀ := (vMin, vMax)) hv hcVL hcVU hLUV htrapV hk).trans hmem.1.1,
      hmem.1.2.trans (antitone_wcsIter_snd (I₀ := (vMin, vMax)) hv hcVL hcVU hLUV htrapV hk)⟩,
    ⟨(monotone_wcsIter_fst (I₀ := (φMin, φMax)) hφ hcPL hcPU hLUP htrapPhi hk).trans hmem.2.1,
      hmem.2.2.trans (antitone_wcsIter_snd (I₀ := (φMin, φMax)) hφ hcPL hcPU hLUP htrapPhi hk)⟩⟩

/-- Under joint continuity and one-step WCS inward trapping on nonempty
$[v_{\min}, v_{\max}] \times [\phi_{\min}, \phi_{\max}]$, the WCS limit box
$[p_v, q_v] \times [p_\phi, q_\phi]$ is forward invariant under $(f, g)$. -/
theorem mapsTo_Icc_prod_wcsLimit {f g : ℝ → ℝ → ℝ} {vMin vMax φMin φMax : ℝ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (hv : vMin ≤ vMax) (hφ : φMin ≤ φMax)
    (htrapV : vMin ≤ (wcsStep (auxLowerV f φMin φMax) (auxUpperV f φMin φMax) (vMin, vMax)).1 ∧
      (wcsStep (auxLowerV f φMin φMax) (auxUpperV f φMin φMax) (vMin, vMax)).2 ≤ vMax)
    (htrapPhi :
      φMin ≤ (wcsStep (auxLowerPhi g vMin vMax) (auxUpperPhi g vMin vMax) (φMin, φMax)).1 ∧
        (wcsStep (auxLowerPhi g vMin vMax) (auxUpperPhi g vMin vMax) (φMin, φMax)).2 ≤ φMax) :
    let Lv := wcsLimit (auxLowerV f φMin φMax) (auxUpperV f φMin φMax) (vMin, vMax)
    let Lφ := wcsLimit (auxLowerPhi g vMin vMax) (auxUpperPhi g vMin vMax) (φMin, φMax)
    Set.MapsTo (fun p : ℝ × ℝ ↦ (f p.1 p.2, g p.1 p.2))
      (Set.Icc Lv.1 Lv.2 ×ˢ Set.Icc Lφ.1 Lφ.2) (Set.Icc Lv.1 Lv.2 ×ˢ Set.Icc Lφ.1 Lφ.2) := by
  intro Lv Lφ p hp
  rcases auxV_contOn_and_le (vMin := vMin) (vMax := vMax) hf hφ with ⟨hcVL, hcVU, hLUV⟩
  rcases auxPhi_contOn_and_le (φMin := φMin) (φMax := φMax) hg hv with ⟨hcPL, hcPU, hLUP⟩
  have hfixV := wcsStep_wcsLimit (I₀ := (vMin, vMax)) hv hcVL hcVU hLUV htrapV
  have hfixP := wcsStep_wcsLimit (I₀ := (φMin, φMax)) hφ hcPL hcPU hLUP htrapPhi
  have hwfV := wcsLimit_fst_le_snd (I₀ := (vMin, vMax)) hv hcVL hcVU hLUV htrapV
  have hwfP := wcsLimit_fst_le_snd (I₀ := (φMin, φMax)) hφ hcPL hcPU hLUP htrapPhi
  have hsubV := Icc_wcsLimit_subset_Icc (I₀ := (vMin, vMax)) hv hcVL hcVU hLUV htrapV
  have hsubP := Icc_wcsLimit_subset_Icc (I₀ := (φMin, φMax)) hφ hcPL hcPU hLUP htrapPhi
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [← congrArg Prod.fst hfixV]
    exact ((isLeast_sInf_image_Icc hwfV (hcVL.mono hsubV)).2 ⟨p.1, hp.1, rfl⟩).trans
      (auxLowerV_le_apply hf (hsubP hp.2))
  · rw [← congrArg Prod.snd hfixV]
    exact (apply_le_auxUpperV hf (hsubP hp.2)).trans
      ((isGreatest_sSup_image_Icc hwfV (hcVU.mono hsubV)).2 ⟨p.1, hp.1, rfl⟩)
  · rw [← congrArg Prod.fst hfixP]
    exact ((isLeast_sInf_image_Icc hwfP (hcPL.mono hsubP)).2 ⟨p.2, hp.2, rfl⟩).trans
      (auxLowerPhi_le_apply hg (hsubV hp.1))
  · rw [← congrArg Prod.snd hfixP]
    exact (apply_le_auxUpperPhi hg (hsubV hp.1)).trans
      ((isGreatest_sSup_image_Icc hwfP (hcPU.mono hsubP)).2 ⟨p.2, hp.2, rfl⟩)

/-- Under joint continuity and one-step WCS inward trapping on nonempty
$[v_{\min}, v_{\max}] \times [\phi_{\min}, \phi_{\max}]$, planar iterates uniformly enter
$(p_v - \varepsilon, q_v + \varepsilon) \times (p_\phi - \varepsilon, q_\phi + \varepsilon)$ for
every $\varepsilon > 0$. -/
theorem exists_forall_mem_Ioo_prod_wcsLimit {f g : ℝ → ℝ → ℝ} {vMin vMax φMin φMax ε : ℝ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (hv : vMin ≤ vMax) (hφ : φMin ≤ φMax)
    (htrapV : vMin ≤ (wcsStep (auxLowerV f φMin φMax) (auxUpperV f φMin φMax) (vMin, vMax)).1 ∧
      (wcsStep (auxLowerV f φMin φMax) (auxUpperV f φMin φMax) (vMin, vMax)).2 ≤ vMax)
    (htrapPhi :
      φMin ≤ (wcsStep (auxLowerPhi g vMin vMax) (auxUpperPhi g vMin vMax) (φMin, φMax)).1 ∧
        (wcsStep (auxLowerPhi g vMin vMax) (auxUpperPhi g vMin vMax) (φMin, φMax)).2 ≤ φMax)
    (hε : 0 < ε) :
    let Lv := wcsLimit (auxLowerV f φMin φMax) (auxUpperV f φMin φMax) (vMin, vMax)
    let Lφ := wcsLimit (auxLowerPhi g vMin vMax) (auxUpperPhi g vMin vMax) (φMin, φMax)
    ∃ K : ℕ, ∀ k ≥ K, ∀ p₀ ∈ Set.Icc vMin vMax ×ˢ Set.Icc φMin φMax,
      ((fun p : ℝ × ℝ ↦ (f p.1 p.2, g p.1 p.2))^[k] p₀) ∈
        Set.Ioo (Lv.1 - ε) (Lv.2 + ε) ×ˢ Set.Ioo (Lφ.1 - ε) (Lφ.2 + ε) := by
  intro Lv Lφ
  rcases auxV_contOn_and_le (vMin := vMin) (vMax := vMax) hf hφ with ⟨hcVL, hcVU, hLUV⟩
  rcases auxV_contOn_and_le (vMin := φMin) (vMax := φMax) (continuous_uncurry_swap hg) hv with
    ⟨hcPL, hcPU, hLUP⟩
  have evVL := (tendsto_wcsIter_fst (I₀ := (vMin, vMax)) hv hcVL hcVU hLUV htrapV).eventually
    (Ioi_mem_nhds (sub_lt_self Lv.1 hε))
  have evVU := (tendsto_wcsIter_snd (I₀ := (vMin, vMax)) hv hcVL hcVU hLUV htrapV).eventually
    (Iio_mem_nhds (lt_add_of_pos_right Lv.2 hε))
  have evPL := (tendsto_wcsIter_fst (I₀ := (φMin, φMax)) hφ hcPL hcPU hLUP htrapPhi).eventually
    (Ioi_mem_nhds (sub_lt_self Lφ.1 hε))
  have evPU := (tendsto_wcsIter_snd (I₀ := (φMin, φMax)) hφ hcPL hcPU hLUP htrapPhi).eventually
    (Iio_mem_nhds (lt_add_of_pos_right Lφ.2 hε))
  rcases Filter.eventually_atTop.mp (evVL.and (evVU.and (evPL.and evPU))) with ⟨K, hK⟩
  refine ⟨K, fun k hk ⟨v₀, φ₀⟩ hp₀ ↦ ?_⟩
  rcases hK k hk with ⟨h1, h2, h3, h4⟩
  have hmem := mem_Icc_prod_wcsIter_of_mem_Icc_prod hf hg hv hφ htrapV htrapPhi hp₀ k
  exact ⟨⟨lt_of_lt_of_le h1 hmem.1.1, lt_of_le_of_lt hmem.1.2 h2⟩,
    ⟨lt_of_lt_of_le h3 hmem.2.1, lt_of_le_of_lt hmem.2.2 h4⟩⟩

/-- Under joint continuity and one-step WCS inward trapping on nonempty
$[v_{\min}, v_{\max}] \times [\phi_{\min}, \phi_{\max}]$, every orbit starting in that rectangle
eventually enters any open $\varepsilon$-neighborhood of the WCS limit box. -/
theorem eventually_mem_Ioo_prod_wcsLimit {f g : ℝ → ℝ → ℝ} {vMin vMax φMin φMax ε : ℝ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (hv : vMin ≤ vMax) (hφ : φMin ≤ φMax)
    (htrapV : vMin ≤ (wcsStep (auxLowerV f φMin φMax) (auxUpperV f φMin φMax) (vMin, vMax)).1 ∧
      (wcsStep (auxLowerV f φMin φMax) (auxUpperV f φMin φMax) (vMin, vMax)).2 ≤ vMax)
    (htrapPhi :
      φMin ≤ (wcsStep (auxLowerPhi g vMin vMax) (auxUpperPhi g vMin vMax) (φMin, φMax)).1 ∧
        (wcsStep (auxLowerPhi g vMin vMax) (auxUpperPhi g vMin vMax) (φMin, φMax)).2 ≤ φMax)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Set.Icc vMin vMax ×ˢ Set.Icc φMin φMax) (hε : 0 < ε) :
    let Lv := wcsLimit (auxLowerV f φMin φMax) (auxUpperV f φMin φMax) (vMin, vMax)
    let Lφ := wcsLimit (auxLowerPhi g vMin vMax) (auxUpperPhi g vMin vMax) (φMin, φMax)
    ∀ᶠ k in Filter.atTop, ((fun p : ℝ × ℝ ↦ (f p.1 p.2, g p.1 p.2))^[k] p₀) ∈
      Set.Ioo (Lv.1 - ε) (Lv.2 + ε) ×ˢ Set.Ioo (Lφ.1 - ε) (Lφ.2 + ε) := by
  intro Lv Lφ
  obtain ⟨K, hK⟩ := exists_forall_mem_Ioo_prod_wcsLimit hf hg hv hφ htrapV htrapPhi hε
  exact Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ hK k hk p₀ hp₀⟩

/-! ### 3. Sharp attracting-domain bounds, antitone two-cycles, and counterexamples -/

/-- Strict one-step endpoint contraction from disjoint extrema: for continuous $\xi_L, \xi_U$ on a
nonempty compact interval $[J_1, J_2]$, if a nonempty subinterval $[I_1, I_2] \subseteq [J_1, J_2]$
excludes all global maximizers of $\xi_U$ and global minimizers of $\xi_L$ on $[J_1, J_2]$, then
`wcsStep ξL ξU` strictly contracts both endpoints. -/
theorem wcsStep_strict_contract_of_disjoint_extrema {ξL ξU : ℝ → ℝ} {J I : ℝ × ℝ}
    (hJ : J.1 ≤ J.2) (hI : I.1 ≤ I.2) (hIJ : Set.Icc I.1 I.2 ⊆ Set.Icc J.1 J.2)
    (hcontL : ContinuousOn ξL (Set.Icc J.1 J.2)) (hcontU : ContinuousOn ξU (Set.Icc J.1 J.2))
    (hdisjU : {x ∈ Set.Icc J.1 J.2 | IsGreatest (ξU '' Set.Icc J.1 J.2) (ξU x)} ∩
      Set.Icc I.1 I.2 = ∅)
    (hdisjL : {x ∈ Set.Icc J.1 J.2 | IsLeast (ξL '' Set.Icc J.1 J.2) (ξL x)} ∩
      Set.Icc I.1 I.2 = ∅) :
    (wcsStep ξL ξU J).1 < (wcsStep ξL ξU I).1 ∧ (wcsStep ξL ξU I).2 < (wcsStep ξL ξU J).2 := by
  have hm := wcsStep_mono_Icc hI hJ hIJ hcontL hcontU
  refine ⟨lt_of_le_of_ne hm.1 fun heq ↦ ?_, lt_of_le_of_ne hm.2 fun heq ↦ ?_⟩
  · obtain ⟨x₀, hx₀I, hx₀eq⟩ := (isLeast_sInf_image_Icc hI (hcontL.mono hIJ)).1
    have hj := isLeast_sInf_image_Icc hJ hcontL
    have hs : sInf (ξL '' Set.Icc J.1 J.2) = ξL x₀ := heq.trans hx₀eq.symm
    rw [hs] at hj
    exact Set.eq_empty_iff_forall_notMem.mp hdisjL x₀ ⟨⟨hIJ hx₀I, hj⟩, hx₀I⟩
  · obtain ⟨y₀, hy₀I, hy₀eq⟩ := (isGreatest_sSup_image_Icc hI (hcontU.mono hIJ)).1
    have hj := isGreatest_sSup_image_Icc hJ hcontU
    have hs : sSup (ξU '' Set.Icc J.1 J.2) = ξU y₀ := heq.symm.trans hy₀eq.symm
    rw [hs] at hj
    exact Set.eq_empty_iff_forall_notMem.mp hdisjU y₀ ⟨⟨hIJ hy₀I, hj⟩, hy₀I⟩

/-- Iterate-level strict endpoint contraction: under continuous envelopes $\xi_L \le \xi_U$ and
one-step inward trapping on nonempty $I_0$, if the $k$-th WCS interval $I_k$ ($k \ge 1$) excludes
all global maximizers of $\xi_U$ and global minimizers of $\xi_L$ on $I_{k-1}$, then
$(I_k)_1 < (I_{k+1})_1$ and $(I_{k+1})_2 < (I_k)_2$. -/
theorem wcsIter_strict_contract_of_disjoint_extrema {ξL ξU : ℝ → ℝ} {I₀ : ℝ × ℝ} {k : ℕ}
    (hI₀ : I₀.1 ≤ I₀.2)
    (hcontL : ContinuousOn ξL (Set.Icc I₀.1 I₀.2)) (hcontU : ContinuousOn ξU (Set.Icc I₀.1 I₀.2))
    (hLU : ∀ x ∈ Set.Icc I₀.1 I₀.2, ξL x ≤ ξU x)
    (htrap : I₀.1 ≤ (wcsStep ξL ξU I₀).1 ∧ (wcsStep ξL ξU I₀).2 ≤ I₀.2) (hk : 1 ≤ k)
    (hdisjU : {x ∈ Set.Icc (wcsIter ξL ξU I₀ (k - 1)).1 (wcsIter ξL ξU I₀ (k - 1)).2 |
        IsGreatest (ξU '' Set.Icc (wcsIter ξL ξU I₀ (k - 1)).1
          (wcsIter ξL ξU I₀ (k - 1)).2) (ξU x)} ∩
      Set.Icc (wcsIter ξL ξU I₀ k).1 (wcsIter ξL ξU I₀ k).2 = ∅)
    (hdisjL : {x ∈ Set.Icc (wcsIter ξL ξU I₀ (k - 1)).1 (wcsIter ξL ξU I₀ (k - 1)).2 |
        IsLeast (ξL '' Set.Icc (wcsIter ξL ξU I₀ (k - 1)).1
          (wcsIter ξL ξU I₀ (k - 1)).2) (ξL x)} ∩
      Set.Icc (wcsIter ξL ξU I₀ k).1 (wcsIter ξL ξU I₀ k).2 = ∅) :
    (wcsIter ξL ξU I₀ k).1 < (wcsIter ξL ξU I₀ (k + 1)).1 ∧
      (wcsIter ξL ξU I₀ (k + 1)).2 < (wcsIter ξL ξU I₀ k).2 := by
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hsubJ := Icc_wcsIter_subset_Icc hI₀ hcontL hcontU hLU htrap (k - 1)
  have hIJ : Set.Icc (wcsIter ξL ξU I₀ k).1 (wcsIter ξL ξU I₀ k).2 ⊆
      Set.Icc (wcsIter ξL ξU I₀ (k - 1)).1 (wcsIter ξL ξU I₀ (k - 1)).2 := by
    simpa only [hk_eq] using Icc_wcsIter_succ_subset hI₀ hcontL hcontU hLU htrap (k - 1)
  simpa only [← wcsIter_succ, hk_eq] using wcsStep_strict_contract_of_disjoint_extrema
    (wcsIter_fst_le_snd hI₀ hcontL hcontU hLU htrap (k - 1))
    (wcsIter_fst_le_snd hI₀ hcontL hcontU hLU htrap k)
    hIJ (hcontL.mono hsubJ) (hcontU.mono hsubJ) hdisjU hdisjL

/-- Affine velocity map $f(v, \phi) = \tfrac{1}{2} v - \tfrac{1}{10} \phi + \tfrac{9}{20}$, whose
strictly increasing velocity envelopes separate the WCS limit interval from the alternating
two-cycle of $\xi_L \circ \xi_U$. -/
noncomputable def errataPart1MapF (v φ : ℝ) : ℝ :=
  (1 / 2) * v - (1 / 10) * φ + 9 / 20

/-- Companion affine phase map $g(v, \phi) = \tfrac{1}{2} \phi + \tfrac{11}{100}$, whose WCS
iterates on $[1/5, 1/2]$ satisfy strict inward trapping and disjoint previous-step extrema for all
$k \ge 1$. -/
noncomputable def errataPart1MapG : ℝ → ℝ → ℝ :=
  fun _ φ ↦ (1 / 2) * φ + 11 / 100

theorem errataPart1MapF_def (v φ : ℝ) :
    errataPart1MapF v φ = (1 / 2) * v - (1 / 10) * φ + 9 / 20 := rfl

theorem errataPart1MapG_def (v φ : ℝ) :
    errataPart1MapG v φ = (1 / 2) * φ + 11 / 100 := rfl

/-- Inclusion of the rectangle $[7/10, 1] \times [1/5, 1/2]$ inside
$[7/10, 1] \times [1/5, \pi/3]$. -/
theorem errataPart1_domain_subset_r1Plus :
    Set.Icc (7 / 10 : ℝ) 1 ×ˢ Set.Icc (1 / 5 : ℝ) (1 / 2) ⊆
      Set.Icc (7 / 10) 1 ×ˢ Set.Icc (1 / 5) (Real.pi / 3) :=
  Set.prod_mono Set.Subset.rfl (Set.Icc_subset_Icc le_rfl (by linarith [Real.two_le_pi]))

/-- Closed-form upper velocity envelope of `errataPart1MapF` on $[1/5, 1/2]$. -/
theorem auxUpperV_errataPart1MapF (v : ℝ) :
    auxUpperV errataPart1MapF (1 / 5) (1 / 2) v = (1 / 2) * v + 43 / 100 := by
  rw [auxUpperV_eq_of_antitoneOn (fun a _ b _ hab ↦ by simp only [errataPart1MapF]; linarith)
    (by norm_num)]
  simp only [errataPart1MapF]; ring

/-- Closed-form lower velocity envelope of `errataPart1MapF` on $[1/5, 1/2]$. -/
theorem auxLowerV_errataPart1MapF (v : ℝ) :
    auxLowerV errataPart1MapF (1 / 5) (1 / 2) v = (1 / 2) * v + 2 / 5 := by
  rw [auxLowerV_eq_of_antitoneOn (fun a _ b _ hab ↦ by simp only [errataPart1MapF]; linarith)
    (by norm_num)]
  simp only [errataPart1MapF]; ring

private lemma wcsIter_half_affine {ξL ξU : ℝ → ℝ} {p q dL dU : ℝ}
    (hξL : ∀ x, ξL x = (1 / 2) * x + p / 2) (hξU : ∀ x, ξU x = (1 / 2) * x + q / 2)
    (hpq : p ≤ q) (hdL : 0 < dL) (hdU : 0 < dU) (k : ℕ) :
    wcsIter ξL ξU (p - dL, q + dU) k = (p - dL / 2 ^ k, q + dU / 2 ^ k) := by
  induction k with
  | zero => ext <;> simp
  | succ k ih =>
    rw [wcsIter_succ, ih]
    have hle : p - dL / 2 ^ k ≤ q + dU / 2 ^ k := by
      linarith [div_pos hdL (pow_pos (by norm_num : (0 : ℝ) < 2) k),
        div_pos hdU (pow_pos (by norm_num : (0 : ℝ) < 2) k)]
    ext
    · simp only [wcsStep_fst]
      rw [sInf_image_Icc_eq_left_of_monotoneOn (fun x _ y _ hxy ↦ by rw [hξL, hξL]; linarith) hle,
        hξL, pow_succ]; ring
    · simp only [wcsStep_snd]
      rw [sSup_image_Icc_eq_right_of_monotoneOn (fun x _ y _ hxy ↦ by rw [hξU, hξU]; linarith) hle,
        hξU, pow_succ]; ring

private lemma disjoint_extrema_half_affine {ξL ξU : ℝ → ℝ} {p q dL dU : ℝ}
    (hξL : ∀ x, ξL x = (1 / 2) * x + p / 2) (hξU : ∀ x, ξU x = (1 / 2) * x + q / 2)
    (hpq : p ≤ q) (hdL : 0 < dL) (hdU : 0 < dU) {k : ℕ} (hk : 1 ≤ k) :
    let I₀ := (p - dL, q + dU)
    {x ∈ Set.Icc (wcsIter ξL ξU I₀ (k - 1)).1 (wcsIter ξL ξU I₀ (k - 1)).2 |
        IsGreatest (ξU '' Set.Icc (wcsIter ξL ξU I₀ (k - 1)).1 (wcsIter ξL ξU I₀ (k - 1)).2)
          (ξU x)} ∩ Set.Icc (wcsIter ξL ξU I₀ k).1 (wcsIter ξL ξU I₀ k).2 = ∅ ∧
      {x ∈ Set.Icc (wcsIter ξL ξU I₀ (k - 1)).1 (wcsIter ξL ξU I₀ (k - 1)).2 |
        IsLeast (ξL '' Set.Icc (wcsIter ξL ξU I₀ (k - 1)).1 (wcsIter ξL ξU I₀ (k - 1)).2)
          (ξL x)} ∩ Set.Icc (wcsIter ξL ξU I₀ k).1 (wcsIter ξL ξU I₀ k).2 = ∅ := by
  intro I₀
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  have hmsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  rw [hmsub, wcsIter_half_affine hξL hξU hpq hdL hdU m,
    wcsIter_half_affine hξL hξU hpq hdL hdU (m + 1)]
  have hp2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hle_m : p - dL / 2 ^ m ≤ q + dU / 2 ^ m := by linarith [div_pos hdL hp2, div_pos hdU hp2]
  have hltU : dU / 2 ^ (m + 1) < dU / 2 ^ m := by
    rw [pow_succ, div_mul_eq_div_div]; linarith [div_pos hdU hp2]
  have hltL : dL / 2 ^ (m + 1) < dL / 2 ^ m := by
    rw [pow_succ, div_mul_eq_div_div]; linarith [div_pos hdL hp2]
  refine ⟨Set.eq_empty_iff_forall_notMem.mpr ?_, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  · rintro x ⟨⟨_, hx2⟩, hxI⟩
    have hub := hx2.2 ⟨q + dU / 2 ^ m, ⟨hle_m, le_rfl⟩, rfl⟩
    rw [hξU, hξU] at hub; linarith [hxI.2]
  · rintro x ⟨⟨_, hx2⟩, hxI⟩
    have hlb := hx2.2 ⟨p - dL / 2 ^ m, ⟨le_rfl, hle_m⟩, rfl⟩
    rw [hξL, hξL] at hlb; linarith [hxI.1]

/-- Exact WCS iterates of `errataPart1MapF` from $I_{0v} = [7/10, 1]$ for all $k \in \mathbb{N}$. -/
theorem wcsIter_errataPart1MapF (k : ℕ) :
    wcsIter (auxLowerV errataPart1MapF (1 / 5) (1 / 2))
        (auxUpperV errataPart1MapF (1 / 5) (1 / 2)) (7 / 10, 1) k =
      (4 / 5 - (1 / 10) / 2 ^ k, 43 / 50 + (7 / 50) / 2 ^ k) := by
  have heq : ((7 / 10 : ℝ), (1 : ℝ)) = (4 / 5 - 1 / 10, 43 / 50 + 7 / 50) := by ext <;> norm_num
  rw [heq]
  exact wcsIter_half_affine (fun x ↦ by rw [auxLowerV_errataPart1MapF]; ring)
    (fun x ↦ by rw [auxUpperV_errataPart1MapF]; ring) (by norm_num) (by norm_num) (by norm_num) k

/-- On $[7/10, 1]$ with phase range $[1/5, 1/2]$, `errataPart1MapF` satisfies strict one-step WCS
inward trapping, and at every iterate $k \ge 1$ the $k$-th WCS interval is disjoint from the global
maximizers of $\xi_U$ and global minimizers of $\xi_L$ on the $(k - 1)$-st WCS interval. -/
theorem errataPart1MapF_strict_inward_and_disjoint_extrema :
    let ξL := auxLowerV errataPart1MapF (1 / 5) (1 / 2)
    let ξU := auxUpperV errataPart1MapF (1 / 5) (1 / 2)
    (7 / 10 : ℝ) < (wcsStep ξL ξU (7 / 10, 1)).1 ∧ (wcsStep ξL ξU (7 / 10, 1)).2 < 1 ∧
      ∀ k ≥ 1,
        {x ∈ Set.Icc (wcsIter ξL ξU (7 / 10, 1) (k - 1)).1
            (wcsIter ξL ξU (7 / 10, 1) (k - 1)).2 |
          IsGreatest (ξU '' Set.Icc (wcsIter ξL ξU (7 / 10, 1) (k - 1)).1
            (wcsIter ξL ξU (7 / 10, 1) (k - 1)).2) (ξU x)} ∩
          Set.Icc (wcsIter ξL ξU (7 / 10, 1) k).1 (wcsIter ξL ξU (7 / 10, 1) k).2 = ∅ ∧
        {x ∈ Set.Icc (wcsIter ξL ξU (7 / 10, 1) (k - 1)).1
            (wcsIter ξL ξU (7 / 10, 1) (k - 1)).2 |
          IsLeast (ξL '' Set.Icc (wcsIter ξL ξU (7 / 10, 1) (k - 1)).1
            (wcsIter ξL ξU (7 / 10, 1) (k - 1)).2) (ξL x)} ∩
          Set.Icc (wcsIter ξL ξU (7 / 10, 1) k).1 (wcsIter ξL ξU (7 / 10, 1) k).2 = ∅ := by
  intro ξL ξU
  have h1 : wcsStep ξL ξU (7 / 10, 1) = (4 / 5 - (1 / 10) / 2 ^ 1, 43 / 50 + (7 / 50) / 2 ^ 1) :=
    wcsIter_errataPart1MapF 1
  have heq : ((7 / 10 : ℝ), (1 : ℝ)) = (4 / 5 - 1 / 10, 43 / 50 + 7 / 50) := by ext <;> norm_num
  refine ⟨by rw [h1]; norm_num, by rw [h1]; norm_num, fun k hk ↦ ?_⟩
  rw [heq]
  exact disjoint_extrema_half_affine
    (fun x ↦ by change auxLowerV _ _ _ x = _; rw [auxLowerV_errataPart1MapF]; ring)
    (fun x ↦ by change auxUpperV _ _ _ x = _; rw [auxUpperV_errataPart1MapF]; ring)
    (by norm_num) (by norm_num) (by norm_num) hk

/-- For the strictly increasing envelopes of `errataPart1MapF` on $[7/10, 1] \times [1/5, 1/2]$,
the WCS limit is $(4/5, 43/50)$ with $\xi_U(4/5) = \xi_L(43/50) = 83/100$ (so $\xi_U(4/5) \ne
43/50$ and $\xi_L(43/50) \ne 4/5$), whereas $(\xi_L \circ \xi_U)^k(v_0) \to 41/50$ with
$\xi_U(41/50) = 21/25$, excluding the fixed velocity $43/50$ at $\phi = 1/5$. -/
theorem wcsLimit_errataPart1MapF_and_refute_pvqv :
    let ξL := auxLowerV errataPart1MapF (1 / 5) (1 / 2)
    let ξU := auxUpperV errataPart1MapF (1 / 5) (1 / 2)
    wcsLimit ξL ξU (7 / 10, 1) = (4 / 5, 43 / 50) ∧
      ξU (4 / 5) = 83 / 100 ∧ ξU (4 / 5) ≠ 43 / 50 ∧
      ξL (43 / 50) = 83 / 100 ∧ ξL (43 / 50) ≠ 4 / 5 ∧
      (∀ v₀ : ℝ, Filter.Tendsto (fun k ↦ (ξL ∘ ξU)^[k] v₀) Filter.atTop (nhds (41 / 50))) ∧
      ξU (41 / 50) = 21 / 25 ∧
      (errataPart1MapF (43 / 50) (1 / 5), (1 / 5 : ℝ)) = (43 / 50, 1 / 5) ∧
      (43 / 50 : ℝ) ∉ Set.Icc (41 / 50) (21 / 25) := by
  intro ξL ξU
  have hξL : ∀ v, ξL v = (1 / 2) * v + 2 / 5 := auxLowerV_errataPart1MapF
  have hξU : ∀ v, ξU v = (1 / 2) * v + 43 / 100 := auxUpperV_errataPart1MapF
  have hfcont : Continuous (Function.uncurry errataPart1MapF) := by
    change Continuous fun p : ℝ × ℝ ↦ (1 / 2) * p.1 - (1 / 10) * p.2 + 9 / 20
    fun_prop
  have hcL : ContinuousOn ξL (Set.Icc (7 / 10) 1) :=
    (continuous_auxLowerV hfcont (by norm_num)).continuousOn
  have hcU : ContinuousOn ξU (Set.Icc (7 / 10) 1) :=
    (continuous_auxUpperV hfcont (by norm_num)).continuousOn
  have hLU : ∀ v ∈ Set.Icc (7 / 10 : ℝ) 1, ξL v ≤ ξU v :=
    fun v _ ↦ auxLowerV_le_auxUpperV hfcont (by norm_num) v
  have hs := errataPart1MapF_strict_inward_and_disjoint_extrema
  have htrap : (7 / 10 : ℝ) ≤ (wcsStep ξL ξU (7 / 10, 1)).1 ∧
      (wcsStep ξL ξU (7 / 10, 1)).2 ≤ 1 := ⟨hs.1.le, hs.2.1.le⟩
  have htpow : Filter.Tendsto (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k)) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ht1 : Filter.Tendsto (fun k ↦ (wcsIter ξL ξU (7 / 10, 1) k).1)
      Filter.atTop (nhds (4 / 5)) := by
    have heq : (fun k ↦ (wcsIter ξL ξU (7 / 10, 1) k).1) =
        fun k ↦ (4 / 5 : ℝ) - (1 / 10 : ℝ) * ((1 / 2 : ℝ) ^ k) := by
      funext k; rw [wcsIter_errataPart1MapF k, one_div_pow]; ring
    rw [heq]
    have h0 := (tendsto_const_nhds (x := (4 / 5 : ℝ))).sub (htpow.const_mul (1 / 10 : ℝ))
    simp only [mul_zero, sub_zero] at h0
    exact h0
  have ht2 : Filter.Tendsto (fun k ↦ (wcsIter ξL ξU (7 / 10, 1) k).2)
      Filter.atTop (nhds (43 / 50)) := by
    have heq : (fun k ↦ (wcsIter ξL ξU (7 / 10, 1) k).2) =
        fun k ↦ (43 / 50 : ℝ) + (7 / 50 : ℝ) * ((1 / 2 : ℝ) ^ k) := by
      funext k; rw [wcsIter_errataPart1MapF k, one_div_pow]; ring
    rw [heq]
    have h0 := (tendsto_const_nhds (x := (43 / 50 : ℝ))).add (htpow.const_mul (7 / 50 : ℝ))
    simp only [mul_zero, add_zero] at h0
    exact h0
  have hlim : wcsLimit ξL ξU (7 / 10, 1) = (4 / 5, 43 / 50) := Prod.ext
    (tendsto_nhds_unique
      (tendsto_wcsIter_fst (I₀ := (7 / 10, 1)) (by norm_num) hcL hcU hLU htrap) ht1)
    (tendsto_nhds_unique
      (tendsto_wcsIter_snd (I₀ := (7 / 10, 1)) (by norm_num) hcL hcU hLU htrap) ht2)
  have hgen : ∀ v₀ : ℝ, ∀ k : ℕ, (ξL ∘ ξU)^[k] v₀ = 41 / 50 + (v₀ - 41 / 50) * (1 / 4) ^ k := by
    intro v₀ k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.comp_apply, hξU, hξL, pow_succ]
      ring
  refine ⟨hlim, by rw [hξU]; norm_num, by rw [hξU]; norm_num, by rw [hξL]; norm_num,
    by rw [hξL]; norm_num, fun v₀ ↦ ?_, by rw [hξU]; norm_num,
    by ext <;> norm_num [errataPart1MapF], by simp only [Set.mem_Icc]; norm_num⟩
  simp_rw [hgen v₀]
  have ht4 : Filter.Tendsto (fun k : ℕ ↦ ((1 / 4 : ℝ) ^ k)) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h0 := (tendsto_const_nhds (x := (41 / 50 : ℝ))).add (ht4.const_mul (v₀ - 41 / 50))
  simp only [mul_zero, add_zero] at h0
  exact h0

/-- Coupled planar counterexample without antitone envelopes: `errataPart1MapG` on $[1/5, 1/2]$
with velocity range $[7/10, 1]$ satisfies strict one-step WCS inward trapping and disjoint
previous-step envelope extrema for all $k \ge 1$, while `(errataPart1MapF, errataPart1MapG)` has
an interior fixed point $(107/125, 11/50) \in [7/10, 1] \times [1/5, 1/2]$ whose first coordinate
lies outside $[41/50, 21/25]$. -/
theorem errataPart1_joint_disproof :
    let ηL := auxLowerPhi errataPart1MapG (7 / 10) 1
    let ηU := auxUpperPhi errataPart1MapG (7 / 10) 1
    (1 / 5 : ℝ) < (wcsStep ηL ηU (1 / 5, 1 / 2)).1 ∧
      (wcsStep ηL ηU (1 / 5, 1 / 2)).2 < 1 / 2 ∧
      (∀ k ≥ 1,
        {φ ∈ Set.Icc (wcsIter ηL ηU (1 / 5, 1 / 2) (k - 1)).1
            (wcsIter ηL ηU (1 / 5, 1 / 2) (k - 1)).2 |
          IsGreatest (ηU '' Set.Icc (wcsIter ηL ηU (1 / 5, 1 / 2) (k - 1)).1
            (wcsIter ηL ηU (1 / 5, 1 / 2) (k - 1)).2) (ηU φ)} ∩
          Set.Icc (wcsIter ηL ηU (1 / 5, 1 / 2) k).1 (wcsIter ηL ηU (1 / 5, 1 / 2) k).2 = ∅ ∧
        {φ ∈ Set.Icc (wcsIter ηL ηU (1 / 5, 1 / 2) (k - 1)).1
            (wcsIter ηL ηU (1 / 5, 1 / 2) (k - 1)).2 |
          IsLeast (ηL '' Set.Icc (wcsIter ηL ηU (1 / 5, 1 / 2) (k - 1)).1
            (wcsIter ηL ηU (1 / 5, 1 / 2) (k - 1)).2) (ηL φ)} ∩
          Set.Icc (wcsIter ηL ηU (1 / 5, 1 / 2) k).1 (wcsIter ηL ηU (1 / 5, 1 / 2) k).2 = ∅) ∧
      ((107 / 125 : ℝ), (11 / 50 : ℝ)) ∈ Set.Icc (7 / 10) 1 ×ˢ Set.Icc (1 / 5) (1 / 2) ∧
      (errataPart1MapF (107 / 125) (11 / 50), errataPart1MapG (107 / 125) (11 / 50)) =
        (107 / 125, 11 / 50) ∧
      (107 / 125 : ℝ) ∉ Set.Icc (41 / 50) (21 / 25) := by
  intro ηL ηU
  have hηL : ∀ φ, ηL φ = (1 / 2) * φ + (11 / 50) / 2 := fun φ ↦ by
    have h := sInf_image_Icc_eq_left_of_monotoneOn (h := fun v ↦ errataPart1MapG v φ)
      (fun _ _ _ _ _ ↦ le_rfl) (by norm_num : (7 / 10 : ℝ) ≤ 1)
    change sInf _ = _ at h ⊢; rw [h]; norm_num [errataPart1MapG]
  have hηU : ∀ φ, ηU φ = (1 / 2) * φ + (11 / 50) / 2 := fun φ ↦ by
    have h := sSup_image_Icc_eq_right_of_monotoneOn (h := fun v ↦ errataPart1MapG v φ)
      (fun _ _ _ _ _ ↦ le_rfl) (by norm_num : (7 / 10 : ℝ) ≤ 1)
    change sSup _ = _ at h ⊢; rw [h]; norm_num [errataPart1MapG]
  have heq : ((1 / 5 : ℝ), (1 / 2 : ℝ)) = (11 / 50 - 1 / 50, 11 / 50 + 7 / 25) := by
    ext <;> norm_num
  have hstep1 : wcsStep ηL ηU (1 / 5, 1 / 2) =
      (11 / 50 - (1 / 50) / 2 ^ 1, 11 / 50 + (7 / 25) / 2 ^ 1) := by
    change wcsIter ηL ηU (1 / 5, 1 / 2) 1 = _
    rw [heq]
    exact wcsIter_half_affine hηL hηU le_rfl (by norm_num) (by norm_num) 1
  refine ⟨by rw [hstep1]; norm_num, by rw [hstep1]; norm_num, fun k hk ↦ ?_,
    by simp only [Set.mem_prod, Set.mem_Icc]; norm_num,
    by ext <;> norm_num [errataPart1MapF, errataPart1MapG],
    by simp only [Set.mem_Icc]; norm_num⟩
  rw [heq]
  exact disjoint_extrema_half_affine hηL hηU le_rfl (by norm_num) (by norm_num) hk

/-- If $p_v < q_v$, $\xi_L$ is strictly antitone on $[p_v, q_v]$, and $p_v = \xi_L(q_v)$, then
$p_v < \xi_L(p_v)$ and hence $\xi_L(p_v) \ne p_v$. -/
theorem lt_and_ne_self_of_strictAntiOn_eq {ξL : ℝ → ℝ} {pv qv : ℝ}
    (hpq : pv < qv) (hanti : StrictAntiOn ξL (Set.Icc pv qv)) (hp : pv = ξL qv) :
    pv < ξL pv ∧ ξL pv ≠ pv := by
  have hlt : pv < ξL pv := hp.trans_lt (hanti ⟨le_rfl, hpq.le⟩ ⟨hpq.le, le_rfl⟩ hpq)
  exact ⟨hlt, hlt.ne'⟩

/-- Alternating second-iterate envelope cobweb map $\xi_L \circ \xi_U$. -/
def altCobweb2nd (ξL ξU : ℝ → ℝ) : ℝ → ℝ := ξL ∘ ξU

theorem altCobweb2nd_def (ξL ξU : ℝ → ℝ) : altCobweb2nd ξL ξU = ξL ∘ ξU := rfl

@[simp] theorem altCobweb2nd_apply (ξL ξU : ℝ → ℝ) (x : ℝ) : altCobweb2nd ξL ξU x = ξL (ξU x) := rfl

section AntitoneCobweb

variable {ξL ξU : ℝ → ℝ} {I₀ : ℝ × ℝ}

/-- For continuous antitone envelopes $\xi_L \le \xi_U$ on nonempty $I_0$ satisfying one-step
inward trapping, each WCS iterate evaluates $\xi_L$ at the previous right endpoint and $\xi_U$ at
the previous left endpoint. -/
theorem wcsIter_succ_eq_of_antitoneOn (hI₀ : I₀.1 ≤ I₀.2)
    (hcontL : ContinuousOn ξL (Set.Icc I₀.1 I₀.2)) (hcontU : ContinuousOn ξU (Set.Icc I₀.1 I₀.2))
    (hLU : ∀ x ∈ Set.Icc I₀.1 I₀.2, ξL x ≤ ξU x)
    (htrap : I₀.1 ≤ (wcsStep ξL ξU I₀).1 ∧ (wcsStep ξL ξU I₀).2 ≤ I₀.2)
    (hantiL : AntitoneOn ξL (Set.Icc I₀.1 I₀.2)) (hantiU : AntitoneOn ξU (Set.Icc I₀.1 I₀.2))
    (k : ℕ) :
    (wcsIter ξL ξU I₀ (k + 1)).1 = ξL (wcsIter ξL ξU I₀ k).2 ∧
      (wcsIter ξL ξU I₀ (k + 1)).2 = ξU (wcsIter ξL ξU I₀ k).1 := by
  have hsub := Icc_wcsIter_subset_Icc hI₀ hcontL hcontU hLU htrap k
  have hwf := wcsIter_fst_le_snd hI₀ hcontL hcontU hLU htrap k
  rw [wcsIter_succ]
  exact ⟨sInf_image_Icc_eq_right_of_antitoneOn (hantiL.mono hsub) hwf,
    sSup_image_Icc_eq_left_of_antitoneOn (hantiU.mono hsub) hwf⟩

/-- For continuous antitone envelopes $\xi_L \le \xi_U$ on nonempty $I_0$ satisfying one-step
inward trapping, the two-step WCS lower-endpoint recurrence agrees with `altCobweb2nd ξL ξU`. -/
theorem wcsIter_add_two_fst_eq_altCobweb2nd (hI₀ : I₀.1 ≤ I₀.2)
    (hcontL : ContinuousOn ξL (Set.Icc I₀.1 I₀.2)) (hcontU : ContinuousOn ξU (Set.Icc I₀.1 I₀.2))
    (hLU : ∀ x ∈ Set.Icc I₀.1 I₀.2, ξL x ≤ ξU x)
    (htrap : I₀.1 ≤ (wcsStep ξL ξU I₀).1 ∧ (wcsStep ξL ξU I₀).2 ≤ I₀.2)
    (hantiL : AntitoneOn ξL (Set.Icc I₀.1 I₀.2)) (hantiU : AntitoneOn ξU (Set.Icc I₀.1 I₀.2))
    (k : ℕ) :
    (wcsIter ξL ξU I₀ (k + 2)).1 = altCobweb2nd ξL ξU (wcsIter ξL ξU I₀ k).1 := by
  rw [(wcsIter_succ_eq_of_antitoneOn hI₀ hcontL hcontU hLU htrap hantiL hantiU (k + 1)).1,
    (wcsIter_succ_eq_of_antitoneOn hI₀ hcontL hcontU hLU htrap hantiL hantiU k).2,
    altCobweb2nd_apply]

/-- Limiting alternating two-cycle under antitone envelopes: for continuous antitone $\xi_L \le
\xi_U$ on nonempty $I_0$ satisfying one-step inward trapping, $(p, q) = \mathrm{wcsLimit}(\xi_L,
\xi_U, I_0)$ satisfies $q = \xi_U(p)$, $p = \xi_L(q)$, $(\xi_L \circ \xi_U)(p) = p$, and
$(\xi_U \circ \xi_L)(q) = q$. -/
theorem wcsLimit_two_cycle_of_antitoneOn (hI₀ : I₀.1 ≤ I₀.2)
    (hcontL : ContinuousOn ξL (Set.Icc I₀.1 I₀.2)) (hcontU : ContinuousOn ξU (Set.Icc I₀.1 I₀.2))
    (hLU : ∀ x ∈ Set.Icc I₀.1 I₀.2, ξL x ≤ ξU x)
    (htrap : I₀.1 ≤ (wcsStep ξL ξU I₀).1 ∧ (wcsStep ξL ξU I₀).2 ≤ I₀.2)
    (hantiL : AntitoneOn ξL (Set.Icc I₀.1 I₀.2)) (hantiU : AntitoneOn ξU (Set.Icc I₀.1 I₀.2)) :
    let L := wcsLimit ξL ξU I₀
    L.2 = ξU L.1 ∧ L.1 = ξL L.2 ∧ altCobweb2nd ξL ξU L.1 = L.1 ∧ (ξU ∘ ξL) L.2 = L.2 := by
  intro L
  have hfix := wcsStep_wcsLimit hI₀ hcontL hcontU hLU htrap
  have hwf := wcsLimit_fst_le_snd hI₀ hcontL hcontU hLU htrap
  have hsub := Icc_wcsLimit_subset_Icc hI₀ hcontL hcontU hLU htrap
  have hq : L.2 = ξU L.1 := (congrArg Prod.snd hfix).symm.trans
    (sSup_image_Icc_eq_left_of_antitoneOn (hantiU.mono hsub) hwf)
  have hp : L.1 = ξL L.2 := (congrArg Prod.fst hfix).symm.trans
    (sInf_image_Icc_eq_right_of_antitoneOn (hantiL.mono hsub) hwf)
  exact ⟨hq, hp, by rw [altCobweb2nd_apply, ← hq, ← hp], by rw [Function.comp_apply, ← hp, ← hq]⟩

/-- Global stability of the alternating two-cycle: for continuous antitone $\xi_L \le \xi_U$ on
nonempty $I_0$ with one-step inward trapping and `LipschitzOnWith K (altCobweb2nd ξL ξU) (Set.Icc
I₀.1 I₀.2)` ($K < 1$), $p = (\mathrm{wcsLimit}(\xi_L, \xi_U, I_0))_1$ is the unique fixed point of
`altCobweb2nd ξL ξU` in $I_0$, and every $x_0 \in I_0$ satisfies
$(\xi_L \circ \xi_U)^k(x_0) \to p$ and $\xi_U((\xi_L \circ \xi_U)^k(x_0)) \to q$. -/
theorem altCobweb2nd_unique_fixed_and_tendsto {K : NNReal} (hI₀ : I₀.1 ≤ I₀.2)
    (hcontL : ContinuousOn ξL (Set.Icc I₀.1 I₀.2)) (hcontU : ContinuousOn ξU (Set.Icc I₀.1 I₀.2))
    (hLU : ∀ x ∈ Set.Icc I₀.1 I₀.2, ξL x ≤ ξU x)
    (htrap : I₀.1 ≤ (wcsStep ξL ξU I₀).1 ∧ (wcsStep ξL ξU I₀).2 ≤ I₀.2)
    (hantiL : AntitoneOn ξL (Set.Icc I₀.1 I₀.2)) (hantiU : AntitoneOn ξU (Set.Icc I₀.1 I₀.2))
    (hLip : LipschitzOnWith K (altCobweb2nd ξL ξU) (Set.Icc I₀.1 I₀.2)) (hK : (K : ℝ) < 1) :
    let L := wcsLimit ξL ξU I₀
    (∃! y, y ∈ Set.Icc I₀.1 I₀.2 ∧ altCobweb2nd ξL ξU y = y) ∧
      (∀ y ∈ Set.Icc I₀.1 I₀.2, altCobweb2nd ξL ξU y = y ↔ y = L.1) ∧
      ∀ x₀ ∈ Set.Icc I₀.1 I₀.2,
        Filter.Tendsto (fun k ↦ (altCobweb2nd ξL ξU)^[k] x₀) Filter.atTop (nhds L.1) ∧
          Filter.Tendsto (fun k ↦ ξU ((altCobweb2nd ξL ξU)^[k] x₀)) Filter.atTop (nhds L.2) := by
  intro L
  have hcyc := wcsLimit_two_cycle_of_antitoneOn hI₀ hcontL hcontU hLU htrap hantiL hantiU
  have hpf : altCobweb2nd ξL ξU L.1 = L.1 := hcyc.2.2.1
  have hp₀ : L.1 ∈ Set.Icc I₀.1 I₀.2 := Icc_wcsLimit_subset_Icc hI₀ hcontL hcontU hLU htrap
    ⟨le_rfl, wcsLimit_fst_le_snd hI₀ hcontL hcontU hLU htrap⟩
  have hmapsU : ∀ x ∈ Set.Icc I₀.1 I₀.2, ξU x ∈ Set.Icc I₀.1 I₀.2 := fun x hx ↦
    ⟨htrap.1.trans (((isLeast_sInf_image_Icc hI₀ hcontL).2 ⟨x, hx, rfl⟩).trans (hLU x hx)),
      ((isGreatest_sSup_image_Icc hI₀ hcontU).2 ⟨x, hx, rfl⟩).trans htrap.2⟩
  have hmaps2 : ∀ x ∈ Set.Icc I₀.1 I₀.2, altCobweb2nd ξL ξU x ∈ Set.Icc I₀.1 I₀.2 := fun x hx ↦
    let hux := hmapsU x hx
    ⟨htrap.1.trans ((isLeast_sInf_image_Icc hI₀ hcontL).2 ⟨ξU x, hux, rfl⟩),
      (hLU (ξU x) hux).trans
        (((isGreatest_sSup_image_Icc hI₀ hcontU).2 ⟨ξU x, hux, rfl⟩).trans htrap.2)⟩
  have hiter_mem : ∀ x₀ ∈ Set.Icc I₀.1 I₀.2, ∀ k : ℕ,
      (altCobweb2nd ξL ξU)^[k] x₀ ∈ Set.Icc I₀.1 I₀.2 := fun x₀ hx₀ k ↦ by
    induction k with
    | zero => exact hx₀
    | succ k ih => rw [Function.iterate_succ_apply']; exact hmaps2 _ ih
  have huniq : ∀ y ∈ Set.Icc I₀.1 I₀.2, altCobweb2nd ξL ξU y = y ↔ y = L.1 := fun y hy ↦
    ⟨fun hyf ↦ dist_le_zero.mp (by
      have hd : dist y L.1 ≤ (K : ℝ) * dist y L.1 := by
        calc dist y L.1 = dist (altCobweb2nd ξL ξU y) (altCobweb2nd ξL ξU L.1) := by rw [hyf, hpf]
        _ ≤ (K : ℝ) * dist y L.1 := hLip.dist_le_mul y hy L.1 hp₀
      nlinarith [dist_nonneg (x := y) (y := L.1)]),
     fun hyeq ↦ hyeq ▸ hpf⟩
  refine ⟨⟨L.1, ⟨hp₀, hpf⟩, fun y hy ↦ (huniq y hy.1).mp hy.2⟩, huniq, fun x₀ hx₀ ↦ ?_⟩
  have hdist_k : ∀ k : ℕ, dist ((altCobweb2nd ξL ξU)^[k] x₀) L.1 ≤ (K : ℝ) ^ k * dist x₀ L.1 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      calc dist (altCobweb2nd ξL ξU ((altCobweb2nd ξL ξU)^[k] x₀)) L.1
          = dist (altCobweb2nd ξL ξU ((altCobweb2nd ξL ξU)^[k] x₀))
              (altCobweb2nd ξL ξU L.1) := by rw [hpf]
        _ ≤ (K : ℝ) * dist ((altCobweb2nd ξL ξU)^[k] x₀) L.1 :=
            hLip.dist_le_mul _ (hiter_mem x₀ hx₀ k) L.1 hp₀
        _ ≤ (K : ℝ) * ((K : ℝ) ^ k * dist x₀ L.1) :=
            mul_le_mul_of_nonneg_left ih (NNReal.coe_nonneg K)
  have ht0 : Filter.Tendsto (fun k : ℕ ↦ (K : ℝ) ^ k * dist x₀ L.1) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg K) hK).mul_const
      (dist x₀ L.1)
  have htp := tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) hdist_k ht0)
  exact ⟨htp, hcyc.1 ▸ (hcontU L.1 hp₀).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htp
      (Filter.Eventually.of_forall fun k ↦ hiter_mem x₀ hx₀ k))⟩

end AntitoneCobweb

/-- Coupled planar attracting-box theorem under antitone auxiliary envelopes: for jointly
continuous $(f, g)$ on nonempty $[v_{\min}, v_{\max}] \times [\phi_{\min}, \phi_{\max}]$ satisfying
one-step WCS inward trapping and antitone auxiliary envelopes, the WCS limit box $[p_v, q_v] \times
[p_\phi, q_\phi]$ satisfies the alternating two-cycle equations $q_v = \xi_U(p_v)$,
$p_v = \xi_L(q_v)$, $q_\phi = \eta_U(p_\phi)$, and $p_\phi = \eta_L(q_\phi)$, is forward invariant
under $(f, g)$, and uniformly attracts $[v_{\min}, v_{\max}] \times [\phi_{\min}, \phi_{\max}]$. -/
theorem wcsLimit_prod_two_cycle_and_attracting_of_antitoneOn
    {f g : ℝ → ℝ → ℝ} {vMin vMax φMin φMax : ℝ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (hv : vMin ≤ vMax) (hφ : φMin ≤ φMax)
    (htrapV : vMin ≤ (wcsStep (auxLowerV f φMin φMax) (auxUpperV f φMin φMax) (vMin, vMax)).1 ∧
      (wcsStep (auxLowerV f φMin φMax) (auxUpperV f φMin φMax) (vMin, vMax)).2 ≤ vMax)
    (htrapPhi :
      φMin ≤ (wcsStep (auxLowerPhi g vMin vMax) (auxUpperPhi g vMin vMax) (φMin, φMax)).1 ∧
        (wcsStep (auxLowerPhi g vMin vMax) (auxUpperPhi g vMin vMax) (φMin, φMax)).2 ≤ φMax)
    (hantiVL : AntitoneOn (auxLowerV f φMin φMax) (Set.Icc vMin vMax))
    (hantiVU : AntitoneOn (auxUpperV f φMin φMax) (Set.Icc vMin vMax))
    (hantiPL : AntitoneOn (auxLowerPhi g vMin vMax) (Set.Icc φMin φMax))
    (hantiPU : AntitoneOn (auxUpperPhi g vMin vMax) (Set.Icc φMin φMax)) :
    let ξL := auxLowerV f φMin φMax
    let ξU := auxUpperV f φMin φMax
    let ηL := auxLowerPhi g vMin vMax
    let ηU := auxUpperPhi g vMin vMax
    let Lv := wcsLimit ξL ξU (vMin, vMax)
    let Lφ := wcsLimit ηL ηU (φMin, φMax)
    Lv.2 = ξU Lv.1 ∧ Lv.1 = ξL Lv.2 ∧ altCobweb2nd ξL ξU Lv.1 = Lv.1 ∧
      Lφ.2 = ηU Lφ.1 ∧ Lφ.1 = ηL Lφ.2 ∧ altCobweb2nd ηL ηU Lφ.1 = Lφ.1 ∧
      Set.MapsTo (fun p : ℝ × ℝ ↦ (f p.1 p.2, g p.1 p.2))
        (Set.Icc Lv.1 Lv.2 ×ˢ Set.Icc Lφ.1 Lφ.2) (Set.Icc Lv.1 Lv.2 ×ˢ Set.Icc Lφ.1 Lφ.2) ∧
      ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ p₀ ∈ Set.Icc vMin vMax ×ˢ Set.Icc φMin φMax,
        ((fun p : ℝ × ℝ ↦ (f p.1 p.2, g p.1 p.2))^[k] p₀) ∈
          Set.Ioo (Lv.1 - ε) (Lv.2 + ε) ×ˢ Set.Ioo (Lφ.1 - ε) (Lφ.2 + ε) := by
  intro ξL ξU ηL ηU Lv Lφ
  have hcycV := wcsLimit_two_cycle_of_antitoneOn (I₀ := (vMin, vMax)) hv
    (continuous_auxLowerV hf hφ).continuousOn (continuous_auxUpperV hf hφ).continuousOn
    (fun v _ ↦ auxLowerV_le_auxUpperV hf hφ v) htrapV hantiVL hantiVU
  have hcycP := wcsLimit_two_cycle_of_antitoneOn (I₀ := (φMin, φMax)) hφ
    (continuous_auxLowerPhi hg hv).continuousOn (continuous_auxUpperPhi hg hv).continuousOn
    (fun φ _ ↦ auxLowerPhi_le_auxUpperPhi hg hv φ) htrapPhi hantiPL hantiPU
  exact ⟨hcycV.1, hcycV.2.1, hcycV.2.2.1, hcycP.1, hcycP.2.1, hcycP.2.2.1,
    mapsTo_Icc_prod_wcsLimit hf hg hv hφ htrapV htrapPhi,
    fun ε hε ↦ exists_forall_mem_Ioo_prod_wcsLimit hf hg hv hφ htrapV htrapPhi hε⟩

/-- Velocity component $f(v, \phi) = \phi$ of the stationary-iterate counterexample without
one-step inward trapping. -/
def errataPart2MapF : ℝ → ℝ → ℝ := fun _ φ ↦ φ

/-- Constant phase component $g(v, \phi) = 2$ of the stationary-iterate counterexample without
one-step inward trapping. -/
def errataPart2MapG : ℝ → ℝ → ℝ := fun _ _ ↦ 2

theorem errataPart2MapF_def (v φ : ℝ) : errataPart2MapF v φ = φ := rfl

theorem errataPart2MapG_def (v φ : ℝ) : errataPart2MapG v φ = 2 := rfl

/-- Stationary WCS iterates without one-step inward trapping need not trap planar orbits: on
$[0, 1] \times [0, 1]$, `(errataPart2MapF, errataPart2MapG)` is jointly continuous and satisfies
$I_{1v} = I_{2v} = [0, 1]$ and $I_{1\phi} = I_{2\phi} = [2, 2]$, yet every planar orbit starting in
$[0, 1] \times [0, 1]$ stays outside $I_{1v} \times I_{1\phi}$ for all $m \ge 2$. -/
theorem errataPart2_stationary_not_attracting :
    let ξL := auxLowerV errataPart2MapF 0 1
    let ξU := auxUpperV errataPart2MapF 0 1
    let ηL := auxLowerPhi errataPart2MapG 0 1
    let ηU := auxUpperPhi errataPart2MapG 0 1
    Continuous (Function.uncurry errataPart2MapF) ∧
      Continuous (Function.uncurry errataPart2MapG) ∧
      wcsIter ξL ξU (0, 1) 1 = (0, 1) ∧ wcsIter ξL ξU (0, 1) 1 = wcsIter ξL ξU (0, 1) 2 ∧
      wcsIter ηL ηU (0, 1) 1 = (2, 2) ∧ wcsIter ηL ηU (0, 1) 1 = wcsIter ηL ηU (0, 1) 2 ∧
      ∀ p₀ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, ∀ m ≥ 2,
        ((fun p : ℝ × ℝ ↦ (errataPart2MapF p.1 p.2, errataPart2MapG p.1 p.2))^[m] p₀) ∉
          Set.Icc (wcsIter ξL ξU (0, 1) 1).1 (wcsIter ξL ξU (0, 1) 1).2 ×ˢ
            Set.Icc (wcsIter ηL ηU (0, 1) 1).1 (wcsIter ηL ηU (0, 1) 1).2 := by
  intro ξL ξU ηL ηU
  have hξL : ∀ v, ξL v = 0 := fun v ↦
    sInf_image_Icc_eq_left_of_monotoneOn (fun _ _ _ _ h ↦ h) zero_le_one
  have hξU : ∀ v, ξU v = 1 := fun v ↦
    sSup_image_Icc_eq_right_of_monotoneOn (fun _ _ _ _ h ↦ h) zero_le_one
  have hηL : ∀ φ, ηL φ = 2 := fun φ ↦
    sInf_image_Icc_eq_left_of_monotoneOn (fun _ _ _ _ _ ↦ le_rfl) zero_le_one
  have hηU : ∀ φ, ηU φ = 2 := fun φ ↦
    sSup_image_Icc_eq_right_of_monotoneOn (fun _ _ _ _ _ ↦ le_rfl) zero_le_one
  have hv1 : wcsStep ξL ξU (0, 1) = (0, 1) := Prod.ext
    ((sInf_image_Icc_eq_left_of_monotoneOn (fun _ _ _ _ _ ↦ by rw [hξL, hξL]) zero_le_one).trans
      (hξL 0))
    ((sSup_image_Icc_eq_right_of_monotoneOn (fun _ _ _ _ _ ↦ by rw [hξU, hξU]) zero_le_one).trans
      (hξU 1))
  have hv2 : wcsIter ξL ξU (0, 1) 2 = (0, 1) := by
    change wcsStep ξL ξU (wcsStep ξL ξU (0, 1)) = (0, 1); rw [hv1, hv1]
  have hp1 : wcsStep ηL ηU (0, 1) = (2, 2) := Prod.ext
    ((sInf_image_Icc_eq_left_of_monotoneOn (fun _ _ _ _ _ ↦ by rw [hηL, hηL]) zero_le_one).trans
      (hηL 0))
    ((sSup_image_Icc_eq_right_of_monotoneOn (fun _ _ _ _ _ ↦ by rw [hηU, hηU]) zero_le_one).trans
      (hηU 1))
  have hp2 : wcsIter ηL ηU (0, 1) 2 = (2, 2) := by
    change wcsStep ηL ηU (wcsStep ηL ηU (0, 1)) = (2, 2); rw [hp1, wcsStep_same, hηL, hηU]
  refine ⟨continuous_snd, continuous_const, hv1, hv1.trans hv2.symm, hp1, hp1.trans hp2.symm, ?_⟩
  intro p₀ _ m hm
  have horb : ∀ n : ℕ, ((fun p : ℝ × ℝ ↦
      (errataPart2MapF p.1 p.2, errataPart2MapG p.1 p.2))^[n + 2] p₀) = (2, 2) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, (Nat.sub_add_cancel hm).symm⟩
  change _ ∉ Set.Icc (wcsStep ξL ξU (0, 1)).1 (wcsStep ξL ξU (0, 1)).2 ×ˢ
    Set.Icc (wcsStep ηL ηU (0, 1)).1 (wcsStep ηL ηU (0, 1)).2
  rw [horb n, hv1, hp1]; simp only [Set.mem_prod, Set.mem_Icc]; norm_num

/-- Stationarity at step $k$ ($I_{k+1} = I_k$) freezes all subsequent WCS iterates $I_m = I_k$ for
$m \ge k$ and yields the WCS min-max fixed-interval equations on $I_k$. -/
theorem wcsIter_eq_of_succ_eq {ξL ξU : ℝ → ℝ} {I₀ : ℝ × ℝ} {k : ℕ}
    (hstat : wcsIter ξL ξU I₀ (k + 1) = wcsIter ξL ξU I₀ k) :
    (∀ m ≥ k, wcsIter ξL ξU I₀ m = wcsIter ξL ξU I₀ k) ∧
      (wcsIter ξL ξU I₀ k).1 =
        sInf (ξL '' Set.Icc (wcsIter ξL ξU I₀ k).1 (wcsIter ξL ξU I₀ k).2) ∧
      (wcsIter ξL ξU I₀ k).2 =
        sSup (ξU '' Set.Icc (wcsIter ξL ξU I₀ k).1 (wcsIter ξL ξU I₀ k).2) := by
  have hstep : wcsStep ξL ξU (wcsIter ξL ξU I₀ k) = wcsIter ξL ξU I₀ k := by
    rwa [wcsIter_succ] at hstat
  refine ⟨fun m hm ↦ ?_, (congrArg Prod.fst hstep).symm, (congrArg Prod.snd hstep).symm⟩
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m _ ih => rw [wcsIter_succ, ih, hstep]

/-- For continuous envelopes $\xi_L \le \xi_U$ on nonempty $I_0$ with one-step inward trapping,
stationarity $I_{k+1} = I_k$ implies `wcsLimit ξL ξU I₀ = wcsIter ξL ξU I₀ k`. -/
theorem wcsLimit_eq_wcsIter_of_succ_eq {ξL ξU : ℝ → ℝ} {I₀ : ℝ × ℝ} {k : ℕ}
    (hI₀ : I₀.1 ≤ I₀.2)
    (hcontL : ContinuousOn ξL (Set.Icc I₀.1 I₀.2)) (hcontU : ContinuousOn ξU (Set.Icc I₀.1 I₀.2))
    (hLU : ∀ x ∈ Set.Icc I₀.1 I₀.2, ξL x ≤ ξU x)
    (htrap : I₀.1 ≤ (wcsStep ξL ξU I₀).1 ∧ (wcsStep ξL ξU I₀).2 ≤ I₀.2)
    (hstat : wcsIter ξL ξU I₀ (k + 1) = wcsIter ξL ξU I₀ k) :
    wcsLimit ξL ξU I₀ = wcsIter ξL ξU I₀ k := by
  have hev := (wcsIter_eq_of_succ_eq hstat).1
  have ht1 : Filter.Tendsto (fun m ↦ (wcsIter ξL ξU I₀ m).1) Filter.atTop
      (nhds (wcsIter ξL ξU I₀ k).1) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr
      ⟨k, fun m hm ↦ congrArg Prod.fst (hev m hm).symm⟩)
  have ht2 : Filter.Tendsto (fun m ↦ (wcsIter ξL ξU I₀ m).2) Filter.atTop
      (nhds (wcsIter ξL ξU I₀ k).2) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr
      ⟨k, fun m hm ↦ congrArg Prod.snd (hev m hm).symm⟩)
  exact Prod.ext (tendsto_nhds_unique (tendsto_wcsIter_fst hI₀ hcontL hcontU hLU htrap) ht1)
    (tendsto_nhds_unique (tendsto_wcsIter_snd hI₀ hcontL hcontU hLU htrap) ht2)

/-- Finite-step attracting box from WCS stationarity: for jointly continuous $(f, g)$ on nonempty
$I_{0v} \times I_{0\phi}$ satisfying one-step WCS inward trapping and stationarity
$I_{(k+1)v} = I_{kv}$, $I_{(k+1)\phi} = I_{k\phi}$, all subsequent WCS intervals and `wcsLimit`
equal $(p_v, q_v) = I_{kv}$ and $(p_\phi, q_\phi) = I_{k\phi}$, satisfy the WCS min-max
fixed-interval equations, and trap every planar orbit starting in $I_{0v} \times I_{0\phi}$ inside
$[p_v, q_v] \times [p_\phi, q_\phi]$ for all $m \ge k$. -/
theorem wcsIter_prod_eq_and_mapsTo_of_succ_eq {f g : ℝ → ℝ → ℝ} {I₀v I₀φ : ℝ × ℝ} {k : ℕ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (hv : I₀v.1 ≤ I₀v.2) (hφ : I₀φ.1 ≤ I₀φ.2)
    (htrapV : I₀v.1 ≤ (wcsStep (auxLowerV f I₀φ.1 I₀φ.2) (auxUpperV f I₀φ.1 I₀φ.2) I₀v).1 ∧
      (wcsStep (auxLowerV f I₀φ.1 I₀φ.2) (auxUpperV f I₀φ.1 I₀φ.2) I₀v).2 ≤ I₀v.2)
    (htrapPhi : I₀φ.1 ≤ (wcsStep (auxLowerPhi g I₀v.1 I₀v.2) (auxUpperPhi g I₀v.1 I₀v.2) I₀φ).1 ∧
      (wcsStep (auxLowerPhi g I₀v.1 I₀v.2) (auxUpperPhi g I₀v.1 I₀v.2) I₀φ).2 ≤ I₀φ.2)
    (hstatV : wcsIter (auxLowerV f I₀φ.1 I₀φ.2) (auxUpperV f I₀φ.1 I₀φ.2) I₀v (k + 1) =
      wcsIter (auxLowerV f I₀φ.1 I₀φ.2) (auxUpperV f I₀φ.1 I₀φ.2) I₀v k)
    (hstatPhi : wcsIter (auxLowerPhi g I₀v.1 I₀v.2) (auxUpperPhi g I₀v.1 I₀v.2) I₀φ (k + 1) =
      wcsIter (auxLowerPhi g I₀v.1 I₀v.2) (auxUpperPhi g I₀v.1 I₀v.2) I₀φ k) :
    let ξL := auxLowerV f I₀φ.1 I₀φ.2
    let ξU := auxUpperV f I₀φ.1 I₀φ.2
    let ηL := auxLowerPhi g I₀v.1 I₀v.2
    let ηU := auxUpperPhi g I₀v.1 I₀v.2
    let Iv := wcsIter ξL ξU I₀v k
    let Iφ := wcsIter ηL ηU I₀φ k
    (∀ m ≥ k, wcsIter ξL ξU I₀v m = Iv ∧ wcsIter ηL ηU I₀φ m = Iφ) ∧
      wcsLimit ξL ξU I₀v = Iv ∧ wcsLimit ηL ηU I₀φ = Iφ ∧
      Iv.1 = sInf (ξL '' Set.Icc Iv.1 Iv.2) ∧ Iv.2 = sSup (ξU '' Set.Icc Iv.1 Iv.2) ∧
      Iφ.1 = sInf (ηL '' Set.Icc Iφ.1 Iφ.2) ∧ Iφ.2 = sSup (ηU '' Set.Icc Iφ.1 Iφ.2) ∧
      ∀ p₀ ∈ Set.Icc I₀v.1 I₀v.2 ×ˢ Set.Icc I₀φ.1 I₀φ.2, ∀ m ≥ k,
        ((fun p : ℝ × ℝ ↦ (f p.1 p.2, g p.1 p.2))^[m] p₀) ∈
          Set.Icc Iv.1 Iv.2 ×ˢ Set.Icc Iφ.1 Iφ.2 := by
  intro ξL ξU ηL ηU Iv Iφ
  have hsV := wcsIter_eq_of_succ_eq hstatV
  have hsP := wcsIter_eq_of_succ_eq hstatPhi
  have hlV := wcsLimit_eq_wcsIter_of_succ_eq hv (continuous_auxLowerV hf hφ).continuousOn
    (continuous_auxUpperV hf hφ).continuousOn (fun v _ ↦ auxLowerV_le_auxUpperV hf hφ v)
    htrapV hstatV
  have hlP := wcsLimit_eq_wcsIter_of_succ_eq hφ (continuous_auxLowerPhi hg hv).continuousOn
    (continuous_auxUpperPhi hg hv).continuousOn (fun φ _ ↦ auxLowerPhi_le_auxUpperPhi hg hv φ)
    htrapPhi hstatPhi
  refine ⟨fun m hm ↦ ⟨hsV.1 m hm, hsP.1 m hm⟩, hlV, hlP, hsV.2.1, hsV.2.2, hsP.2.1, hsP.2.2, ?_⟩
  rintro ⟨v₀, φ₀⟩ hp₀ m hm
  have hmem := mem_Icc_prod_wcsIter_of_mem_Icc_prod hf hg hv hφ
    (by simpa only [Prod.mk.eta] using htrapV) (by simpa only [Prod.mk.eta] using htrapPhi) hp₀ m
  simpa only [Prod.mk.eta, hsV.1 m hm, hsP.1 m hm] using hmem

end Papers.arxiv_2404_06291
