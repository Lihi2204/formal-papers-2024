module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vadim K. Weinstein and Steven M. LaValle, "Equivalent Environments and Covering Spaces for Robots",
arXiv:2402.18323 (v1), https://arxiv.org/abs/2402.18323. Original paper copyright (c) 2024 Vadim K.
Weinstein and Steven M. LaValle, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2402.18323/README.md. -/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Covering.Basic
public import Papers.arxiv_2402_18323.MeasurableSignalSpace

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Covering.Quotient
import TauCeti.Topology.Covering.Homeomorph
import TauCeti.Topology.Covering.Prod

/-!
# Gap-Navigation Tree Environments and Star-Annular Covering Spaces (`ex:GapNavTrees`)
Formalizes `starVisible`, disproves openness in closed `X ⊆ ℝ²` (`lShape_starVisible_not_isOpen`),
constructs `gapA, gapB, gapC` ≃ₜ `Circle × I` (`γOutBC_def`, `γOutA_def`, `γInAB_def`, `γInC_def`)
with covers `gapCoverBA`, `gapCoverCA`, proves `starGapCount` (`4` at `xTopC`, `2` at `xTopB`,
`xLeftA`), non-commutativity of `gapCoverCA`, agreement at `xTopB`, and `cor_lift_gapC_to_gapA`
(`main.tex` L1923–1961, `csr14.png`). See `GapNavigationObstructions.lean` for the planar
Euclidean geometric obstructions (`xDiagB`, `xAlcoveA`, `xAlcoveB`) and concrete gap-navigation
environments.
## Formalization notes
- `ex:GapNavTrees` (`main.tex` L1929–1930) claims `{x' ∈ X | [x, x'] ⊆ X}` is open in closed
  `X ⊆ ℝ²`; it is closed (`starVisible_isClosed_of_isClosed`), fails openness
  (`lShape_starVisible_not_isOpen`), and is open if `X` is open (`starVisible_isOpen_of_isOpen`).
- See `GapNavigationObstructions.lean` and `README.md` (`## Formalization Notes`) for planar
  Euclidean obstructions on `gapCoverBA` and 4-gap alcoves (`main.tex` L1950–1958).
-/
public section
open Filter Set Topology
open scoped ENNReal NNReal Topology unitInterval
namespace Papers.arxiv_2402_18323

/-! ### 1. Star-visible sets and openness counterexample (`lShape_starVisible_not_isOpen`) -/
section StarVisible
/-- Star-visible subset of `X ⊆ ℝ × ℝ` from `x ∈ X`: points `y ∈ X` with `[x, y] ⊆ X`. -/
def starVisible (X : Set (ℝ × ℝ)) (x : ↥X) : Set ↥X :=
  {y | ∀ t : I, (1 - (t : ℝ)) • x.1 + (t : ℝ) • y.1 ∈ X}
theorem starVisible_def (X : Set (ℝ × ℝ)) (x : ↥X) :
    starVisible X x = {y | ∀ t : I, (1 - (t : ℝ)) • x.1 + (t : ℝ) • y.1 ∈ X} := by rfl
@[simp] theorem mem_starVisible_iff {X : Set (ℝ × ℝ)} {x y : ↥X} :
    y ∈ starVisible X x ↔ ∀ t : I, (1 - (t : ℝ)) • x.1 + (t : ℝ) • y.1 ∈ X := Iff.rfl
/-- Every point is star-visible from itself. -/
theorem self_mem_starVisible (X : Set (ℝ × ℝ)) (x : ↥X) : x ∈ starVisible X x := fun _ ↦ by
  convert x.2 using 1; ext <;> simp [smul_eq_mul] <;> ring
/-- When `X ⊆ ℝ × ℝ` is closed, `starVisible X x` is closed in `↥X`. -/
theorem starVisible_isClosed_of_isClosed {X : Set (ℝ × ℝ)} (hX : IsClosed X) (x : ↥X) :
    IsClosed (starVisible X x) :=
  (show starVisible X x = ⋂ t : I, (fun y : ↥X ↦ (1 - (t : ℝ)) • x.1 + (t : ℝ) • y.1) ⁻¹' X
    by ext y; simp) ▸ isClosed_iInter fun t ↦ hX.preimage (by fun_prop)
/-- When `X ⊆ ℝ × ℝ` is open, `starVisible X x` is open in `↥X`. -/
theorem starVisible_isOpen_of_isOpen {X : Set (ℝ × ℝ)} (hX : IsOpen X) (x : ↥X) :
    IsOpen (starVisible X x) := isOpen_iff_mem_nhds.2 fun y hy ↦ by
  have hcont : Continuous fun p : ↥X × ↥I ↦ (1 - (p.2 : ℝ)) • x.1 + (p.2 : ℝ) • p.1.1 := by
    fun_prop
  obtain ⟨u, v, huo, _, hyu, hv, hu⟩ := generalized_tube_lemma (s := ({y} : Set ↥X))
    (t := (Set.univ : Set ↥I)) isCompact_singleton isCompact_univ (hX.preimage hcont)
    fun ⟨z, t⟩ ⟨hz, _⟩ ↦ (show z = y from Set.mem_singleton_iff.1 hz).symm ▸ hy t
  exact mem_nhds_iff.2
    ⟨u, fun z hz t ↦ hu (Set.mk_mem_prod hz (hv (Set.mem_univ t))), huo, hyu rfl⟩
/-- Closed L-shaped planar domain `{p | p.1 ≤ 0 ∨ p.2 ≤ 0}`. -/
def lShapeSet : Set (ℝ × ℝ) := {p | p.1 ≤ 0 ∨ p.2 ≤ 0}
theorem lShapeSet_def : lShapeSet = {p : ℝ × ℝ | p.1 ≤ 0 ∨ p.2 ≤ 0} := by rfl
@[simp] theorem mem_lShapeSet_iff {p : ℝ × ℝ} : p ∈ lShapeSet ↔ p.1 ≤ 0 ∨ p.2 ≤ 0 := Iff.rfl
/-- `lShapeSet` is closed in `ℝ × ℝ`. -/
theorem isClosed_lShapeSet : IsClosed lShapeSet :=
  (isClosed_le continuous_fst continuous_const).union (isClosed_le continuous_snd continuous_const)
/-- Origin viewpoint `(-1, 1)` on the vertical arm of `lShapeSet`. -/
def lShapeOrigin : ↥lShapeSet := ⟨(-1, 1), mem_lShapeSet_iff.2 (Or.inl (by norm_num))⟩
@[simp] theorem lShapeOrigin_val : lShapeOrigin.1 = (-1, 1) := by rfl
/-- The corner-grazing point `(1, -1)` lies in `starVisible lShapeSet lShapeOrigin`. -/
theorem lShape_corner_mem_starVisible : (⟨(1, -1), mem_lShapeSet_iff.2 (Or.inr (by norm_num))⟩ :
    ↥lShapeSet) ∈ starVisible lShapeSet lShapeOrigin := fun t ↦ by
  rcases le_total (t : ℝ) (1 / 2) with _ | _ <;> [left; right] <;> dsimp [lShapeOrigin] <;> linarith
/-- Perturbations `(1 + ε, -1)` (`ε > 0`) leave `starVisible` at `t = (4 + ε) / (4 * (2 + ε))`. -/
theorem lShape_perturbed_not_mem_starVisible {ε : ℝ} (hε : 0 < ε) :
    (⟨(1 + ε, -1), mem_lShapeSet_iff.2 (Or.inr (by norm_num))⟩ : ↥lShapeSet) ∉
      starVisible lShapeSet lShapeOrigin := fun hmem ↦ by
  let t := (4 + ε) / (4 * (2 + ε)); have hd : 0 < 4 * (2 + ε) := by linarith
  rcases mem_lShapeSet_iff.1 (hmem ⟨t, by positivity, (div_le_one hd).2 (by linarith)⟩) with
    h | h
  · have : (1 - t) * -1 + t * (1 + ε) = ε / 4 := by dsimp [t]; field_simp; ring
    dsimp [lShapeOrigin] at h; linarith
  · have : (1 - t) * 1 + t * -1 = ε / (2 * (2 + ε)) := by dsimp [t]; field_simp; ring
    dsimp [lShapeOrigin] at h; linarith [div_pos hε (by linarith : 0 < 2 * (2 + ε))]
/-- Erratum disproof (`main.tex` L1929–1930): `starVisible` need not be open in a closed `X`. -/
theorem lShape_starVisible_not_isOpen :
    ¬ IsOpen (starVisible lShapeSet lShapeOrigin) := fun ho ↦ by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ho
    ⟨(1, -1), mem_lShapeSet_iff.2 (Or.inr (by norm_num))⟩ lShape_corner_mem_starVisible
  refine lShape_perturbed_not_mem_starVisible (half_pos hr) (hball ?_)
  rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨by simp [abs_of_pos (half_pos hr), half_lt_self hr], by simp [hr]⟩
end StarVisible

/-! ### 2. Star-annular planar domains and homeomorphism to `Circle × I` -/
section StarAnnulus
/-- Star-annular planar domain `{p | p ≠ 0 ∧ 1 ≤ γIn p ∧ γOut p ≤ 1}`. -/
def StarAnnulus (γOut γIn : ℝ × ℝ → ℝ) : Set (ℝ × ℝ) := {p | p ≠ (0, 0) ∧ 1 ≤ γIn p ∧ γOut p ≤ 1}
theorem starAnnulus_def (γOut γIn : ℝ × ℝ → ℝ) :
    StarAnnulus γOut γIn = {p : ℝ × ℝ | p ≠ (0, 0) ∧ 1 ≤ γIn p ∧ γOut p ≤ 1} := by rfl
@[simp] theorem mem_starAnnulus_iff {γOut γIn : ℝ × ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ StarAnnulus γOut γIn ↔ p ≠ (0, 0) ∧ 1 ≤ γIn p ∧ γOut p ≤ 1 := Iff.rfl
private def toℂ (p : ℝ × ℝ) : ℂ := ⟨p.1, p.2⟩
private def circleToPair (c : Circle) : ℝ × ℝ := ((c : ℂ).re, (c : ℂ).im)
private lemma toℂ_ne_zero {p : ℝ × ℝ} (hp : p ≠ (0, 0)) : toℂ p ≠ 0 :=
  fun h ↦ hp (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))
private lemma circleToPair_ne_zero (c : Circle) : circleToPair c ≠ (0, 0) :=
  fun h ↦ c.coe_ne_zero (Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
private lemma toℂ_smul_circle (r : ℝ) (c : Circle) : toℂ (r • circleToPair c) = r • (c : ℂ) :=
  Complex.ext (by simp [toℂ, circleToPair]) (by simp [toℂ, circleToPair])
private lemma norm_toℂ_smul {r : ℝ} (hr : 0 < r) (c : Circle) :
    ‖toℂ (r • circleToPair c)‖ = r := by
  rw [toℂ_smul_circle, norm_smul, Real.norm_of_nonneg hr.le, c.norm_coe, mul_one]
private noncomputable def pairToCircle (p : ℝ × ℝ) (hp : p ≠ (0, 0)) : Circle :=
  ⟨‖toℂ p‖⁻¹ • toℂ p, by simpa [Submonoid.unitSphere, norm_smul, norm_inv, norm_norm]
    using inv_mul_cancel₀ (norm_ne_zero_iff.2 (toℂ_ne_zero hp))⟩
private lemma circleToPair_pairToCircle {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    ‖toℂ p‖ • circleToPair (pairToCircle p hp) = p := by
  have h := congrArg Complex.equivRealProdCLM
    (smul_inv_smul₀ (norm_ne_zero_iff.2 (toℂ_ne_zero hp)) (toℂ p)); rwa [map_smul] at h
private lemma pairToCircle_smul {r : ℝ} (hr : 0 < r) (c : Circle)
    (h0 : r • circleToPair c ≠ (0, 0)) : pairToCircle (r • circleToPair c) h0 = c :=
  Subtype.ext <| by
    change ‖toℂ (r • circleToPair c)‖⁻¹ • toℂ (r • circleToPair c) = (c : ℂ)
    rw [norm_toℂ_smul hr c, toℂ_smul_circle, inv_smul_smul₀ hr.ne']
/-- Any `StarAnnulus` from continuous positively 1-homogeneous gauges is closed in `ℝ × ℝ`. -/
theorem isClosed_starAnnulus {γOut γIn : ℝ × ℝ → ℝ} (hOutC : Continuous γOut)
    (hInC : Continuous γIn) (hInH : ∀ r : ℝ, 0 < r → ∀ p, γIn (r • p) = r * γIn p) :
    IsClosed (StarAnnulus γOut γIn) := by
  have h0 : γIn (0, 0) = 0 := by have h := hInH 2 (by norm_num) (0, 0); simp at h; linarith
  exact (Set.ext fun _ ↦ ⟨fun h ↦ h.2, fun ⟨hi, ho⟩ ↦ ⟨fun hp ↦ by subst hp; linarith, hi, ho⟩⟩ :
    StarAnnulus γOut γIn = {p : ℝ × ℝ | 1 ≤ γIn p ∧ γOut p ≤ 1}) ▸
    (isClosed_le continuous_const hInC).inter (isClosed_le hOutC continuous_const)
/-- Radial-angular homeomorphism `↥(StarAnnulus γOut γIn) ≃ₜ Circle × I`. -/
noncomputable def starAnnulusHomeomorph {γOut γIn : ℝ × ℝ → ℝ} (hOutC : Continuous γOut)
    (hInC : Continuous γIn) (hOutH : ∀ r : ℝ, 0 < r → ∀ p, γOut (r • p) = r * γOut p)
    (hInH : ∀ r : ℝ, 0 < r → ∀ p, γIn (r • p) = r * γIn p)
    (hOutPos : ∀ p, p ≠ (0, 0) → 0 < γOut p) (hLt : ∀ p, p ≠ (0, 0) → γOut p < γIn p) :
    ↥(StarAnnulus γOut γIn) ≃ₜ Circle × I :=
  let rIn : Circle → ℝ := fun c ↦ 1 / γIn (circleToPair c)
  let rOut : Circle → ℝ := fun c ↦ 1 / γOut (circleToPair c)
  have hcOut : ∀ c, 0 < γOut (circleToPair c) := fun c ↦ hOutPos _ (circleToPair_ne_zero c)
  have hcIn : ∀ c, 0 < γIn (circleToPair c) :=
    fun c ↦ (hcOut c).trans (hLt _ (circleToPair_ne_zero c))
  have hr_lt : ∀ c, rIn c < rOut c :=
    fun c ↦ one_div_lt_one_div_of_lt (hcOut c) (hLt _ (circleToPair_ne_zero c))
  have hcP : Continuous circleToPair :=
    Complex.equivRealProdCLM.continuous.comp continuous_subtype_val
  have hrInC : Continuous rIn := continuous_one.div (hInC.comp hcP) fun c ↦ (hcIn c).ne'
  have hrOutC : Continuous rOut := continuous_one.div (hOutC.comp hcP) fun c ↦ (hcOut c).ne'
  { toFun := fun p ↦
      let c := pairToCircle p.1 p.2.1; let ρ := ‖toℂ p.1‖
      have hp := circleToPair_pairToCircle p.2.1; have hρ := norm_pos_iff.2 (toℂ_ne_zero p.2.1)
      have hlo : rIn c ≤ ρ :=
        (div_le_iff₀ (hcIn c)).2 ((congrArg γIn hp).symm.trans (hInH ρ hρ _) ▸ p.2.2.1)
      have hhi : ρ ≤ rOut c :=
        (le_div_iff₀ (hcOut c)).2 ((congrArg γOut hp).symm.trans (hOutH ρ hρ _) ▸ p.2.2.2)
      (c, ⟨(ρ - rIn c) / (rOut c - rIn c), div_nonneg (sub_nonneg.2 hlo) (sub_pos.2 (hr_lt c)).le,
        (div_le_one (sub_pos.2 (hr_lt c))).2 (by linarith)⟩)
    invFun := fun q ↦
      let c := q.1; let r := (1 - (q.2 : ℝ)) * rIn c + (q.2 : ℝ) * rOut c
      have hlo : rIn c ≤ r := by nlinarith only [q.2.2.1, q.2.2.2, hr_lt c]
      have hr : 0 < r := (div_pos one_pos (hcIn c)).trans_le hlo
      ⟨r • circleToPair c, fun h ↦ circleToPair_ne_zero c ((smul_eq_zero.1 h).resolve_left hr.ne'),
        by rw [hInH r hr]; exact (div_le_iff₀ (hcIn c)).1 hlo,
        by rw [hOutH r hr, ← le_div_iff₀ (hcOut c)]; nlinarith only [q.2.2.1, q.2.2.2, hr_lt c]⟩
    left_inv := fun p ↦ Subtype.ext <| by
      dsimp; let c := pairToCircle p.1 p.2.1
      rw [show (1 - (‖toℂ p.1‖ - rIn c) / (rOut c - rIn c)) * rIn c + (‖toℂ p.1‖ - rIn c) /
        (rOut c - rIn c) * rOut c = ‖toℂ p.1‖ by field_simp [(sub_pos.2 (hr_lt c)).ne']; ring]
      exact circleToPair_pairToCircle p.2.1
    right_inv := fun ⟨c, s⟩ ↦ by
      have hr : 0 < (1 - (s : ℝ)) * rIn c + (s : ℝ) * rOut c := by
        nlinarith only [s.2.1, s.2.2, div_pos one_pos (hcIn c), hr_lt c]
      have hc := pairToCircle_smul hr c
        (fun h ↦ circleToPair_ne_zero c ((smul_eq_zero.1 h).resolve_left hr.ne'))
      refine Prod.ext hc (Subtype.ext ?_); dsimp only; rw [hc, norm_toℂ_smul hr c]
      field_simp [(sub_pos.2 (hr_lt c)).ne']; ring
    continuous_toFun := by
      have hcC : Continuous (fun p : ↥(StarAnnulus γOut γIn) ↦ toℂ p.1) :=
        Complex.equivRealProdCLM.symm.continuous.comp continuous_subtype_val
      have hnorm := continuous_norm.comp hcC
      have htoC : Continuous (fun p : ↥(StarAnnulus γOut γIn) ↦ pairToCircle p.1 p.2.1) :=
        Continuous.subtype_mk
          ((hnorm.inv₀ fun p ↦ norm_ne_zero_iff.2 (toℂ_ne_zero p.2.1)).smul hcC) _
      exact htoC.prodMk (((hnorm.sub (hrInC.comp htoC)).div ((hrOutC.comp htoC).sub
        (hrInC.comp htoC)) fun p ↦ (sub_pos.2 (hr_lt _)).ne').subtype_mk _)
    continuous_invFun := by
      have hs : Continuous (fun q : Circle × I ↦ (q.2 : ℝ)) := by fun_prop
      exact Continuous.subtype_mk ((((continuous_const.sub hs).mul
        (hrInC.comp continuous_fst)).add (hs.mul (hrOutC.comp continuous_fst))).smul
          (hcP.comp continuous_fst)) _ }
private lemma starAnnulusHomeomorph_symm_val_aux {γOut γIn : ℝ × ℝ → ℝ}
    {hOutC : Continuous γOut} {hInC : Continuous γIn}
    {hOutH : ∀ r : ℝ, 0 < r → ∀ p, γOut (r • p) = r * γOut p}
    {hInH : ∀ r : ℝ, 0 < r → ∀ p, γIn (r • p) = r * γIn p}
    {hOutPos : ∀ p, p ≠ (0, 0) → 0 < γOut p} {hLt : ∀ p, p ≠ (0, 0) → γOut p < γIn p}
    (c : Circle) (s : I) :
    ((starAnnulusHomeomorph hOutC hInC hOutH hInH hOutPos hLt).symm (c, s)).1 =
      ((1 - (s : ℝ)) * (1 / γIn ((c : ℂ).re, (c : ℂ).im)) +
        (s : ℝ) * (1 / γOut ((c : ℂ).re, (c : ℂ).im))) • ((c : ℂ).re, (c : ℂ).im) :=
  rfl
/-- Explicit radial formula for the inverse of `starAnnulusHomeomorph`. -/
theorem starAnnulusHomeomorph_symm_val {γOut γIn : ℝ × ℝ → ℝ}
    {hOutC : Continuous γOut} {hInC : Continuous γIn}
    {hOutH : ∀ r : ℝ, 0 < r → ∀ p, γOut (r • p) = r * γOut p}
    {hInH : ∀ r : ℝ, 0 < r → ∀ p, γIn (r • p) = r * γIn p}
    {hOutPos : ∀ p, p ≠ (0, 0) → 0 < γOut p} {hLt : ∀ p, p ≠ (0, 0) → γOut p < γIn p}
    (c : Circle) (s : I) :
    ((starAnnulusHomeomorph hOutC hInC hOutH hInH hOutPos hLt).symm (c, s)).1 =
      ((1 - (s : ℝ)) * (1 / γIn ((c : ℂ).re, (c : ℂ).im)) +
        (s : ℝ) * (1 / γOut ((c : ℂ).re, (c : ℂ).im))) • ((c : ℂ).re, (c : ℂ).im) :=
  starAnnulusHomeomorph_symm_val_aux c s
end StarAnnulus

/-! ### 3. Concrete planar domains `gapA, gapB, gapC` and 2-sheeted covering maps -/
section ConcreteGapDomains
/-- Outer gauge for `gapB` and `gapC` (hexagon with symmetric left/right alcoves). -/
noncomputable def γOutBC (p : ℝ × ℝ) : ℝ :=
  max ((2 * |p.1| + 3 * |p.2|) / 15) (max (|p.1| / 4) (min (|p.1| / 3) |p.2|))
theorem γOutBC_def (p : ℝ × ℝ) : γOutBC p =
    max ((2 * |p.1| + 3 * |p.2|) / 15) (max (|p.1| / 4) (min (|p.1| / 3) |p.2|)) := by rfl
/-- Outer gauge for `gapA` (right alcove only; left wall at `x = -3`). -/
noncomputable def γOutA (p : ℝ × ℝ) : ℝ :=
  if 0 ≤ p.1 then γOutBC p else max ((2 * (-p.1) + 3 * |p.2|) / 15) ((-p.1) / 3)
theorem γOutA_def (p : ℝ × ℝ) : γOutA p =
    if 0 ≤ p.1 then γOutBC p else max ((2 * (-p.1) + 3 * |p.2|) / 15) ((-p.1) / 3) := by rfl
/-- Inner gauge for `gapA` and `gapB` (tall inner roof blocking alcoves from `(0, 5)`). -/
noncomputable def γInAB (p : ℝ × ℝ) : ℝ := max (|p.1| / 2) ((|p.1| + |p.2|) / (9 / 2))
theorem γInAB_def (p : ℝ × ℝ) : γInAB p = max (|p.1| / 2) ((|p.1| + |p.2|) / (9 / 2)) := by rfl
/-- Inner gauge for `gapC` (wide lower inner roof exposing both alcoves from `(0, 5)`). -/
noncomputable def γInC (p : ℝ × ℝ) : ℝ := max (|p.1| / 2) ((|p.1| + 2 * |p.2|) / 6)
theorem γInC_def (p : ℝ × ℝ) : γInC p = max (|p.1| / 2) ((|p.1| + 2 * |p.2|) / 6) := by rfl
private noncomputable def γInBC (k c : ℝ) (p : ℝ × ℝ) : ℝ :=
  max (|p.1| / 2) ((|p.1| + k * |p.2|) / c)
private lemma γInAB_eq : γInAB = γInBC 1 (9 / 2) := funext fun _ ↦ by simp [γInAB_def, γInBC]
private lemma γInC_eq : γInC = γInBC 2 6 := rfl
private lemma cont_γOutBC : Continuous γOutBC := by rw [funext γOutBC_def]; fun_prop
private lemma cont_γInAB : Continuous γInAB := by rw [funext γInAB_def]; fun_prop
private lemma cont_γInC : Continuous γInC := by rw [funext γInC_def]; fun_prop
private lemma cont_γOutA : Continuous γOutA :=
  (funext fun p ↦ by dsimp [γOutA]; split_ifs with h1 h2 <;>
    first | rfl | simp [γOutBC, le_antisymm h2 h1] | linarith :
      γOutA = fun p ↦ if p.1 ≤ 0 then max ((2 * (-p.1) + 3 * |p.2|) / 15) ((-p.1) / 3)
        else γOutBC p) ▸ Continuous.if_le (by fun_prop) cont_γOutBC continuous_fst
    continuous_const fun p hp ↦ by simp [γOutBC, hp]
/-- Positive 1-homogeneity of `γOutBC`. -/
theorem hom_γOutBC : ∀ r : ℝ, 0 < r → ∀ p, γOutBC (r • p) = r * γOutBC p := fun r hr p ↦ by
  simp only [γOutBC_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos hr,
    mul_max_of_nonneg _ _ hr.le, mul_min_of_nonneg _ _ hr.le]; ring_nf
/-- Positive 1-homogeneity of `γOutA`. -/
theorem hom_γOutA : ∀ r : ℝ, 0 < r → ∀ p, γOutA (r • p) = r * γOutA p := fun r hr p ↦ by
  simp only [γOutA_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_nonneg_iff_of_pos_left hr]
  split_ifs; · exact hom_γOutBC r hr p
  · simp only [abs_mul, abs_of_pos hr, mul_max_of_nonneg _ _ hr.le]; ring_nf
private lemma hom_γInBC (k c r : ℝ) (hr : 0 < r) (p : ℝ × ℝ) :
    γInBC k c (r • p) = r * γInBC k c p := by
  simp only [γInBC, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos hr,
    mul_max_of_nonneg _ _ hr.le]; ring_nf
/-- Positive 1-homogeneity of `γInAB`. -/
theorem hom_γInAB : ∀ r : ℝ, 0 < r → ∀ p, γInAB (r • p) = r * γInAB p :=
  γInAB_eq ▸ hom_γInBC 1 (9 / 2)
private lemma hom_γInC : ∀ r : ℝ, 0 < r → ∀ p, γInC (r • p) = r * γInC p := hom_γInBC 2 6
private lemma abs_pos_or {p : ℝ × ℝ} (hp : p ≠ (0, 0)) : 0 < |p.1| ∨ 0 < |p.2| := by
  by_contra h; push Not at h
  exact hp (Prod.ext (abs_eq_zero.1 (h.1.antisymm (abs_nonneg _)))
    (abs_eq_zero.1 (h.2.antisymm (abs_nonneg _))))
private lemma pos_γOutBC (p : ℝ × ℝ) (hp : p ≠ (0, 0)) : 0 < γOutBC p := lt_max_of_lt_left <| by
  rcases abs_pos_or hp with _ | _ <;> linarith [abs_nonneg p.1, abs_nonneg p.2]
private lemma pos_γOutA (p : ℝ × ℝ) (hp : p ≠ (0, 0)) : 0 < γOutA p := by
  dsimp [γOutA]; split_ifs
  exacts [pos_γOutBC p hp, lt_max_of_lt_left (by linarith [abs_nonneg p.2])]
private lemma lt_γOutBC_γInBC {k c : ℝ} (hk : 3 * c < 15 * k) (hc : 2 < c) (h1 : 2 * c < 15)
    (p : ℝ × ℝ) (hp : p ≠ (0, 0)) : γOutBC p < γInBC k c p := by
  dsimp [γOutBC, γInBC]; have ha := abs_nonneg p.1; have hb := abs_nonneg p.2
  have hc0 : 0 < c := by linarith
  have h15 : (2 * |p.1| + 3 * |p.2|) / 15 < (|p.1| + k * |p.2|) / c := by
    rw [div_lt_div_iff₀ (by norm_num) hc0]; rcases abs_pos_or hp with _ | _ <;> nlinarith
  have ha3 : |p.1| / 3 < max (|p.1| / 2) ((|p.1| + k * |p.2|) / c) := by
    by_cases h : 0 < |p.1|; · exact lt_max_of_lt_left (by linarith)
    · have h0 : |p.1| = 0 := (not_lt.1 h).antisymm ha
      rw [h0, zero_div, zero_add]; exact lt_max_of_lt_right
        (div_pos (mul_pos (by linarith) ((abs_pos_or hp).resolve_left h)) hc0)
  exact max_lt (lt_max_of_lt_right h15)
    (max_lt (lt_of_le_of_lt (by linarith) ha3) (lt_of_le_of_lt (min_le_left _ _) ha3))
private lemma lt_γOutBC_γInAB (p : ℝ × ℝ) (hp : p ≠ (0, 0)) : γOutBC p < γInAB p :=
  γInAB_eq ▸ lt_γOutBC_γInBC (by norm_num) (by norm_num) (by norm_num) p hp
private lemma lt_γOutBC_γInC (p : ℝ × ℝ) (hp : p ≠ (0, 0)) : γOutBC p < γInC p :=
  γInC_eq ▸ lt_γOutBC_γInBC (by norm_num) (by norm_num) (by norm_num) p hp
private lemma lt_γOutA_γInAB (p : ℝ × ℝ) (hp : p ≠ (0, 0)) : γOutA p < γInAB p := by
  dsimp [γOutA]; split_ifs with h; · exact lt_γOutBC_γInAB p hp
  · dsimp [γInAB]; rw [abs_of_neg (not_le.1 h)]
    exact max_lt (lt_max_of_lt_right (by linarith [abs_nonneg p.2]))
      (lt_max_of_lt_left (by linarith))

/-- Environment domain `A` (`csr14.png(a)`): single-alcove star-annular region. -/
noncomputable def gapA : Set (ℝ × ℝ) := StarAnnulus γOutA γInAB
theorem gapA_def : gapA = StarAnnulus γOutA γInAB := by rfl
/-- Environment domain `B` (`csr14.png(b)`): double-alcove region with narrow roof. -/
noncomputable def gapB : Set (ℝ × ℝ) := StarAnnulus γOutBC γInAB
theorem gapB_def : gapB = StarAnnulus γOutBC γInAB := by rfl
/-- Environment domain `C` (`csr14.png(c)/(d)`): double-alcove region with wide roof. -/
noncomputable def gapC : Set (ℝ × ℝ) := StarAnnulus γOutBC γInC
theorem gapC_def : gapC = StarAnnulus γOutBC γInC := by rfl
theorem isClosed_gapA : IsClosed gapA := isClosed_starAnnulus cont_γOutA cont_γInAB hom_γInAB
theorem isClosed_gapB : IsClosed gapB := isClosed_starAnnulus cont_γOutBC cont_γInAB hom_γInAB
theorem isClosed_gapC : IsClosed gapC := isClosed_starAnnulus cont_γOutBC cont_γInC hom_γInC
instance instPolishSpaceGapA : PolishSpace ↥gapA := isClosed_gapA.polishSpace
instance instPolishSpaceGapB : PolishSpace ↥gapB := isClosed_gapB.polishSpace
instance instPolishSpaceGapC : PolishSpace ↥gapC := isClosed_gapC.polishSpace
/-- Homeomorphism `↥gapA ≃ₜ Circle × I`. -/
noncomputable def gapAHomeomorph : ↥gapA ≃ₜ Circle × I :=
  starAnnulusHomeomorph cont_γOutA cont_γInAB hom_γOutA hom_γInAB pos_γOutA lt_γOutA_γInAB
/-- Homeomorphism `↥gapB ≃ₜ Circle × I`. -/
noncomputable def gapBHomeomorph : ↥gapB ≃ₜ Circle × I :=
  starAnnulusHomeomorph cont_γOutBC cont_γInAB hom_γOutBC hom_γInAB pos_γOutBC lt_γOutBC_γInAB
/-- Homeomorphism `↥gapC ≃ₜ Circle × I`. -/
noncomputable def gapCHomeomorph : ↥gapC ≃ₜ Circle × I :=
  starAnnulusHomeomorph cont_γOutBC cont_γInC hom_γOutBC hom_γInC pos_γOutBC lt_γOutBC_γInC
/-- Explicit radial inverse formula for `gapAHomeomorph`. -/
theorem gapAHomeomorph_symm_val (c : Circle) (s : I) :
    (gapAHomeomorph.symm (c, s)).1 =
      ((1 - (s : ℝ)) * (1 / γInAB ((c : ℂ).re, (c : ℂ).im)) +
        (s : ℝ) * (1 / γOutA ((c : ℂ).re, (c : ℂ).im))) • ((c : ℂ).re, (c : ℂ).im) :=
  starAnnulusHomeomorph_symm_val c s
/-- Explicit radial inverse formula for `gapBHomeomorph`. -/
theorem gapBHomeomorph_symm_val (c : Circle) (s : I) :
    (gapBHomeomorph.symm (c, s)).1 =
      ((1 - (s : ℝ)) * (1 / γInAB ((c : ℂ).re, (c : ℂ).im)) +
        (s : ℝ) * (1 / γOutBC ((c : ℂ).re, (c : ℂ).im))) • ((c : ℂ).re, (c : ℂ).im) :=
  starAnnulusHomeomorph_symm_val c s
private lemma pc_of_homeo {X : Type*} [TopologicalSpace X] (e : X ≃ₜ Circle × I) :
    PathConnectedSpace X :=
  let _ : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  let _ : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected (Set.nonempty_Icc.2 zero_le_one))
  e.symm.pathConnectedSpace
instance instPathConnectedSpaceGapA : PathConnectedSpace ↥gapA := pc_of_homeo gapAHomeomorph
instance instPathConnectedSpaceGapB : PathConnectedSpace ↥gapB := pc_of_homeo gapBHomeomorph
instance instPathConnectedSpaceGapC : PathConnectedSpace ↥gapC := pc_of_homeo gapCHomeomorph
/-- Basepoint `(-3, 0)` on the outer left boundary of `gapA`. -/
noncomputable def xLeftA : ↥gapA := ⟨(-3, 0), by simp [gapA, γInAB, γOutA]; norm_num⟩
@[simp] theorem xLeftA_val : xLeftA.1 = (-3, 0) := by rfl
/-- Top corner `(0, 5)` of `gapB` (`csr14.png(b)`). -/
noncomputable def xTopB : ↥gapB := ⟨(0, 5), by simp [gapB, γInAB, γOutBC]; norm_num⟩
@[simp] theorem xTopB_val : xTopB.1 = (0, 5) := by rfl
/-- Top corner `(0, 5)` of `gapC` (`csr14.png(d)`). -/
noncomputable def xTopC : ↥gapC := ⟨(0, 5), by simp [gapC, γInC, γOutBC]; norm_num⟩
@[simp] theorem xTopC_val : xTopC.1 = (0, 5) := by rfl
/-- 2-sheeted covering map `gapB → gapA` via `(c, s) ↦ (c ^ 2, s)`. -/
noncomputable def gapCoverBA : ↥gapB → ↥gapA :=
  gapAHomeomorph.symm ∘ Prod.map (fun c : Circle ↦ c ^ 2) id ∘ gapBHomeomorph
theorem gapCoverBA_def : gapCoverBA =
    gapAHomeomorph.symm ∘ Prod.map (fun c : Circle ↦ c ^ 2) id ∘ gapBHomeomorph := by rfl
/-- 2-sheeted covering map `gapC → gapA` via `(c, s) ↦ (c ^ 2, s)`. -/
noncomputable def gapCoverCA : ↥gapC → ↥gapA :=
  gapAHomeomorph.symm ∘ Prod.map (fun c : Circle ↦ c ^ 2) id ∘ gapCHomeomorph
theorem gapCoverCA_def : gapCoverCA =
    gapAHomeomorph.symm ∘ Prod.map (fun c : Circle ↦ c ^ 2) id ∘ gapCHomeomorph := by rfl
private lemma isCoveringMap_sq_prod_id :
    IsCoveringMap (Prod.map (fun c : Circle ↦ c ^ 2) (id : I → I)) :=
  (Circle.isQuotientCoveringMap_npow 2).isCoveringMap.prodMap (Homeomorph.refl I).isCoveringMap
/-- `gapCoverBA` is a covering map. -/
theorem isCoveringMap_gapCoverBA : IsCoveringMap gapCoverBA :=
  (isCoveringMap_sq_prod_id.comp_homeomorph gapBHomeomorph).homeomorph_comp gapAHomeomorph.symm
/-- `gapCoverCA` is a covering map. -/
theorem isCoveringMap_gapCoverCA : IsCoveringMap gapCoverCA :=
  (isCoveringMap_sq_prod_id.comp_homeomorph gapCHomeomorph).homeomorph_comp gapAHomeomorph.symm
private lemma starAnnulusHomeomorph_outer {γOut γIn : ℝ × ℝ → ℝ}
    {hOutC hInC hOutH hInH hOutPos hLt} {p : ℝ × ℝ} (hmem : p ∈ StarAnnulus γOut γIn)
    (c : Circle) (r : ℝ) (hr : 0 < r) (hp : p = r • circleToPair c)
    (hOut : γOut (circleToPair c) = 1 / r) :
    starAnnulusHomeomorph hOutC hInC hOutH hInH hOutPos hLt ⟨p, hmem⟩ = (c, 1) := by
  subst hp; have hc := pairToCircle_smul hr c hmem.1
  refine Prod.ext hc (Subtype.ext ?_); dsimp [starAnnulusHomeomorph]; rw [hc, norm_toℂ_smul hr c]
  have hlt : 1 / γIn (circleToPair c) < r := by
    simpa [hOut] using one_div_lt_one_div_of_lt (hOutPos _ (circleToPair_ne_zero c))
      (hLt _ (circleToPair_ne_zero c))
  change (r - 1 / γIn (circleToPair c)) / (1 / γOut (circleToPair c) - _) = 1
  rw [hOut, one_div_one_div, div_self (sub_pos.2 hlt).ne']
/-- `gapAHomeomorph` sends `xLeftA = (-3, 0)` to `(-1, 1)`. -/
theorem gapAHomeomorph_xLeftA : gapAHomeomorph xLeftA = (-1, 1) :=
  starAnnulusHomeomorph_outer xLeftA.2 (-1) 3 (by norm_num) (by ext <;> simp [circleToPair])
    (by simp [circleToPair, γOutA]; norm_num)
private lemma gapBC_top_cover {γIn : ℝ × ℝ → ℝ} (hInC : Continuous γIn)
    (hInH : ∀ r : ℝ, 0 < r → ∀ p, γIn (r • p) = r * γIn p)
    (hLt : ∀ p, p ≠ (0, 0) → γOutBC p < γIn p) (hmem : (0, 5) ∈ StarAnnulus γOutBC γIn) :
    let q := starAnnulusHomeomorph cont_γOutBC hInC hom_γOutBC hInH pos_γOutBC hLt
      ⟨(0, 5), hmem⟩
    gapAHomeomorph.symm (q.1 ^ 2, q.2) = xLeftA := by
  let cI : Circle := ⟨Complex.I, by simp [Submonoid.unitSphere]⟩
  have hB : starAnnulusHomeomorph cont_γOutBC hInC hom_γOutBC hInH pos_γOutBC hLt ⟨(0, 5), hmem⟩ =
      (cI, 1) := starAnnulusHomeomorph_outer hmem cI 5 (by norm_num)
    (by ext <;> simp [circleToPair, cI]) (by simp [circleToPair, cI, γOutBC]; norm_num)
  dsimp; rw [hB, gapAHomeomorph.symm_apply_eq, gapAHomeomorph_xLeftA]
  exact Prod.ext (Subtype.ext (Complex.I_sq : (cI : ℂ) ^ 2 = -1)) rfl
theorem gapCoverBA_xTopB : gapCoverBA xTopB = xLeftA :=
  gapBC_top_cover cont_γInAB hom_γInAB lt_γOutBC_γInAB xTopB.2
theorem gapCoverCA_xTopC : gapCoverCA xTopC = xLeftA :=
  gapBC_top_cover cont_γInC hom_γInC lt_γOutBC_γInC xTopC.2
theorem isPointedCoveringMap_gapCoverBA : IsPointedCoveringMap gapCoverBA xTopB xLeftA :=
  IsPointedCoveringMap.mk isCoveringMap_gapCoverBA gapCoverBA_xTopB
theorem isPointedCoveringMap_gapCoverCA : IsPointedCoveringMap gapCoverCA xTopC xLeftA :=
  IsPointedCoveringMap.mk isCoveringMap_gapCoverCA gapCoverCA_xTopC
end ConcreteGapDomains

/-! ### 4. Topological gap count `starGapCount` on `gapC`, `gapB`, and `gapA` -/
section GapCounts
/-- Frontier of `starVisible X x` inside `↥X`, capturing visibility-shadow discontinuities. -/
def starFrontier (X : Set (ℝ × ℝ)) (x : ↥X) : Set ↥X := frontier (starVisible X x)
theorem starFrontier_def (X : Set (ℝ × ℝ)) (x : ↥X) :
    starFrontier X x = frontier (starVisible X x) := by rfl
@[simp] theorem mem_starFrontier_iff {X : Set (ℝ × ℝ)} {x y : ↥X} :
    y ∈ starFrontier X x ↔ y ∈ frontier (starVisible X x) := Iff.rfl
/-- Number of connected components of `starFrontier X x`. -/
noncomputable def starGapCount (X : Set (ℝ × ℝ)) (x : ↥X) : ℕ :=
  Nat.card (ConnectedComponents ↥(starFrontier X x))
theorem starGapCount_def (X : Set (ℝ × ℝ)) (x : ↥X) :
    starGapCount X x = Nat.card (ConnectedComponents ↥(starFrontier X x)) := by rfl
/-- `starGapCount` is invariant under ambient homeomorphisms preserving `starVisible`. -/
theorem starGapCount_eq_of_homeomorph {X Y : Set (ℝ × ℝ)} {x : ↥X} {y : ↥Y}
    (e : ↥X ≃ₜ ↥Y) (he : e '' starVisible X x = starVisible Y y) :
    starGapCount X x = starGapCount Y y := by
  let eF : ↥(starFrontier X x) ≃ₜ ↥(starFrontier Y y) := (e.image (starFrontier X x)).trans
    (Homeomorph.setCongr (by rw [starFrontier_def, starFrontier_def, e.image_frontier, he]))
  refine Nat.card_congr ⟨eF.continuous.connectedComponentsMap,
    eF.symm.continuous.connectedComponentsMap, ?_, ?_⟩ <;>
    refine ConnectedComponents.surjective_coe.forall.2 fun _ ↦ ?_ <;>
    simp [Continuous.connectedComponentsMap_mk]
/-- Closed linear graph segment `{(t, α * t + β) | t ∈ [a, b]}` in `ℝ × ℝ`. -/
def shadowSeg (a b α β : ℝ) : Set (ℝ × ℝ) := (fun t : ℝ ↦ (t, α * t + β)) '' Set.Icc a b
theorem shadowSeg_def (a b α β : ℝ) :
    shadowSeg a b α β = (fun t : ℝ ↦ (t, α * t + β)) '' Set.Icc a b := by rfl
@[simp] theorem mem_shadowSeg_iff {a b α β : ℝ} {p : ℝ × ℝ} :
    p ∈ shadowSeg a b α β ↔ p.1 ∈ Set.Icc a b ∧ p.2 = α * p.1 + β :=
  ⟨fun ⟨_, ht, htp⟩ ↦ htp ▸ ⟨ht, rfl⟩, fun ⟨h1, h2⟩ ↦ ⟨p.1, h1, Prod.ext rfl h2.symm⟩⟩
private lemma isClosed_shadowSeg (a b α β : ℝ) : IsClosed (shadowSeg a b α β) :=
  (isCompact_Icc.image (by fun_prop)).isClosed
private lemma isConnected_shadowSeg {a b : ℝ} (hab : a ≤ b) (α β : ℝ) :
    IsConnected (shadowSeg a b α β) :=
  ((convex_Icc a b).isConnected (Set.nonempty_Icc.2 hab)).image _ (by fun_prop)

/-- Exact `starGapCount` when `starFrontier X x` partitions into `n` disjoint closed segments. -/
theorem starGapCount_shadowSegs {n : ℕ} {X : Set (ℝ × ℝ)} {x : ↥X} (a b α β : Fin n → ℝ)
    (hab : ∀ i, a i ≤ b i)
    (hDisj : Pairwise (Function.onFun Disjoint fun i ↦ shadowSeg (a i) (b i) (α i) (β i)))
    (hEq : ∀ p : ↥X, p ∈ starFrontier X x ↔ ∃ i, p.1 ∈ shadowSeg (a i) (b i) (α i) (β i))
    (hSub : ∀ i, shadowSeg (a i) (b i) (α i) (β i) ⊆ X) : starGapCount X x = n := by
  let B : Fin n → Set ↥(starFrontier X x) :=
    fun i ↦ {p | p.1.1 ∈ shadowSeg (a i) (b i) (α i) (β i)}
  have hBc : ∀ i, IsClosed (B i) := fun i ↦
    (isClosed_shadowSeg _ _ _ _).preimage (continuous_subtype_val.comp continuous_subtype_val)
  have hBd : Pairwise (Function.onFun Disjoint B) :=
    fun i j hij ↦ Set.disjoint_left.2 fun _ hi hj ↦ (hDisj hij).le_bot ⟨hi, hj⟩
  have hBcl : ∀ i, IsClopen (B i) := fun i ↦ ⟨hBc i, isClosed_compl_iff.1 <| by
    rw [show (B i)ᶜ = ⋃ j : {j : Fin n // j ≠ i}, B j.1 by
      ext p; simp only [Set.mem_compl_iff, Set.mem_iUnion, Subtype.exists]
      exact ⟨fun hni ↦ let ⟨j, hj⟩ := (hEq p.1).1 p.2; ⟨j, fun h ↦ hni (h ▸ hj), hj⟩,
        fun ⟨_, hji, hj⟩ hi ↦ (hBd hji).le_bot ⟨hj, hi⟩⟩]
    exact isClosed_iUnion_of_finite fun j ↦ hBc j.1⟩
  have hBco : ∀ i, IsConnected (B i) := fun i ↦ by
    have hφ := Topology.IsEmbedding.subtypeVal.comp
      (Topology.IsEmbedding.subtypeVal (p := fun y : ↥X ↦ y ∈ starFrontier X x))
    have him :
        (fun p : ↥(starFrontier X x) ↦ p.1.1) '' B i = shadowSeg (a i) (b i) (α i) (β i) :=
      Set.ext fun y ↦ ⟨fun ⟨_, hp, h⟩ ↦ h ▸ hp,
        fun hy ↦ ⟨⟨⟨y, hSub i hy⟩, (hEq _).2 ⟨i, hy⟩⟩, hy, rfl⟩⟩
    obtain ⟨y, hy⟩ := (isConnected_shadowSeg (hab i) (α i) (β i)).nonempty
    exact ⟨⟨⟨⟨y, hSub i hy⟩, (hEq _).2 ⟨i, hy⟩⟩, hy⟩, hφ.isPreconnected_image.1
      (him ▸ (isConnected_shadowSeg (hab i) (α i) (β i)).isPreconnected)⟩
  exact (Nat.card_congr (ConnectedComponents.equivOfIsClopenOfIsConnected hBcl hBd
    (Set.eq_univ_iff_forall.2 fun p ↦ Set.mem_iUnion.2 ((hEq p.1).1 p.2)) hBco)).trans
    (Nat.card_fin n)
/-- Specialization of `starGapCount_shadowSegs` to two disjoint frontier segments. -/
theorem starGapCount_shadowSeg2 {X : Set (ℝ × ℝ)} {x : ↥X} {a₁ b₁ a₂ b₂ : ℝ}
    (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (α₁ β₁ α₂ β₂ : ℝ)
    (hdisj : Disjoint (shadowSeg a₁ b₁ α₁ β₁) (shadowSeg a₂ b₂ α₂ β₂))
    (hSub₁ : shadowSeg a₁ b₁ α₁ β₁ ⊆ X) (hSub₂ : shadowSeg a₂ b₂ α₂ β₂ ⊆ X)
    (hF : starFrontier X x = {p | p.1 ∈ shadowSeg a₁ b₁ α₁ β₁ ∪ shadowSeg a₂ b₂ α₂ β₂}) :
    starGapCount X x = 2 := starGapCount_shadowSegs ![a₁, a₂] ![b₁, b₂] ![α₁, α₂] ![β₁, β₂]
  (fun i ↦ by fin_cases i; exacts [h1, h2]) (fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact hdisj | exact hdisj.symm)
  (fun p ↦ by rw [hF]; exact ⟨fun h ↦ h.elim (⟨0, ·⟩) (⟨1, ·⟩),
    fun ⟨i, hi⟩ ↦ by fin_cases i; exacts [Or.inl hi, Or.inr hi]⟩)
  (fun i ↦ by fin_cases i; exacts [hSub₁, hSub₂])

/-- When `X` is closed, `starFrontier X x` is contained in `starVisible X x`. -/
theorem mem_starVisible_of_frontier {X : Set (ℝ × ℝ)} (hX : IsClosed X) {x p : ↥X}
    (hF : p ∈ starFrontier X x) : p ∈ starVisible X x :=
  ((starVisible_isClosed_of_isClosed hX x).frontier_eq ▸ mem_starFrontier_iff.1 hF).1
private lemma not_frontier_of_pos {X : Set (ℝ × ℝ)} {x p : ↥X} (hF : p ∈ starFrontier X x)
    (g : ℝ × ℝ → ℝ) (hp : 0 < g p.1) (hsub : ∀ q : ↥X, 0 < g q.1 → q ∈ starVisible X x)
    (hg : Continuous g := by fun_prop) : False :=
  (mem_starFrontier_iff.1 hF).2 (interior_mono (show {q : ↥X | 0 < g q.1} ⊆ _ from hsub)
    (((isOpen_lt continuous_const hg).preimage continuous_subtype_val).interior_eq.symm ▸ hp))
/-- Open-neighborhood exclusion helper for points in `starFrontier X x`. -/
theorem not_frontier_open₂ {X : Set (ℝ × ℝ)} {x p : ↥X} (hF : p ∈ starFrontier X x)
    (f₁ g₁ f₂ g₂ : ℝ × ℝ → ℝ) (hp : f₁ p.1 < g₁ p.1 ∧ f₂ p.1 < g₂ p.1)
    (hsub : ∀ q : ↥X, f₁ q.1 < g₁ q.1 ∧ f₂ q.1 < g₂ q.1 → q ∈ starVisible X x)
    (hf₁ : Continuous f₁ := by fun_prop) (hg₁ : Continuous g₁ := by fun_prop)
    (hf₂ : Continuous f₂ := by fun_prop) (hg₂ : Continuous g₂ := by fun_prop) : False :=
  not_frontier_of_pos hF (fun q ↦ min (g₁ q - f₁ q) (g₂ q - f₂ q))
    (lt_min (sub_pos.2 hp.1) (sub_pos.2 hp.2))
    (fun q hq ↦ hsub q ⟨sub_pos.1 (lt_min_iff.1 hq).1, sub_pos.1 (lt_min_iff.1 hq).2⟩)
    ((hg₁.sub hf₁).min (hg₂.sub hf₂))
/-- Segment-inclusion criterion showing `shadowSeg a b α β ⊆ frontier (starVisible X x)`. -/
theorem shadowSeg_frontier_along {X : Set (ℝ × ℝ)} (hX : IsClosed X) {x : ↥X}
    {a b : ℝ} (hab : a < b) (α β sx sy : ℝ) (hSub : shadowSeg a b α β ⊆ X)
    (hVis : ∀ t ∈ Set.Ioo a b, ∀ hm, (⟨(t, α * t + β), hm⟩ : ↥X) ∈ starVisible X x)
    (hOut : ∀ t ∈ Set.Ioo a b, ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
      ∃ hm : (t + sx * δ, α * t + β + sy * δ) ∈ X,
        (⟨(t + sx * δ, α * t + β + sy * δ), hm⟩ : ↥X) ∉ starVisible X x)
    (p : ↥X) (hp : p.1 ∈ shadowSeg a b α β) : p ∈ starFrontier X x := by
  have hIoo : ∀ t ∈ Set.Ioo a b, ∀ hm, (⟨(t, α * t + β), hm⟩ : ↥X) ∈ starFrontier X x := by
    intro t ht hm; rw [mem_starFrontier_iff, (starVisible_isClosed_of_isClosed hX x).frontier_eq]
    refine ⟨hVis t ht hm, fun hi ↦ ?_⟩
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hi)
    obtain ⟨ε, hε, hεb⟩ := Metric.continuousAt_iff.1
      (by fun_prop : ContinuousAt (fun δ : ℝ ↦ (t + sx * δ, α * t + β + sy * δ)) 0) r hr
    obtain ⟨δ₀, hδ₀, hO⟩ := hOut t ht; have hδ := lt_min hδ₀ (half_pos hε)
    exact (hO _ hδ (min_le_left _ _)).2 (hb (by simpa [Subtype.dist_eq] using hεb (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
      exact (min_le_right _ _).trans_lt (half_lt_self hε))))
  have hcl := hX.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.1
    (isClosed_frontier (s := starVisible X x))
  have hsub : Set.Icc a b ⊆ (fun t : ℝ ↦ (t, α * t + β)) ⁻¹' (Subtype.val '' starFrontier X x) :=
    closure_Ioo hab.ne ▸ (hcl.preimage (by fun_prop)).closure_subset_iff.2 fun t ht ↦
      ⟨⟨(t, α * t + β), hSub ⟨t, Set.Ioo_subset_Icc_self ht, rfl⟩⟩, hIoo t ht _, rfl⟩
  rcases hp with ⟨t, ht, htp⟩; obtain ⟨q, hqF, hqp⟩ := hsub ht
  exact Subtype.ext (hqp.trans htp) ▸ hqF
/-- Small-step perturbation witness `0 < ε ≤ m` with `ε * d ≤ gap / 2`. -/
theorem exists_eps_half (m gap d : ℝ) (hm : 0 < m) (hg : 0 < gap) (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ m ∧ ε * d ≤ gap / 2 :=
  ⟨min m (gap / (2 * d)), lt_min hm (div_pos hg (by linarith)), min_le_left _ _,
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hd.le).trans_eq (by field_simp)⟩
private lemma invol_starFrontier_iff (f : ℝ × ℝ → ℝ × ℝ) {X : Set (ℝ × ℝ)} (hfC : Continuous f)
    (hfInv : ∀ p, f (f p) = p) (hfX : ∀ p, f p ∈ X ↔ p ∈ X)
    (hfAff : ∀ (t : ℝ) (a b : ℝ × ℝ), f ((1 - t) • a + t • b) = (1 - t) • f a + t • f b)
    {x y : ↥X} (hx : f x.1 = x.1) :
    ((⟨f y.1, (hfX _).2 y.2⟩ : ↥X) ∈ starVisible X x ↔ y ∈ starVisible X x) ∧
    ((⟨f y.1, (hfX _).2 y.2⟩ : ↥X) ∈ starFrontier X x ↔ y ∈ starFrontier X x) := by
  have hvis : ∀ z : ↥X, (⟨f z.1, (hfX _).2 z.2⟩ : ↥X) ∈ starVisible X x ↔ z ∈ starVisible X x :=
    fun z ↦ ⟨fun h t ↦ by have ht := h t; rwa [← hfX, hfAff, hx, hfInv] at ht,
      fun h t ↦ by have ht := h t; rwa [← hfX, hfAff, hx, hfInv]⟩
  let e : ↥X ≃ₜ ↥X := ⟨⟨fun p ↦ ⟨f p.1, (hfX _).2 p.2⟩, fun p ↦ ⟨f p.1, (hfX _).2 p.2⟩,
    fun p ↦ Subtype.ext (hfInv p.1), fun p ↦ Subtype.ext (hfInv p.1)⟩,
    (hfC.comp continuous_subtype_val).subtype_mk _,
    (hfC.comp continuous_subtype_val).subtype_mk _⟩
  have hf := e.preimage_frontier (starVisible X x)
  rw [show e ⁻¹' starVisible X x = starVisible X x from Set.ext hvis] at hf
  exact ⟨hvis y, by simpa [e] using Set.ext_iff.1 hf y⟩
private def reflX (p : ℝ × ℝ) : ℝ × ℝ := (-p.1, p.2)
/-- Reflection across the horizontal axis `(x, y) ↦ (x, -y)`. -/
def reflY (p : ℝ × ℝ) : ℝ × ℝ := (p.1, -p.2)
/-- Coordinate definition of `reflY`. -/
theorem reflY_def (p : ℝ × ℝ) : reflY p = (p.1, -p.2) := by rfl
private lemma reflX_star {X : Set (ℝ × ℝ)} (hX : ∀ p, reflX p ∈ X ↔ p ∈ X) {x : ↥X}
    (hx : x.1.1 = 0) (y : ↥X) :
    ((⟨reflX y.1, (hX _).2 y.2⟩ : ↥X) ∈ starVisible X x ↔ y ∈ starVisible X x) ∧
    ((⟨reflX y.1, (hX _).2 y.2⟩ : ↥X) ∈ starFrontier X x ↔ y ∈ starFrontier X x) :=
  invol_starFrontier_iff reflX (continuous_fst.neg.prodMk continuous_snd)
    (fun _ ↦ Prod.ext (neg_neg _) rfl) hX (fun _ _ _ ↦ Prod.ext (by dsimp [reflX]; ring) rfl)
    (Prod.ext (by simp [reflX, hx]) rfl)
/-- Reflection symmetry `reflY` on `starVisible` and `starFrontier` when `x.1.2 = 0`. -/
theorem reflY_star {X : Set (ℝ × ℝ)} (hX : ∀ p, reflY p ∈ X ↔ p ∈ X) {x : ↥X}
    (hx : x.1.2 = 0) (y : ↥X) :
    ((⟨reflY y.1, (hX _).2 y.2⟩ : ↥X) ∈ starVisible X x ↔ y ∈ starVisible X x) ∧
    ((⟨reflY y.1, (hX _).2 y.2⟩ : ↥X) ∈ starFrontier X x ↔ y ∈ starFrontier X x) :=
  invol_starFrontier_iff reflY (continuous_fst.prodMk continuous_snd.neg)
    (fun _ ↦ Prod.ext rfl (neg_neg _)) hX (fun _ _ _ ↦ Prod.ext rfl (by dsimp [reflY]; ring))
    (Prod.ext rfl (by simp [reflY, hx]))
private lemma reflX_shadowSeg_iff {a b α β : ℝ} {q : ℝ × ℝ} :
    reflX q ∈ shadowSeg a b α β ↔ q ∈ shadowSeg (-b) (-a) (-α) β := by
  simp only [mem_shadowSeg_iff, reflX, Set.mem_Icc]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨⟨by linarith, by linarith⟩, by linarith⟩,
    fun ⟨_, _⟩ ↦ ⟨⟨by linarith, by linarith⟩, by linarith⟩⟩
/-- Image of `shadowSeg` under `reflY`. -/
theorem reflY_shadowSeg_iff {a b α β : ℝ} {q : ℝ × ℝ} :
    reflY q ∈ shadowSeg a b α β ↔ q ∈ shadowSeg a b (-α) (-β) := by
  simp only [mem_shadowSeg_iff, reflY, Set.mem_Icc]
  exact and_congr_right fun _ ↦ ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
private lemma vis_top_pt {X : Set (ℝ × ℝ)} {x y : ℝ} (u : ℝ)
    (hvis : ∀ t : I, (1 - (t : ℝ)) • ((0 : ℝ), (5 : ℝ)) + (t : ℝ) • (x, y) ∈ X)
    (hu0 : 0 ≤ u) (hux : u ≤ x) (hx0 : 0 < x) : (u, (5 * (x - u) + u * y) / x) ∈ X := by
  have h := hvis ⟨u / x, div_nonneg hu0 hx0.le, (div_le_one hx0).2 hux⟩
  rwa [show (1 - u / x) • ((0 : ℝ), (5 : ℝ)) + (u / x) • (x, y) =
    (u, (5 * (x - u) + u * y) / x) by ext <;> simp [smul_eq_mul] <;> field_simp] at h
private lemma hit_y_zero_not_mem {γOut : ℝ × ℝ → ℝ} {k c x y : ℝ} (hc2 : 2 < c)
    (hx0 : 0 ≤ x) (hy : y < 0) (hxy : 5 * x + 2 * y < 10) :
    ∃ t : I, (1 - (t : ℝ)) • ((0 : ℝ), (5 : ℝ)) + (t : ℝ) • (x, y) ∉
      StarAnnulus γOut (γInBC k c) := by
  have hden : 0 < 5 - y := by linarith
  refine ⟨⟨5 / (5 - y), by positivity, (div_le_one hden).2 (by linarith)⟩, fun h ↦ ?_⟩
  have hpt : (1 - 5 / (5 - y)) • ((0 : ℝ), (5 : ℝ)) + (5 / (5 - y)) • (x, y) =
      (5 * x / (5 - y), 0) :=
    Prod.ext (by change (1 - 5 / (5 - y)) * 0 + (5 / (5 - y)) * x = _; ring)
      (by change (1 - 5 / (5 - y)) * 5 + (5 / (5 - y)) * y = 0; field_simp; ring)
  have hIn := h.2.1; rw [hpt, γInBC, abs_zero, mul_zero, add_zero,
    abs_of_nonneg (by positivity)] at hIn
  have hlt2 : 5 * x / (5 - y) < 2 := (div_lt_iff₀ hden).2 (by linarith)
  rcases le_max_iff.1 hIn with _ | h1 <;> [linarith; linarith [(le_div_iff₀ (by linarith)).1 h1]]

private lemma mem_starVisible_gapBC_nonneg {k c : ℝ} (hk : 0 < k) (hc2 : 2 < c)
    (hc5k : c ≤ 5 * k) {X : Set (ℝ × ℝ)} (hX : X = StarAnnulus γOutBC (γInBC k c))
    {x₀ : ↥X} (hx₀ : x₀.1 = (0, 5)) {p : ↥X} (hp : 0 ≤ p.1.1) :
    p ∈ starVisible X x₀ ↔ (p.1.1 ≤ 2 → 0 ≤ p.1.2) ∧
      (2 ≤ p.1.1 → 10 * k ≤ (2 + 5 * k - c) * p.1.1 + 2 * k * p.1.2) ∧
      (3 < p.1.1 → 4 * p.1.1 + 3 * p.1.2 ≤ 15) := by
  subst hX; rcases p with ⟨⟨x, y⟩, hmem⟩; dsimp at hp ⊢
  have hOut := hmem.2.2; have hIn := hmem.2.1; dsimp [γOutBC] at hOut; dsimp [γInBC] at hIn
  rw [max_le_iff, max_le_iff, min_le_iff, abs_of_nonneg hp] at hOut
  rw [le_max_iff, abs_of_nonneg hp] at hIn
  have ⟨h23, hx4⟩ : 2 * x + 3 * |y| ≤ 15 ∧ x ≤ 4 := ⟨by linarith [hOut.1], by linarith [hOut.2.1]⟩
  refine ⟨fun hvis ↦ ?_, fun ⟨h1, h2, h3⟩ t ↦ ?_⟩
  · have hvis' : ∀ t : I, (1 - (t : ℝ)) • (0, 5) + (t : ℝ) • (x, y) ∈
        StarAnnulus γOutBC (γInBC k c) := fun t ↦ hx₀ ▸ hvis t
    refine ⟨fun hx2 ↦ by_contra fun hy ↦ (hit_y_zero_not_mem hc2 hp (not_le.1 hy)
        (by nlinarith only [hp, not_le.1 hy, hx2])).elim fun t ht ↦ ht (hvis' t),
      fun hx2 ↦ by_contra fun hlt ↦ ?_, fun hx3 ↦ by_contra fun hgt ↦ ?_⟩
    · by_cases hneg : 5 * x + 2 * y < 10
      · exact (hit_y_zero_not_mem hc2 hp (by linarith) hneg).elim fun t ht ↦ ht (hvis' t)
      · obtain ⟨ε, hε, _, hε2⟩ := exists_eps_half 1
          (10 * k - ((2 + 5 * k - c) * x + 2 * k * y)) (k * (5 - y)) one_pos (by linarith)
          (mul_pos hk (by linarith [le_abs_self y]))
        have hq := (vis_top_pt (2 - ε) hvis' (by linarith) (by linarith) (by linarith)).2.1
        dsimp [γInBC] at hq; rw [abs_of_nonneg (by linarith), abs_of_nonneg (div_nonneg
          (by nlinarith [le_abs_self y]) (by linarith)), le_max_iff] at hq
        rcases hq with _ | h1; · linarith
        · have hm := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by linarith)).1 h1) hp
          rw [mul_add, mul_left_comm x k, mul_div_cancel₀ _ (by linarith)] at hm
          nlinarith only [hm, hε, hε2, hx2, hlt,
            show x * c - (x * (2 - ε) + k * (5 * (x - (2 - ε)) + (2 - ε) * y)) =
              10 * k - ((2 + 5 * k - c) * x + 2 * k * y) + ε * x - ε * (k * (5 - y)) by ring]
    · have hy1 : |y| ≤ 1 := hOut.2.2.elim (fun _ ↦ by linarith) id
      obtain ⟨ε, hε, _, hε2⟩ := exists_eps_half ((x - 3) / 2) (4 * x + 3 * y - 15) (5 - y)
        (by linarith) (by linarith) (by linarith [le_abs_self y])
      have hq := (vis_top_pt (3 + ε) hvis' (by linarith) (by linarith) (by linarith)).2.2
      have hq2 : 1 < (5 * (x - (3 + ε)) + (3 + ε) * y) / x :=
        (lt_div_iff₀ (by linarith)).2 (by linarith)
      dsimp [γOutBC] at hq; rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at hq
      rcases min_le_iff.1 ((le_max_right _ _).trans ((le_max_right _ _).trans hq)) with
        _ | _ <;> linarith
  · rw [hx₀]; set τ : ℝ := (t : ℝ); set qx := τ * x; set qy := (1 - τ) * 5 + τ * y
    have ht0 : 0 ≤ τ := t.2.1; have ht1 : τ ≤ 1 := t.2.2
    rw [show (1 - τ) • ((0 : ℝ), (5 : ℝ)) + τ • (x, y) = (qx, qy) by ext <;> simp [qx, qy]]
    have hInq : 1 ≤ γInBC k c (qx, qy) := by
      rw [γInBC, abs_of_nonneg (mul_nonneg ht0 hp)]
      by_cases h2q : 2 ≤ qx; · exact le_max_of_le_left (by linarith)
      · refine le_max_of_le_right ((le_div_iff₀ (by linarith : 0 < c)).2 ?_)
        suffices hlin : c ≤ qx + k * qy from
          (by linarith : 1 * c ≤ c).trans
            (hlin.trans (by dsimp only; nlinarith only [le_abs_self qy, hk]))
        by_cases hx2 : x ≤ 2
        · have hxyc : c ≤ x + k * y := (eq_or_lt_of_le hx2).elim
            (fun h ↦ by subst h; linarith [h2 le_rfl])
            fun _ ↦ hIn.elim (fun _ ↦ by linarith) fun h' ↦ by
              rw [abs_of_nonneg (h1 hx2), le_div_iff₀ (by linarith)] at h'; linarith
          nlinarith only [ht0, ht1, hxyc, hc5k,
            show qx + k * qy = (1 - τ) * (5 * k) + τ * (x + k * y) by dsimp [qx, qy]; ring]
        · nlinarith only [ht0, not_le.1 h2q, hc5k, h2 (le_of_not_ge hx2),
            show 2 * (qx + k * qy - c) = (2 - qx) * (5 * k - c) +
              τ * ((2 + 5 * k - c) * x + 2 * k * y - 10 * k) by dsimp [qx, qy]; ring]
    have hOutq : γOutBC (qx, qy) ≤ 1 := by
      rw [γOutBC, abs_of_nonneg (mul_nonneg ht0 hp)]
      have habs : |qy| ≤ (1 - τ) * 5 + τ * |y| := (abs_add_le _ _).trans
        (add_le_add (by rw [abs_of_nonneg (by positivity)]) (by rw [abs_mul, abs_of_nonneg ht0]))
      refine max_le (by dsimp [qx]; nlinarith only [ht0, ht1, h23, habs])
        (max_le (by nlinarith only [ht0, ht1, hx4]) ?_)
      by_cases hq3 : qx ≤ 3; · exact min_le_of_left_le (by linarith)
      · have hx3 : 3 < x := by dsimp [qx] at hq3; nlinarith only [ht0, ht1, not_le.1 hq3]
        have hy1 : |y| ≤ 1 := hOut.2.2.elim (fun _ ↦ by linarith) id
        have hty : 4 ≤ τ * (5 - y) := by
          nlinarith only [show x * (τ * (5 - y) - 4) = (qx - 3) * (5 - y) + (15 - 4 * x - 3 * y)
            from by dsimp [qx]; ring, not_le.1 hq3, hy1, le_abs_self y, h3 hx3, hx3]
        exact min_le_of_right_le (abs_le.2
          ⟨by dsimp [qy]; nlinarith only [ht0, ht1, neg_abs_le y, hy1], by dsimp [qy]; linarith⟩)
    exact mem_starAnnulus_iff.2
      ⟨fun h0 ↦ by rw [h0] at hInq; simp [γInBC] at hInq; linarith, hInq, hOutq⟩

private lemma reflX_mem_gapC (p : ℝ × ℝ) : reflX p ∈ gapC ↔ p ∈ gapC := by
  simp only [gapC_def, mem_starAnnulus_iff, ne_eq, reflX, Prod.ext_iff, neg_eq_zero,
    γOutBC, γInC, abs_neg]
private lemma reflX_mem_gapB (p : ℝ × ℝ) : reflX p ∈ gapB ↔ p ∈ gapB := by
  simp only [gapB_def, mem_starAnnulus_iff, ne_eq, reflX, Prod.ext_iff, neg_eq_zero,
    γOutBC, γInAB, abs_neg]
private lemma mem_starVisible_gapC_nonneg {p : ↥gapC} (hp : 0 ≤ p.1.1) :
    p ∈ starVisible gapC xTopC ↔ (p.1.1 ≤ 2 → 0 ≤ p.1.2) ∧
      (2 ≤ p.1.1 → 10 ≤ 3 * p.1.1 + 2 * p.1.2) ∧ (3 < p.1.1 → 4 * p.1.1 + 3 * p.1.2 ≤ 15) := by
  rw [mem_starVisible_gapBC_nonneg (k := 2) (c := 6) (by norm_num) (by norm_num) (by norm_num)
    (by rw [gapC_def, γInC_eq]) (x₀ := xTopC) rfl hp]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun hx ↦ by linarith [h2 hx], h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun hx ↦ by linarith [h2 hx], h3⟩⟩
private lemma mem_starVisible_gapC_abs (q : ↥gapC) : q ∈ starVisible gapC xTopC ↔
    (|q.1.1| ≤ 2 → 0 ≤ q.1.2) ∧ (2 ≤ |q.1.1| → 10 ≤ 3 * |q.1.1| + 2 * q.1.2) ∧
      (3 < |q.1.1| → 4 * |q.1.1| + 3 * q.1.2 ≤ 15) := by
  rcases le_total 0 q.1.1 with h | h
  · rw [abs_of_nonneg h]; exact mem_starVisible_gapC_nonneg h
  · rw [← (reflX_star reflX_mem_gapC (by simp) q).1,
      mem_starVisible_gapC_nonneg (by dsimp [reflX]; linarith)]; simp [reflX, abs_of_nonpos h]
/-- Star-visibility from `xTopB` on the right half `{p | 0 ≤ p.1.1}` of `gapB`. -/
theorem mem_starVisible_gapB_nonneg {p : ↥gapB} (hp : 0 ≤ p.1.1) :
    p ∈ starVisible gapB xTopB ↔ (p.1.1 ≤ 2 → 0 ≤ p.1.2) ∧
      (2 ≤ p.1.1 → p.1.1 ≤ 3 ∧ 20 ≤ 5 * p.1.1 + 4 * p.1.2) := by
  rw [mem_starVisible_gapBC_nonneg (k := 1) (c := 9 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by rw [gapB_def, γInAB_eq]) (x₀ := xTopB) rfl hp]
  refine and_congr_right fun _ ↦ ⟨fun ⟨h2, h3⟩ hx2 ↦
      ⟨by_contra fun hx3 ↦ by linarith [h2 hx2, h3 (not_le.1 hx3)], by linarith [h2 hx2]⟩,
    fun h2 ↦ ⟨fun hx2 ↦ by linarith [(h2 hx2).2],
      fun hx3 ↦ absurd hx3 (h2 (by linarith)).1.not_gt⟩⟩
private lemma mem_starVisible_gapB_abs (q : ↥gapB) : q ∈ starVisible gapB xTopB ↔
    (|q.1.1| ≤ 2 → 0 ≤ q.1.2) ∧ (2 ≤ |q.1.1| → |q.1.1| ≤ 3 ∧ 20 ≤ 5 * |q.1.1| + 4 * q.1.2) := by
  rcases le_total 0 q.1.1 with h | h
  · rw [abs_of_nonneg h]; exact mem_starVisible_gapB_nonneg h
  · rw [← (reflX_star reflX_mem_gapB (by simp) q).1,
      mem_starVisible_gapB_nonneg (by dsimp [reflX]; linarith)]; simp [reflX, abs_of_nonpos h]
/-- Outer-alcove height bound: `γOutBC q ≤ 1` and `1 < q.2` force `|q.1| ≤ 3`. -/
theorem abs_fst_le_three_of_γOutBC {q : ℝ × ℝ} (hOut : γOutBC q ≤ 1) (hy : 1 < q.2) :
    |q.1| ≤ 3 := by
  dsimp [γOutBC] at hOut; rw [max_le_iff, max_le_iff, min_le_iff] at hOut
  exact hOut.2.2.elim (fun _ ↦ by linarith) fun _ ↦ by exfalso; linarith [le_abs_self q.2]
private lemma mem_gapBC_of_two_le {k c u v : ℝ} (hu2 : 2 ≤ u) (hu4 : u ≤ 4)
    (h23 : 2 * u + 3 * |v| ≤ 15) (h31 : u ≤ 3 ∨ |v| ≤ 1) :
    (u, v) ∈ StarAnnulus γOutBC (γInBC k c) :=
  mem_starAnnulus_iff.2 ⟨fun h ↦ by linarith [congrArg Prod.fst h],
    le_max_of_le_left (by rw [abs_of_nonneg (by linarith)]; linarith), by
      dsimp [γOutBC]; rw [abs_of_nonneg (by linarith)]
      exact max_le (by linarith) (max_le (by linarith)
        (h31.elim (fun _ ↦ min_le_of_left_le (by linarith)) min_le_of_right_le))⟩
private lemma mem_gapC_of_two_le {u v : ℝ} (hu2 : 2 ≤ u) (hu4 : u ≤ 4)
    (h23 : 2 * u + 3 * |v| ≤ 15) (h31 : u ≤ 3 ∨ |v| ≤ 1) : (u, v) ∈ gapC := by
  rw [gapC_def, γInC_eq]; exact mem_gapBC_of_two_le hu2 hu4 h23 h31
/-- Right-half membership criterion (`2 ≤ u`) for `gapB`. -/
theorem mem_gapB_of_two_le {u v : ℝ} (hu2 : 2 ≤ u) (hu4 : u ≤ 4)
    (h23 : 2 * u + 3 * |v| ≤ 15) (h31 : u ≤ 3 ∨ |v| ≤ 1) : (u, v) ∈ gapB := by
  rw [gapB_def, γInAB_eq]; exact mem_gapBC_of_two_le hu2 hu4 h23 h31
private lemma shadowSeg_gapC_sub {p : ℝ × ℝ}
    (hp : p ∈ shadowSeg 2 4 (-(3 / 2)) 5 ∨ p ∈ shadowSeg 3 4 (-(4 / 3)) 5) : p ∈ gapC := by
  rcases hp with h | h <;> rw [mem_shadowSeg_iff] at h
  · have hy2 : |p.2| ≤ 2 := abs_le.2 ⟨by linarith [h.1.2, h.2], by linarith [h.1.1, h.2]⟩
    exact mem_gapC_of_two_le h.1.1 h.1.2 (by linarith [h.1.2, hy2])
      ((le_or_gt p.1 3).imp id fun _ ↦ abs_le.2 ⟨by linarith [h.1.2, h.2], by linarith [h.2]⟩)
  · have hy1 : |p.2| ≤ 1 := abs_le.2 ⟨by linarith [h.1.2, h.2], by linarith [h.1.1, h.2]⟩
    exact mem_gapC_of_two_le (by linarith [h.1.1]) h.1.2 (by linarith [h.1.2, hy1]) (Or.inr hy1)

private lemma mem_starFrontier_gapC_nonneg {p : ↥gapC} (hp : 0 ≤ p.1.1) :
    p ∈ starFrontier gapC xTopC ↔
      p.1 ∈ shadowSeg 2 4 (-(3 / 2)) 5 ∨ p.1 ∈ shadowSeg 3 4 (-(4 / 3)) 5 := by
  constructor
  · intro hF; rcases p with ⟨⟨x, y⟩, hmem⟩; dsimp at hp ⊢
    have hOut := hmem.2.2; dsimp [γOutBC] at hOut
    rw [max_le_iff, max_le_iff, min_le_iff, abs_of_nonneg hp] at hOut
    have hx4 : x ≤ 4 := by linarith [hOut.2.1]
    have hIn := hmem.2.1; dsimp [γInC] at hIn; rw [le_max_iff, abs_of_nonneg hp] at hIn
    by_contra hnot; push Not at hnot
    obtain ⟨h1, h2, h3⟩ := (mem_starVisible_gapC_nonneg (p := ⟨(x, y), hmem⟩) hp).1
      (mem_starVisible_of_frontier isClosed_gapC hF)
    by_cases hx2 : x < 2
    · have hy2 : 2 < y := hIn.elim (fun _ ↦ by linarith) fun h' ↦ by
        rw [abs_of_nonneg (h1 hx2.le)] at h'; linarith
      exact not_frontier_open₂ hF (fun q ↦ |q.1|) (fun _ ↦ 2) (fun _ ↦ 0) Prod.snd
        ⟨by dsimp; rw [abs_of_nonneg hp]; exact hx2, by dsimp; linarith⟩ fun q hq ↦
          (mem_starVisible_gapC_abs q).2 ⟨fun _ ↦ hq.2.le, fun h ↦ absurd hq.1 h.not_gt,
            fun h ↦ absurd hq.1 (by linarith)⟩
    · push Not at hx2; have h10 : 10 < 3 * x + 2 * y := lt_of_le_of_ne (h2 hx2)
        fun _ ↦ hnot.1 (mem_shadowSeg_iff.2 ⟨⟨hx2, hx4⟩, by linarith⟩)
      by_cases h3y : x < 3 ∨ 1 < y
      · exact not_frontier_open₂ hF (fun _ ↦ 1) (fun q ↦ max (4 - |q.1|) q.2) (fun _ ↦ 10)
          (fun q ↦ 3 * |q.1| + 2 * q.2)
          ⟨by dsimp; rw [abs_of_nonneg hp, lt_max_iff]; exact h3y.imp (fun _ ↦ by linarith) id,
            by dsimp; rw [abs_of_nonneg hp]; exact h10⟩
          fun q hq ↦ (mem_starVisible_gapC_abs q).2 ⟨fun _ ↦ by linarith [hq.2], fun _ ↦ hq.2.le,
            fun h ↦ absurd h ((lt_max_iff.1 hq.1).elim (fun _ ↦ by linarith)
              (abs_fst_le_three_of_γOutBC q.2.2.2)).not_gt⟩
      · push Not at h3y
        have h415 : 4 * x + 3 * y < 15 := lt_of_le_of_ne
          ((eq_or_lt_of_le h3y.1).elim (fun _ ↦ by linarith [h3y.2]) h3)
          fun _ ↦ hnot.2 (mem_shadowSeg_iff.2 ⟨⟨h3y.1, hx4⟩, by linarith⟩)
        exact not_frontier_open₂ hF (fun _ ↦ 0) (fun q ↦ min (q.1 - 2) (3 * q.1 + 2 * q.2 - 10))
          (fun q ↦ 4 * q.1 + 3 * q.2) (fun _ ↦ 15) ⟨lt_min (by linarith) (by linarith), h415⟩
          fun q hq ↦ (mem_starVisible_gapC_nonneg (by linarith [(lt_min_iff.1 hq.1).1])).2
            ⟨fun h ↦ absurd h (by linarith [(lt_min_iff.1 hq.1).1]),
              fun _ ↦ by linarith [(lt_min_iff.1 hq.1).2], fun _ ↦ hq.2.le⟩
  · rintro (h | h)
    · refine shadowSeg_frontier_along isClosed_gapC (by norm_num) (-(3 / 2)) 5 (-1) 0
        (fun _ hq ↦ shadowSeg_gapC_sub (Or.inl hq)) (fun t ht _ ↦ (mem_starVisible_gapC_nonneg
          (by linarith [ht.1])).2 ⟨fun _ ↦ by linarith [ht.1, ht.2], fun _ ↦ by linarith,
          fun _ ↦ by linarith [ht.1]⟩) (fun t ht ↦ ⟨(t - 2) / 2, by linarith [ht.1], fun δ _ _ ↦
            have hy2 : |-(3 / 2) * t + 5 + 0 * δ| ≤ 2 :=
              abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
            ⟨mem_gapC_of_two_le (by linarith) (by linarith [ht.2]) (by linarith [ht.2])
              ((le_or_gt t 3).imp (fun _ ↦ by linarith)
                fun _ ↦ abs_le.2 ⟨by linarith [ht.2], by linarith⟩),
            fun hq ↦ absurd (((mem_starVisible_gapC_nonneg (by linarith [ht.1])).1 hq).2.1
              (by linarith)) (by dsimp at *; linarith)⟩⟩) p h
    · refine shadowSeg_frontier_along isClosed_gapC (by norm_num) (-(4 / 3)) 5 1 0
        (fun _ hq ↦ shadowSeg_gapC_sub (Or.inr hq)) (fun t ht _ ↦ (mem_starVisible_gapC_nonneg
          (by linarith [ht.1])).2 ⟨fun _ ↦ by linarith [ht.1, ht.2],
          fun _ ↦ by linarith [ht.1], fun _ ↦ by linarith⟩) (fun t ht ↦ ⟨(4 - t) / 2,
          by linarith [ht.2], fun δ _ _ ↦
            have hy1 : |-(4 / 3) * t + 5 + 0 * δ| ≤ 1 :=
              abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
            ⟨mem_gapC_of_two_le (by linarith [ht.1]) (by linarith) (by linarith) (Or.inr hy1),
            fun hq ↦ absurd (((mem_starVisible_gapC_nonneg (by linarith [ht.1])).1 hq).2.2
              (by linarith [ht.1])) (by dsimp at *; linarith)⟩⟩) p h

/-- Exact 4-segment frontier of `starVisible gapC xTopC` (`csr14.png(d)`). -/
theorem starFrontier_gapC_xTopC : starFrontier gapC xTopC = {p | p.1 ∈
    shadowSeg (-4) (-3) (4 / 3) 5 ∪ shadowSeg (-4) (-2) (3 / 2) 5 ∪
    shadowSeg 2 4 (-(3 / 2)) 5 ∪ shadowSeg 3 4 (-(4 / 3)) 5} := by
  ext p; simp only [Set.mem_union]; rcases le_total 0 p.1.1 with hp | hp
  · rw [mem_starFrontier_gapC_nonneg hp]
    refine ⟨fun h ↦ h.elim (fun h' ↦ Or.inl (Or.inr h')) Or.inr, ?_⟩
    rintro (((h | h) | h) | h) <;> [skip; skip; exact Or.inl h; exact Or.inr h] <;>
      (rw [mem_shadowSeg_iff] at h; linarith [h.1.2])
  · rw [← (reflX_star reflX_mem_gapC (by simp) p).2, mem_starFrontier_gapC_nonneg
      (by dsimp [reflX]; linarith), reflX_shadowSeg_iff, reflX_shadowSeg_iff]; simp only [neg_neg]
    refine ⟨fun h ↦ h.elim (fun h' ↦ Or.inl (Or.inl (Or.inr h')))
      (fun h' ↦ Or.inl (Or.inl (Or.inl h'))), ?_⟩
    rintro (((h | h) | h) | h) <;> [exact Or.inr h; exact Or.inl h; skip; skip] <;>
      (rw [mem_shadowSeg_iff] at h; linarith [h.1.1])

/-- At `xTopC = (0, 5)` in `gapC`, `starGapCount gapC xTopC = 4` (`csr14.png(d)`). -/
theorem starGapCount_gapC_xTopC : starGapCount gapC xTopC = 4 := starGapCount_shadowSegs
  ![-4, -4, 2, 3] ![-3, -2, 4, 4] ![4 / 3, 3 / 2, -(3 / 2), -(4 / 3)] ![5, 5, 5, 5]
  (fun i ↦ by fin_cases i <;> norm_num)
  (fun i j hij ↦ Set.disjoint_left.2 fun _ hi hj ↦ by
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;>
      (dsimp at hi hj; rw [mem_shadowSeg_iff] at hi hj
       linarith [hi.1.1, hi.1.2, hj.1.1, hj.1.2]))
  (fun p ↦ by
    rw [starFrontier_gapC_xTopC]; dsimp
    exact ⟨fun h ↦ by rcases h with ((h | h) | h) | h; exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩],
      fun ⟨i, hi⟩ ↦ match i with
        | 0 => Or.inl (Or.inl (Or.inl hi)) | 1 => Or.inl (Or.inl (Or.inr hi))
        | 2 => Or.inl (Or.inr hi) | 3 => Or.inr hi⟩)
  (fun i p hp ↦ match i with
    | 0 => (reflX_mem_gapC p).1
        (shadowSeg_gapC_sub (Or.inr (reflX_shadowSeg_iff.2 (by simpa using hp))))
    | 1 => (reflX_mem_gapC p).1
        (shadowSeg_gapC_sub (Or.inl (reflX_shadowSeg_iff.2 (by simpa using hp))))
    | 2 => shadowSeg_gapC_sub (Or.inl hp) | 3 => shadowSeg_gapC_sub (Or.inr hp))

private lemma shadowSeg_gapB_sub : shadowSeg 2 3 (-(5 / 4)) 5 ⊆ gapB := fun _ h ↦ by
  rw [mem_shadowSeg_iff] at h
  exact mem_gapB_of_two_le h.1.1 (by linarith [h.1.2])
    (by rw [abs_of_nonneg (by linarith [h.1.2, h.2])]; linarith [h.1.1, h.2]) (Or.inl h.1.2)

private lemma mem_starFrontier_gapB_nonneg {p : ↥gapB} (hp : 0 ≤ p.1.1) :
    p ∈ starFrontier gapB xTopB ↔ p.1 ∈ shadowSeg 2 3 (-(5 / 4)) 5 := by
  constructor
  · intro hF; rcases p with ⟨⟨x, y⟩, hmem⟩; dsimp at hp ⊢
    have hIn := hmem.2.1; dsimp [γInAB] at hIn; rw [le_max_iff, abs_of_nonneg hp] at hIn
    by_contra hnot; obtain ⟨h1, h2⟩ := (mem_starVisible_gapB_nonneg (p := ⟨(x, y), hmem⟩) hp).1
      (mem_starVisible_of_frontier isClosed_gapB hF)
    by_cases hx2 : x < 2
    · have hy52 : 5 / 2 < y := hIn.elim (fun _ ↦ by linarith) fun h' ↦ by
        rw [abs_of_nonneg (h1 hx2.le)] at h'; linarith
      exact not_frontier_open₂ hF (fun q ↦ |q.1|) (fun _ ↦ 2) (fun _ ↦ 0) Prod.snd
        ⟨by dsimp; rw [abs_of_nonneg hp]; exact hx2, by dsimp; linarith⟩ fun q hq ↦
          (mem_starVisible_gapB_abs q).2 ⟨fun _ ↦ hq.2.le, fun h ↦ absurd hq.1 h.not_gt⟩
    · push Not at hx2; obtain ⟨hx3, h20⟩ := h2 hx2
      have h20_gt : 20 < 5 * x + 4 * y :=
        lt_of_le_of_ne h20 fun _ ↦ hnot (mem_shadowSeg_iff.2 ⟨⟨hx2, hx3⟩, by linarith⟩)
      exact not_frontier_open₂ hF (fun _ ↦ 1) Prod.snd (fun _ ↦ 20) (fun q ↦ 5 * |q.1| + 4 * q.2)
        ⟨by dsimp; linarith, by dsimp; rw [abs_of_nonneg hp]; exact h20_gt⟩ fun q hq ↦
          (mem_starVisible_gapB_abs q).2 ⟨fun _ ↦ by linarith [hq.1],
            fun _ ↦ ⟨abs_fst_le_three_of_γOutBC q.2.2.2 hq.1, hq.2.le⟩⟩
  · exact shadowSeg_frontier_along isClosed_gapB (by norm_num) (-(5 / 4)) 5 (-1) 0
      shadowSeg_gapB_sub (fun t ht _ ↦ (mem_starVisible_gapB_nonneg (by linarith [ht.1])).2
        ⟨fun _ ↦ by linarith [ht.1, ht.2], fun _ ↦ ⟨ht.2.le, by linarith⟩⟩)
      (fun t ht ↦ ⟨(t - 2) / 2, by linarith [ht.1], fun δ _ _ ↦
        ⟨mem_gapB_of_two_le (by linarith) (by linarith [ht.2])
          (by rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1, ht.2])
          (Or.inl (by linarith [ht.2])),
        fun hq ↦ absurd (((mem_starVisible_gapB_nonneg (by linarith [ht.1])).1 hq).2
          (by linarith)).2 (by dsimp at *; linarith)⟩⟩) p

/-- Exact 2-segment frontier of `starVisible gapB xTopB` (`csr14.png(b)`). -/
theorem starFrontier_gapB_xTopB : starFrontier gapB xTopB =
    {p | p.1 ∈ shadowSeg (-3) (-2) (5 / 4) 5 ∪ shadowSeg 2 3 (-(5 / 4)) 5} := by
  ext p; simp only [Set.mem_union]; rcases le_total 0 p.1.1 with hp | hp
  · rw [mem_starFrontier_gapB_nonneg hp]
    exact ⟨Or.inr, fun h ↦ h.elim (fun l ↦ by rw [mem_shadowSeg_iff] at l; linarith [l.1.2]) id⟩
  · rw [← (reflX_star reflX_mem_gapB (by simp) p).2, mem_starFrontier_gapB_nonneg
      (by dsimp [reflX]; linarith), reflX_shadowSeg_iff]; simp only [neg_neg]
    exact ⟨Or.inl, fun h ↦ h.elim id fun r ↦ by rw [mem_shadowSeg_iff] at r; linarith [r.1.1]⟩

/-- At `xTopB = (0, 5)` in `gapB`, `starGapCount gapB xTopB = 2` (`csr14.png(b)`). -/
theorem starGapCount_gapB_xTopB : starGapCount gapB xTopB = 2 :=
  starGapCount_shadowSeg2 (by norm_num) (by norm_num) _ _ _ _
    (Set.disjoint_left.2 fun _ h1 h2 ↦ by
      rw [mem_shadowSeg_iff] at h1 h2; linarith [h1.1.2, h2.1.1])
    (fun p hp ↦ (reflX_mem_gapB p).1
      (shadowSeg_gapB_sub (reflX_shadowSeg_iff.2 (by simpa using hp))))
    shadowSeg_gapB_sub starFrontier_gapB_xTopB

/-- Horizontal-axis reflection invariance of `gapA`. -/
theorem reflY_mem_gapA (p : ℝ × ℝ) : reflY p ∈ gapA ↔ p ∈ gapA := by
  simp only [gapA_def, mem_starAnnulus_iff, ne_eq, reflY, Prod.ext_iff, neg_eq_zero,
    γOutA, γOutBC, γInAB, abs_neg]
private lemma mem_gapA_of_neg {u v : ℝ} (hu3 : -3 ≤ u) (hu0 : u < 0) (hv0 : 0 ≤ v)
    (h23 : 2 * (-u) + 3 * v ≤ 15) (h9 : 2 ≤ -u ∨ 9 / 2 ≤ -u + v) : (u, v) ∈ gapA := by
  refine mem_starAnnulus_iff.2 ⟨fun h ↦ by linarith [congrArg Prod.fst h], ?_, ?_⟩
  · dsimp [γInAB]; rw [abs_of_neg hu0, abs_of_nonneg hv0]
    exact h9.elim (fun _ ↦ le_max_of_le_left (by linarith))
      fun _ ↦ le_max_of_le_right (by linarith)
  · dsimp [γOutA]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu0.not_ge, abs_of_nonneg hv0]
    exact max_le (by linarith) (by linarith)
private lemma gapA_bound_of_ray {x y : ℝ} (hmem : (x, y) ∈ gapA) (hy : 0 ≤ y)
    (hray : 5 * (x + 3) ≤ 2 * y) : x ≤ -(15 / 11) := by
  have hOut := hmem.2.2; dsimp [γOutA] at hOut; by_cases hx : 0 ≤ x
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h] at hOut; dsimp [γOutBC] at hOut
    rw [max_le_iff, abs_of_nonneg hx, abs_of_nonneg hy] at hOut; linarith
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, max_le_iff, abs_of_nonneg hy] at hOut; linarith
private lemma seg_pt_left {x y u : ℝ} (hx : x + 3 ≠ 0) :
    (1 - u / (x + 3)) • ((-3 : ℝ), (0 : ℝ)) + (u / (x + 3)) • (x, y) =
      (-3 + u, u * y / (x + 3)) := by ext <;> simp [smul_eq_mul] <;> field_simp; ring
/-- Star-visibility from `xLeftA` on the upper half `{p | 0 ≤ p.1.2}` of `gapA`. -/
theorem mem_starVisible_gapA_nonneg {p : ↥gapA} (hp : 0 ≤ p.1.2) :
    p ∈ starVisible gapA xLeftA ↔ p.1.1 ≤ -2 ∨ 5 * (p.1.1 + 3) ≤ 2 * p.1.2 := by
  rcases p with ⟨⟨x, y⟩, hmem⟩; dsimp at hp ⊢; have hOut := hmem.2.2; constructor
  · intro hvis; by_contra hnot; push Not at hnot
    obtain ⟨ε, hε, hε1, hε2⟩ := exists_eps_half (min 1 ((x + 2) / 2)) (5 * (x + 3) - 2 * y)
      (2 * y + 1) (lt_min one_pos (by linarith)) (by linarith) (by linarith)
    have hε' : ε ≤ 1 ∧ ε ≤ (x + 2) / 2 :=
      ⟨hε1.trans (min_le_left _ _), hε1.trans (min_le_right _ _)⟩
    have hq := (hvis ⟨(1 + ε) / (x + 3), div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩).2.1
    rw [xLeftA_val, seg_pt_left (by linarith)] at hq; dsimp [γInAB] at hq
    rw [abs_of_nonpos (by linarith),
      abs_of_nonneg (div_nonneg (by positivity) (by linarith))] at hq
    rcases le_max_iff.1 hq with h1 | h1; · linarith
    · have h2 := mul_le_mul_of_nonneg_left
        ((le_div_iff₀ (by norm_num)).1 h1) (by linarith : 0 ≤ x + 3)
      rw [mul_add, mul_div_cancel₀ _ (by linarith : x + 3 ≠ 0)] at h2
      nlinarith only [h2, hε, hε2, hnot.1, hnot.2, show 2 * ((x + 3) * (9 / 2)) - 2 * ((x + 3) *
        -(-3 + (1 + ε)) + (1 + ε) * y) = (5 * (x + 3) - 2 * y) + ε * (2 * (x + 3)) - ε * (2 * y)
        from by ring]
  · intro hor t
    have hx_neg : x < 0 :=
      hor.elim (fun _ ↦ by linarith) fun h ↦ by linarith [gapA_bound_of_ray hmem hp h]
    dsimp [γOutA] at hOut; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx_neg.not_ge,
      max_le_iff, abs_of_nonneg hp] at hOut
    set τ : ℝ := (t : ℝ); set qx := (1 - τ) * (-3) + τ * x; set qy := τ * y
    have ht0 : 0 ≤ τ := t.2.1; have ht1 : τ ≤ 1 := t.2.2
    have hq1_neg : qx < 0 := (eq_or_lt_of_le ht0).elim (fun h ↦ by dsimp [qx]; rw [← h]; norm_num)
      fun h ↦ by dsimp [qx]; nlinarith only [h, ht1, hx_neg]
    rw [xLeftA_val,
      show (1 - τ) • ((-3 : ℝ), (0 : ℝ)) + τ • (x, y) = (qx, qy) by ext <;> simp [qx, qy]]
    refine mem_gapA_of_neg (by dsimp [qx]; nlinarith only [ht0, ht1, hOut.2]) hq1_neg
      (mul_nonneg ht0 hp) (by dsimp [qx, qy]; nlinarith only [ht0, ht1, hOut.1]) ?_
    by_cases hq2 : qx ≤ -2; · exact Or.inl (by linarith)
    · have hx2 : -2 < x :=
        by_contra fun hle ↦ hq2 (by dsimp [qx]; nlinarith only [ht0, ht1, not_lt.1 hle])
      have hτx : 1 < τ * (x + 3) := by dsimp [qx] at hq2; linarith [not_le.1 hq2]
      have hid : 2 * (x + 3) * (τ * (y - x - 3) - 3 / 2) =
          2 * (τ * (x + 3) - 1) * (y - x - 3) + (2 * y - 5 * (x + 3)) := by ring
      refine Or.inr ?_; rw [show -qx + qy = 3 + τ * (y - x - 3) by dsimp [qx, qy]; ring]
      nlinarith only [hx2, hid, hτx, hor.resolve_left (by linarith)]
private lemma mem_starVisible_gapA_abs (q : ↥gapA) :
    q ∈ starVisible gapA xLeftA ↔ q.1.1 ≤ -2 ∨ 5 * (q.1.1 + 3) ≤ 2 * |q.1.2| := by
  rcases le_total 0 q.1.2 with h | h; · rw [abs_of_nonneg h]; exact mem_starVisible_gapA_nonneg h
  · rw [← (reflY_star reflY_mem_gapA (by simp) q).1, mem_starVisible_gapA_nonneg
      (by dsimp [reflY]; linarith)]; simp [reflY, abs_of_nonpos h]
private lemma shadowSeg_gapA_sub : shadowSeg (-2) (-(15 / 11)) (5 / 2) (15 / 2) ⊆ gapA := by
  intro _ h; rw [mem_shadowSeg_iff] at h
  exact mem_gapA_of_neg (by linarith [h.1.1]) (by linarith [h.1.2])
    (by linarith [h.1.1, h.2]) (by linarith [h.1.2, h.2]) (Or.inr (by linarith [h.1.1, h.2]))
private lemma mem_starFrontier_gapA_nonneg {p : ↥gapA} (hp : 0 ≤ p.1.2) :
    p ∈ starFrontier gapA xLeftA ↔ p.1 ∈ shadowSeg (-2) (-(15 / 11)) (5 / 2) (15 / 2) := by
  constructor
  · intro hF; rcases p with ⟨⟨x, y⟩, hmem⟩; dsimp at hp ⊢
    have hvis := mem_starVisible_gapA_nonneg (p := ⟨(x, y), hmem⟩) hp
    by_contra hnot; have hv := mem_starVisible_of_frontier isClosed_gapA hF
    by_cases hx2 : x < -2
    · exact not_frontier_open₂ hF Prod.fst (fun _ ↦ -2) (fun _ ↦ 0) (fun _ ↦ 1)
        ⟨hx2, zero_lt_one⟩ fun q hq ↦ (mem_starVisible_gapA_abs q).2 (Or.inl hq.1.le)
    · push Not at hx2; by_cases hy52 : y < 5 / 2
      · have hx_eq : x = -2 := le_antisymm ((hvis.1 hv).elim id fun h ↦ by linarith) hx2
        exact not_frontier_open₂ hF Prod.fst (fun _ ↦ 2) (fun q ↦ |q.2|) (fun _ ↦ 5 / 2)
          ⟨by dsimp; linarith, by dsimp; rw [abs_of_nonneg hp]; exact hy52⟩ fun q hq ↦
            (mem_starVisible_gapA_abs q).2 (Or.inl (by_contra fun hgt ↦ by
              push Not at hgt; have hq1 : |q.1.1| < 2 := abs_lt.2 ⟨by linarith, hq.1⟩
              have hqIn := q.2.2.1; dsimp [γInAB] at hqIn
              rcases le_max_iff.1 hqIn with h' | h' <;> linarith [hq.2]))
      · push Not at hy52
        have hray : 5 * (x + 3) < 2 * y := by
          rcases hvis.1 hv with hle | hge
          · have hx_eq : x = -2 := le_antisymm hle hx2; subst hx_eq
            exact lt_of_le_of_ne (by linarith) fun _ ↦
              hnot (mem_shadowSeg_iff.2 ⟨⟨le_rfl, by norm_num⟩, by linarith⟩)
          · exact lt_of_le_of_ne hge fun _ ↦
              hnot (mem_shadowSeg_iff.2 ⟨⟨hx2, gapA_bound_of_ray hmem hp hge⟩, by linarith⟩)
        exact not_frontier_open₂ hF (fun _ ↦ 0) Prod.snd (fun q ↦ 5 * (q.1 + 3)) (fun q ↦ 2 * q.2)
          ⟨by dsimp; linarith, hray⟩
          fun q hq ↦ (mem_starVisible_gapA_nonneg hq.1.le).2 (Or.inr hq.2.le)
  · exact shadowSeg_frontier_along isClosed_gapA (by norm_num) (5 / 2) (15 / 2) 1 1
      shadowSeg_gapA_sub
      (fun t ht _ ↦ (mem_starVisible_gapA_nonneg (by linarith [ht.1])).2 (Or.inr (by linarith)))
      (fun t ht ↦ ⟨min ((-(15 / 11) - t) / 2) ((15 - (2 * (-t) + 3 * (5 / 2 * t + 15 / 2))) / 4),
        lt_min (by linarith [ht.2]) (by linarith [ht.2]), fun δ _ hδ ↦
          have h1 := hδ.trans (min_le_left _ _); have h2 := hδ.trans (min_le_right _ _)
          ⟨mem_gapA_of_neg (by linarith [ht.1]) (by linarith [ht.2]) (by linarith [ht.1])
            (by linarith) (Or.inr (by linarith [ht.1])), fun hq ↦ by
            rcases (mem_starVisible_gapA_nonneg (by linarith [ht.1])).1 hq with h1 | h2 <;>
              [linarith [ht.1]; (dsimp at h2; linarith)]⟩⟩) p
/-- Exact 2-segment frontier of `starVisible gapA xLeftA`. -/
theorem starFrontier_gapA_xLeftA :
    starFrontier gapA xLeftA = {p | p.1 ∈ shadowSeg (-2) (-(15 / 11)) (5 / 2) (15 / 2) ∪
      shadowSeg (-2) (-(15 / 11)) (-(5 / 2)) (-(15 / 2))} := by
  ext p; simp only [Set.mem_union]; rcases le_total 0 p.1.2 with hp | hp
  · rw [mem_starFrontier_gapA_nonneg hp]; exact ⟨Or.inl, fun h ↦ h.elim id fun b ↦ by
      rw [mem_shadowSeg_iff] at b; linarith [b.1.1, b.2]⟩
  · rw [← (reflY_star reflY_mem_gapA (by simp) p).2, mem_starFrontier_gapA_nonneg
      (by dsimp [reflY]; linarith), reflY_shadowSeg_iff]
    exact ⟨Or.inr, fun h ↦ h.elim
      (fun t ↦ by rw [mem_shadowSeg_iff] at t; linarith [t.1.1, t.2]) id⟩
/-- At `xLeftA = (-3, 0)` in `gapA`, `starGapCount gapA xLeftA = 2`. -/
theorem starGapCount_gapA_xLeftA : starGapCount gapA xLeftA = 2 :=
  starGapCount_shadowSeg2 (by norm_num) (by norm_num) _ _ _ _
    (Set.disjoint_left.2 fun _ h1 h2 ↦ by
      rw [mem_shadowSeg_iff] at h1 h2; linarith [h1.1.1, h1.2, h2.1.1, h2.2])
    shadowSeg_gapA_sub (fun p hp ↦ (reflY_mem_gapA p).1
      (shadowSeg_gapA_sub (reflY_shadowSeg_iff.2 (by simpa using hp)))) starFrontier_gapA_xLeftA
/-- At `gapCoverCA xTopC = (-3, 0)` in `gapA`, `starGapCount` equals `2`. -/
theorem starGapCount_gapA_coverCA : starGapCount gapA (gapCoverCA xTopC) = 2 := by
  rw [gapCoverCA_xTopC, starGapCount_gapA_xLeftA]
end GapCounts

/-! ### 5. Non-commutativity, agreement at `xTopB`, and covering-space sensor lifting -/
section CoveringComparisonAndLift
/-- `gapCoverCA` does not commute with `starGapCount` (`4 ≠ 2`, `csr14.png(d)`). -/
theorem starGapCount_gapC_ne_gapA_cover :
    starGapCount gapC xTopC ≠ starGapCount gapA (gapCoverCA xTopC) := by
  rw [starGapCount_gapC_xTopC, starGapCount_gapA_coverCA]; decide
/-- `gapCoverCA` fails global commutation with `starGapCount`. -/
theorem gapCoverCA_not_commute_starGapCount :
    ¬ (∀ x : ↥gapC, starGapCount gapC x = starGapCount gapA (gapCoverCA x)) :=
  fun h ↦ starGapCount_gapC_ne_gapA_cover (h xTopC)
/-- At `xTopB`, `gapCoverBA` agrees with `starGapCount` (`2 = 2`). -/
theorem starGapCount_gapB_eq_gapA_cover :
    starGapCount gapB xTopB = starGapCount gapA (gapCoverBA xTopB) := by
  rw [gapCoverBA_xTopB, starGapCount_gapB_xTopB, starGapCount_gapA_xLeftA]
/-- Explicit outer-boundary initialized path action on `(↥gapA, xLeftA)` for non-vacuity. -/
@[expose] noncomputable def gapABoundaryAction :
    InitPathAction (MeasurableSignal TwoSignControl) ↥gapA xLeftA where
  toFun u := gapAHomeomorph.symm (-(circleAction u), 1)
  continuous_toFun := gapAHomeomorph.symm.continuous.comp
    (circleAction.continuous_toFun.neg.prodMk continuous_const)
  map_empty := by
    rw [circleAction.map_empty, ← gapAHomeomorph_xLeftA, gapAHomeomorph.symm_apply_apply]
@[simp] theorem gapABoundaryAction_apply (u : MeasurableSignal TwoSignControl) :
    gapABoundaryAction u = gapAHomeomorph.symm (-(circleAction u), 1) := by rfl
/-- Lifting corollary (`cor:Lift`, `ex:GapNavTrees`): any `(h, p)` on `(↥gapA, xLeftA)` lifts via
`gapCoverCA` to `(h', p')` on `(↥gapC, xTopC)` realizing `HistEquiv` and `IEquiv`. -/
theorem cor_lift_gapC_to_gapA {U Y : Type*} [MetricSpace U] [BoundedSpace U] [Nonempty U]
    [MeasurableSpace Y] (h : ↥gapA → Y) (hh : Measurable h)
    (p : InitPathAction (MeasurableSignal U) ↥gapA xLeftA) :
    ∃ (h' : ↥gapC → Y) (hh' : Measurable h')
      (p' : InitPathAction (MeasurableSignal U) ↥gapC xTopC),
      HistEquiv (Environment.ofStructure xLeftA ⟨h, hh, p⟩)
        (Environment.ofStructure xTopC ⟨h', hh', p'⟩) ∧
      IEquiv (Environment.ofStructure xLeftA ⟨h, hh, p⟩)
        (Environment.ofStructure xTopC ⟨h', hh', p'⟩) := by
  obtain ⟨h', hh', p', hHist⟩ := cor_lift_measurableSignal
    (Environment.ofStructure xLeftA ⟨h, hh, p⟩) xTopC gapCoverCA isPointedCoveringMap_gapCoverCA
  exact ⟨h', hh', p', hHist, (equivEquiv _ _).2 hHist⟩

/-- Lifting corollary (`cor:Lift`, `ex:GapNavTrees`): any `(h, p)` on `(↥gapA, xLeftA)` lifts via
`gapCoverBA` to `(h', p')` on `(↥gapB, xTopB)` realizing `HistEquiv` and `IEquiv`. -/
theorem cor_lift_gapB_to_gapA {U Y : Type*} [MetricSpace U] [BoundedSpace U] [Nonempty U]
    [MeasurableSpace Y] (h : ↥gapA → Y) (hh : Measurable h)
    (p : InitPathAction (MeasurableSignal U) ↥gapA xLeftA) :
    ∃ (h' : ↥gapB → Y) (hh' : Measurable h')
      (p' : InitPathAction (MeasurableSignal U) ↥gapB xTopB),
      HistEquiv (Environment.ofStructure xLeftA ⟨h, hh, p⟩)
        (Environment.ofStructure xTopB ⟨h', hh', p'⟩) ∧
      IEquiv (Environment.ofStructure xLeftA ⟨h, hh, p⟩)
        (Environment.ofStructure xTopB ⟨h', hh', p'⟩) := by
  obtain ⟨h', hh', p', hHist⟩ := cor_lift_measurableSignal
    (Environment.ofStructure xLeftA ⟨h, hh, p⟩) xTopB gapCoverBA isPointedCoveringMap_gapCoverBA
  exact ⟨h', hh', p', hHist, (equivEquiv _ _).2 hHist⟩
end CoveringComparisonAndLift
end Papers.arxiv_2402_18323


