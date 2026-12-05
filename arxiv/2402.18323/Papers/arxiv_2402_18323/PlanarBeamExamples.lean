module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vadim K. Weinstein and Steven M. LaValle, "Equivalent Environments and Covering Spaces for Robots",
arXiv:2402.18323 (v1), https://arxiv.org/abs/2402.18323. Original paper copyright (c) 2024 Vadim K.
Weinstein and Steven M. LaValle, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2402.18323/README.md. -/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.Rank
public import Mathlib.Topology.Homotopy.Equiv
public import PaperLib.GroupTheory.FreeGroup.SchreierRank
public import Papers.arxiv_2402_18323.Bisimulation
public import Papers.arxiv_2402_18323.CoveringEnvironments
public import Papers.arxiv_2402_18323.MeasurableSignalSpace

import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Topology.Homotopy.Monodromy.Basic

/-!
# Planar Multi-Holed Beam-Sensing Environments (`ex:Beams2`, `fig:Beam2`)

Formalizes the three compact planar multi-holed beam-sensing environments of `ex:Beams2` and
`fig:Beam2` (`main.tex` L2034–2064, `csr15.png`) under standard Lean axioms:
1. Compact Polish planar domains `beamBaseSet` (2 holes), `beamCover3Set` (4 holes), and
   `beamCover4Set` (5 holes) in $\mathbb{C}$ with covering projections `beamMap3` and `beamMap4`.
2. Van Kampen isomorphism $\pi_1(\mathrm{beamBaseSet}) \simeq^* F_2$ (`TauCeti.vanKampenEquiv`),
   Schreier ranks 4 and 5 (`IsFreeGroup.rank_subgroup_add_index_eq`), and mutual non-covering,
   non-homeomorphism, and non-factoring theorems.
3. Green/blue beam sensors, `cor_lift_measurableSignal`, equivariant full `PathAction`s realizing
   all sensor labels, non-existence of environment homomorphisms between the 3- and 4-sheeted
   covers, and the pullback bisimulation $z^3 = w^4$ (`histEquiv_iff_exists_bisimulation`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContinuousMap Monoid.Coprod NNReal Topology unitInterval

namespace Papers.arxiv_2402_18323

/-! ### 1. Planar domains, compactness, and $z \mapsto z^n$ covering maps -/
section PlanarCoveringDomains

/-- Two-holed compact planar base domain in $\mathbb{C}$ (`fig:Beam2`(a)). -/
def beamBaseSet : Set ℂ := {w | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 4 ∧ (1 / 2 : ℝ) ≤ ‖w - (5 / 2 : ℂ)‖}
theorem beamBaseSet_def :
    beamBaseSet = {w : ℂ | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 4 ∧ (1 / 2 : ℝ) ≤ ‖w - (5 / 2 : ℂ)‖} := by rfl
@[simp] theorem mem_beamBaseSet_iff {w : ℂ} :
    w ∈ beamBaseSet ↔ 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 4 ∧ (1 / 2 : ℝ) ≤ ‖w - (5 / 2 : ℂ)‖ := by rfl
/-- $n$-sheeted planar covering domain $\{z \in \mathbb{C} \mid z \ne 0 \land z^n \in X_a\}$. -/
def beamCoverSet (n : ℕ) : Set ℂ := {z | z ≠ 0 ∧ z ^ n ∈ beamBaseSet}
theorem beamCoverSet_def (n : ℕ) : beamCoverSet n = {z | z ≠ 0 ∧ z ^ n ∈ beamBaseSet} := by rfl
@[simp] theorem mem_beamCoverSet_iff {n : ℕ} {z : ℂ} :
    z ∈ beamCoverSet n ↔ z ≠ 0 ∧ z ^ n ∈ beamBaseSet := by rfl
/-- Three-sheeted, four-holed planar covering domain (`fig:Beam2`(b)). -/
abbrev beamCover3Set : Set ℂ := beamCoverSet 3
/-- Four-sheeted, five-holed planar covering domain (`fig:Beam2`(c)). -/
abbrev beamCover4Set : Set ℂ := beamCoverSet 4

private lemma norm_five_halves : ‖(5 / 2 : ℂ)‖ = (5 / 2 : ℝ) := by
  rw [show (5 / 2 : ℂ) = ((5 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real]; norm_num
private lemma mem_beamBase_ofReal {x : ℝ} (h1 : 1 ≤ x) (h4 : x ≤ 4) (h5 : 1 / 2 ≤ |x - 5 / 2|) :
    (x : ℂ) ∈ beamBaseSet :=
  have hx : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  ⟨by linarith, by linarith, by
    rwa [show (x : ℂ) - 5 / 2 = ((x - 5 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]⟩
private lemma ne_zero_of_mem_beamBaseSet {w : ℂ} (hw : w ∈ beamBaseSet) : w ≠ 0 :=
  fun h0 ↦ by have h1 := hw.1; rw [h0, norm_zero] at h1; linarith

theorem isClosed_beamBaseSet : IsClosed beamBaseSet :=
  (isClosed_le continuous_const continuous_norm).inter ((isClosed_le continuous_norm
    continuous_const).inter (isClosed_le continuous_const (continuous_norm.comp
      ((continuous_id (X := ℂ)).sub continuous_const))))
theorem isCompact_beamBaseSet : IsCompact beamBaseSet :=
  (isCompact_closedBall (0 : ℂ) 4).of_isClosed_subset isClosed_beamBaseSet
    fun _ hw ↦ Metric.mem_closedBall.2 (by simpa [dist_zero_right] using hw.2.1)
instance instCompactSpaceBeamBase : CompactSpace ↥beamBaseSet :=
  isCompact_iff_compactSpace.1 isCompact_beamBaseSet
instance instPolishSpaceBeamBase : PolishSpace ↥beamBaseSet := isClosed_beamBaseSet.polishSpace
theorem isClosed_beamCoverSet {n : ℕ} (hn : n ≠ 0) : IsClosed (beamCoverSet n) :=
  (show beamCoverSet n = (fun z : ℂ ↦ z ^ n) ⁻¹' beamBaseSet from Set.ext fun _ ↦
    ⟨fun h ↦ h.2, fun h ↦ ⟨fun h0 ↦ by
      have h1 : 1 ≤ ‖(0 : ℂ) ^ n‖ := h0 ▸ h.1; rw [zero_pow hn, norm_zero] at h1; linarith,
      h⟩⟩) ▸ isClosed_beamBaseSet.preimage (continuous_pow n)
theorem isCompact_beamCoverSet {n : ℕ} (hn : n ≠ 0) : IsCompact (beamCoverSet n) :=
  (isCompact_closedBall (0 : ℂ) 4).of_isClosed_subset (isClosed_beamCoverSet hn)
    fun z hz ↦ Metric.mem_closedBall.2 <| by
      rw [dist_zero_right]; by_contra hgt; push Not at hgt; linarith [hz.2.2.1, norm_pow z n,
        lt_of_le_of_lt (le_self_pow₀ (by norm_num) hn) (pow_lt_pow_left₀ hgt (by norm_num) hn)]
instance instCompactSpaceBeamCover {n : ℕ} [NeZero n] : CompactSpace ↥(beamCoverSet n) :=
  isCompact_iff_compactSpace.1 (isCompact_beamCoverSet (NeZero.ne n))
instance instPolishSpaceBeamCover {n : ℕ} [NeZero n] : PolishSpace ↥(beamCoverSet n) :=
  (isClosed_beamCoverSet (NeZero.ne n)).polishSpace

/-- Canonical projection $z \mapsto z^n$ from `beamCoverSet n` to `beamBaseSet`. -/
def beamMap (n : ℕ) (z : ↥(beamCoverSet n)) : ↥beamBaseSet := ⟨z.1 ^ n, z.2.2⟩
@[simp] theorem beamMap_apply (n : ℕ) (z : ↥(beamCoverSet n)) :
    (beamMap n z : ℂ) = z.1 ^ n := by rfl
/-- Three-sheeted covering projection $z \mapsto z^3$ (`fig:Beam2`(b) $\to$ (a)). -/
abbrev beamMap3 : ↥beamCover3Set → ↥beamBaseSet := beamMap 3
/-- Four-sheeted covering projection $z \mapsto z^4$ (`fig:Beam2`(c) $\to$ (a)). -/
abbrev beamMap4 : ↥beamCover4Set → ↥beamBaseSet := beamMap 4
@[continuity, fun_prop] theorem continuous_beamMap (n : ℕ) : Continuous (beamMap n) :=
  ((continuous_pow n).comp continuous_subtype_val).subtype_mk _
theorem isCoveringMap_beamMap (n : ℕ) (hn : n ≠ 0) : IsCoveringMap (beamMap n) :=
  let S : Set {w : ℂ // w ≠ 0} := {w | w.1 ∈ beamBaseSet}
  let pPow : {x : ℂ // x ≠ 0} → {x : ℂ // x ≠ 0} := fun x ↦ ⟨x.1 ^ n, pow_ne_zero n x.2⟩
  let eE : ↥(beamCoverSet n) ≃ₜ ↥(pPow ⁻¹' S) := ⟨⟨fun z ↦ ⟨⟨z.1, z.2.1⟩, z.2.2⟩,
    fun z ↦ ⟨z.1.1, z.1.2, z.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, by fun_prop, by fun_prop⟩
  let eB : ↥S ≃ₜ ↥beamBaseSet := ⟨⟨fun w ↦ ⟨w.1.1, w.2⟩,
    fun w ↦ ⟨⟨w.1, ne_zero_of_mem_beamBaseSet w.2⟩, w.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    by fun_prop, by fun_prop⟩
  (((isCoveringMap_npow (𝕜 := ℂ) n (Nat.cast_ne_zero.2 hn)).restrictPreimage S
    ).homeomorph_comp eB).comp_homeomorph eE
theorem isCoveringMap_beamMap3 : IsCoveringMap beamMap3 := isCoveringMap_beamMap 3 (by decide)
theorem isCoveringMap_beamMap4 : IsCoveringMap beamMap4 := isCoveringMap_beamMap 4 (by decide)

theorem natCard_fiber_beamMap (n : ℕ) (hn : n ≠ 0) (w : ↥beamBaseSet) :
    Nat.card (beamMap n ⁻¹' {w}) = n := by
  have hw0 : w.1 ≠ 0 := ne_zero_of_mem_beamBaseSet w.2
  let r₀ := Complex.exp (Complex.log w.1 / (n : ℂ)); have hr₀ : r₀ ≠ 0 := Complex.exp_ne_zero _
  have hr₀n : r₀ ^ n = w.1 := by
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn), Complex.exp_log hw0]
  let e : (beamMap n ⁻¹' {w}) ≃ rootsOfUnity n ℂ :=
    ⟨fun z ↦ ⟨Units.mk0 (z.1.1 / r₀) (div_ne_zero z.1.2.1 hr₀), by
        rw [mem_rootsOfUnity', Units.val_mk0, div_pow, hr₀n,
          show z.1.1 ^ n = w.1 from congrArg Subtype.val z.2, div_self hw0]⟩,
      fun ζ ↦ have hζ : ((ζ.1 : ℂˣ) : ℂ) ^ n = 1 := (mem_rootsOfUnity' n ζ.1).1 ζ.2
        ⟨⟨(ζ.1 : ℂ) * r₀, mul_ne_zero (Units.ne_zero ζ.1) hr₀,
          by rw [mul_pow, hζ, one_mul, hr₀n]; exact w.2⟩,
          Subtype.ext (by change ((ζ.1 : ℂ) * r₀) ^ n = w.1; rw [mul_pow, hζ, one_mul, hr₀n])⟩,
      fun _ ↦ Subtype.ext (Subtype.ext (div_mul_cancel₀ _ hr₀)),
      fun _ ↦ Subtype.ext (Units.ext (mul_div_cancel_right₀ _ hr₀))⟩
  have : NeZero n := ⟨hn⟩; rw [Nat.card_congr e, Complex.card_rootsOfUnity n]
theorem natCard_fiber_beamMap3 (w : ↥beamBaseSet) : Nat.card (beamMap3 ⁻¹' {w}) = 3 :=
  natCard_fiber_beamMap 3 (by decide) w
theorem natCard_fiber_beamMap4 (w : ↥beamBaseSet) : Nat.card (beamMap4 ⁻¹' {w}) = 4 :=
  natCard_fiber_beamMap 4 (by decide) w

end PlanarCoveringDomains

/-! ### 2. Van Kampen decomposition and $\pi_1(\mathrm{beamBaseSet}) \simeq^* F_2$ -/
section BaseFundamentalGroup

/-- Left open lobe of `beamBaseSet` around the hole at $0$. -/
def beamLeft : Set ↥beamBaseSet := {w | w.1.re < (7 / 4 : ℝ)}
/-- Right open lobe of `beamBaseSet` around the hole at $5 / 2$. -/
def beamRight : Set ↥beamBaseSet := {w | (3 / 2 : ℝ) < w.1.re}
theorem beamLeft_def : beamLeft = {w : ↥beamBaseSet | w.1.re < (7 / 4 : ℝ)} := by rfl
theorem beamRight_def : beamRight = {w : ↥beamBaseSet | (3 / 2 : ℝ) < w.1.re} := by rfl
/-- Basepoint $13 / 8 \in \mathrm{beamLeft} \cap \mathrm{beamRight}$ in `beamBaseSet`. -/
noncomputable def beamMidPt : ↥beamBaseSet :=
  ⟨((13 / 8 : ℝ) : ℂ), mem_beamBase_ofReal (by norm_num) (by norm_num) (by norm_num)⟩
@[simp] theorem beamMidPt_val : (beamMidPt : ℂ) = (13 / 8 : ℂ) := by dsimp [beamMidPt]; norm_num
theorem beamMidPt_mem_beamLeft : beamMidPt ∈ beamLeft := by dsimp [beamLeft, beamMidPt]; norm_num
theorem beamMidPt_mem_beamRight : beamMidPt ∈ beamRight := by
  dsimp [beamRight, beamMidPt]; norm_num
private lemma isOpen_beamLeft : IsOpen beamLeft :=
  isOpen_lt (Complex.continuous_re.comp continuous_subtype_val) continuous_const
private lemma isOpen_beamRight : IsOpen beamRight :=
  isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)

private noncomputable def circleRadialEquiv (A : Set ↥beamBaseSet) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (hlb : ∀ w : ↥A, r ≤ ‖w.1.1 - c‖)
    (hinc : ∀ u : Circle, ∃ h : c + (r : ℂ) * (u : ℂ) ∈ beamBaseSet, (⟨_, h⟩ : ↥beamBaseSet) ∈ A)
    (hhom : ∀ (t : I) (w : ↥A), ∃ h : ((1 - (t : ℝ) : ℝ) : ℂ) *
      (c + (r : ℂ) * ((w.1.1 - c) / ‖w.1.1 - c‖)) + ((t : ℝ) : ℂ) * w.1.1 ∈ beamBaseSet,
      (⟨_, h⟩ : ↥beamBaseSet) ∈ A) : ↥A ≃ₕ Circle :=
  let subC : Continuous fun w : ↥A ↦ w.1.1 - c :=
    (continuous_subtype_val.comp continuous_subtype_val).sub continuous_const
  let proj : C(↥A, Circle) := ⟨fun w ↦ ⟨(w.1.1 - c) / ‖w.1.1 - c‖, mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (lt_of_lt_of_le hr (hlb w)).ne'])⟩,
    (subC.div (Complex.continuous_ofReal.comp (continuous_norm.comp subC))
      fun w ↦ Complex.ofReal_ne_zero.2 (lt_of_lt_of_le hr (hlb w)).ne').subtype_mk _⟩
  let incl : C(Circle, ↥A) := ⟨fun u ↦ ⟨⟨_, (hinc u).1⟩, (hinc u).2⟩, by fun_prop⟩
  { toFun := proj, invFun := incl
    left_inv := ⟨⟨fun p ↦ ⟨⟨_, (hhom p.1 p.2).1⟩, (hhom p.1 p.2).2⟩,
      Continuous.subtype_mk (Continuous.subtype_mk (((Complex.continuous_ofReal.comp
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).mul
        ((continuous_subtype_val.comp continuous_subtype_val).comp
          ((incl.continuous.comp proj.continuous).comp continuous_snd))).add
        ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
          ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_snd))) _) _⟩,
      fun w ↦ by ext; change _ = c + (r : ℂ) * ((w.1.1 - c) / ‖w.1.1 - c‖); simp,
      fun _ ↦ by ext; simp⟩
    right_inv := by
      have : proj.comp incl = ContinuousMap.id Circle := by
        ext u; change (c + (r : ℂ) * (u : ℂ) - c) / (‖c + (r : ℂ) * (u : ℂ) - c‖ : ℂ) = (u : ℂ)
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
          u.norm_coe, mul_one, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]
      rw [this] }

private lemma mem_beamBase_of_re_lt {z : ℂ} (hre : z.re < (7 / 4 : ℝ))
    (h1 : 1 ≤ ‖z‖) (h4 : ‖z‖ ≤ 4) : z ∈ beamBaseSet := by
  have hle := Complex.abs_re_le_norm (z - (5 / 2 : ℂ))
  rw [show (z - (5 / 2 : ℂ)).re = z.re - 5 / 2 by simp] at hle
  exact ⟨h1, h4, by linarith [neg_le_abs (z.re - 5 / 2)]⟩
private lemma beamLeft_homotopy_mem (t : I) (w : ↥beamLeft) :
    let z : ℂ := ((1 - (t : ℝ) : ℝ) : ℂ) * (0 + (1 : ℂ) * ((w.1.1 - 0) / ‖w.1.1 - 0‖)) +
      ((t : ℝ) : ℂ) * w.1.1
    ∃ h : z ∈ beamBaseSet, (⟨z, h⟩ : ↥beamBaseSet) ∈ beamLeft := by
  intro z; set c : ℝ := (1 - (t : ℝ)) / ‖w.1.1‖ + (t : ℝ)
  have hz : z = (c : ℂ) * w.1.1 := by dsimp [z, c]; simp; ring
  have hw1 := w.1.2.1; have hw0 : 0 < ‖w.1.1‖ := by linarith
  have hc : 0 < c := (eq_or_lt_of_le t.2.1).elim
    (fun h ↦ by simpa [c, ← h] using div_pos one_pos hw0)
    fun h ↦ add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.2 t.2.2) hw0.le) h
  have hzn : ‖z‖ = (1 - (t : ℝ)) + (t : ℝ) * ‖w.1.1‖ := by
    rw [hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, add_mul,
      div_mul_cancel₀ _ hw0.ne']
  have hz_re : z.re < (7 / 4 : ℝ) := by
    rw [hz, Complex.re_ofReal_mul]; rcases le_or_gt w.1.1.re 0 with hle | hgt
    · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hc.le hle) (by norm_num)
    · exact lt_of_le_of_lt (mul_le_of_le_one_left hgt.le
        (by linarith [div_le_self (sub_nonneg.2 t.2.2) hw1])) w.2
  exact ⟨mem_beamBase_of_re_lt hz_re (by rw [hzn]; nlinarith [t.2.1, t.2.2, hw1])
    (by rw [hzn]; nlinarith [t.2.1, t.2.2, w.1.2.2.1]), hz_re⟩
/-- Explicit radial homotopy equivalence from `beamLeft` onto `Circle`. -/
noncomputable def beamLeftEquivCircle : ↥beamLeft ≃ₕ Circle :=
  circleRadialEquiv beamLeft 0 1 zero_lt_one (fun w ↦ by simpa using w.1.2.1) (fun u ↦ by
    have hre : ((0 : ℂ) + (1 : ℂ) * (u : ℂ)).re < (7 / 4 : ℝ) := by
      simpa using lt_of_le_of_lt ((Complex.re_le_norm (u : ℂ)).trans_eq u.norm_coe) (by norm_num)
    exact ⟨mem_beamBase_of_re_lt hre (by simp [u.norm_coe]) (by simp [u.norm_coe]), hre⟩)
    (fun t w ↦ by simpa [beamLeft] using beamLeft_homotopy_mem t w)

private lemma beamRightPt_mem {v : ℂ} (hv : ‖v‖ = (1 / 2 : ℝ)) :
    let w := (5 / 2 : ℂ) + v
    ∃ h : w ∈ beamBaseSet, (⟨w, h⟩ : ↥beamBaseSet) ∈ beamRight := by
  intro w; have h := Complex.abs_re_le_norm v; rw [hv] at h
  have hre : 2 ≤ w.re := by rw [show w.re = 5 / 2 + v.re by simp [w]]; linarith [neg_le_abs v.re]
  exact ⟨⟨by linarith [Complex.abs_re_le_norm w, le_abs_self w.re],
    by linarith [norm_add_le (5 / 2 : ℂ) v, norm_five_halves, hv],
    by rw [show w - 5 / 2 = v by simp [w], hv]⟩, show (3 / 2 : ℝ) < w.re by linarith⟩
private lemma beamRight_homotopy_mem (t : I) (w : ↥beamRight) :
    let z : ℂ := ((1 - (t : ℝ) : ℝ) : ℂ) * ((5 / 2 : ℂ) + ((1 / 2 : ℝ) : ℂ) *
        ((w.1.1 - 5 / 2) / ‖w.1.1 - 5 / 2‖)) + ((t : ℝ) : ℂ) * w.1.1
    ∃ h : z ∈ beamBaseSet, (⟨z, h⟩ : ↥beamBaseSet) ∈ beamRight := by
  intro z; set v : ℂ := ((1 / 2 : ℝ) : ℂ) * ((w.1.1 - 5 / 2) / ‖w.1.1 - 5 / 2‖)
  have hw₀ := w.1.2.2.2; have h1t : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2; have ht0 := t.2.1
  have hv : ‖v‖ = (1 / 2 : ℝ) := by
    simp [v, Complex.norm_real, div_self (by linarith : ‖w.1.1 - 5 / 2‖ ≠ 0)]
  obtain ⟨hw₁, hw₁_re⟩ := beamRightPt_mem hv
  have hre1 : (3 / 2 : ℝ) < 5 / 2 + v.re := by simpa [beamRight, Complex.add_re] using hw₁_re
  have hz_re : (3 / 2 : ℝ) < z.re := by
    rw [show z.re = (1 - (t : ℝ)) * (5 / 2 + v.re) + (t : ℝ) * w.1.1.re by simp [z, v]]
    exact (eq_or_lt_of_le ht0).elim (fun h ↦ by rw [← h]; norm_num; exact hre1) fun h ↦ by
      linarith [mul_le_mul_of_nonneg_left hre1.le h1t, mul_lt_mul_of_pos_left w.2 h]
  have hz4 : ‖z‖ ≤ 4 := by
    have htr := norm_add_le (((1 - (t : ℝ) : ℝ) : ℂ) * ((5 / 2 : ℂ) + v)) (((t : ℝ) : ℂ) * w.1.1)
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1t,
      Real.norm_of_nonneg ht0] at htr; nlinarith [w.1.2.2.1, hw₁.2.1]
  have hzc : (1 / 2 : ℝ) ≤ ‖z - (5 / 2 : ℂ)‖ := by
    have hsub : z - (5 / 2 : ℂ) = (((1 - (t : ℝ)) * ((1 / 2 : ℝ) / ‖w.1.1 - (5 / 2 : ℂ)‖) +
      (t : ℝ) : ℝ) : ℂ) * (w.1.1 - (5 / 2 : ℂ)) := by dsimp [z, v]; push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), add_mul,
      mul_assoc, div_mul_cancel₀ _ (by linarith)]; nlinarith
  exact ⟨⟨by linarith [Complex.abs_re_le_norm z, le_abs_self z.re], hz4, hzc⟩, hz_re⟩
/-- Explicit radial homotopy equivalence from `beamRight` onto `Circle`. -/
noncomputable def beamRightEquivCircle : ↥beamRight ≃ₕ Circle :=
  circleRadialEquiv beamRight (5 / 2) (1 / 2) (by norm_num) (fun w ↦ w.1.2.2.2) (fun u ↦
    beamRightPt_mem (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      u.norm_coe, mul_one])) beamRight_homotopy_mem

theorem isPathConnected_beamLeft : IsPathConnected beamLeft :=
  isPathConnected_iff_pathConnectedSpace.2 beamLeftEquivCircle.symm.pathConnectedSpace
theorem isPathConnected_beamRight : IsPathConnected beamRight :=
  isPathConnected_iff_pathConnectedSpace.2 beamRightEquivCircle.symm.pathConnectedSpace
theorem isSimplyConnected_beamLeft_inter_beamRight : IsSimplyConnected (beamLeft ∩ beamRight) :=
  let S : Set ℂ := {w : ℂ | (3 / 2 : ℝ) < w.re ∧ w.re < (7 / 4 : ℝ)} ∩ Metric.closedBall 0 4
  have : SimplyConnectedSpace ↥S := ((((convex_Ioo (3 / 2 : ℝ) (7 / 4)).linear_preimage
    Complex.reLm).inter (convex_closedBall (0 : ℂ) 4)).isSimplyConnected ⟨(13 / 8 : ℂ),
      ⟨by norm_num, by norm_num⟩, Metric.mem_closedBall.2 (by rw [dist_zero_right]; norm_num)⟩
    ).simplyConnectedSpace
  (Homeomorph.toHomotopyEquiv (⟨⟨fun w ↦ ⟨w.1.1, ⟨w.2.2, w.2.1⟩,
    Metric.mem_closedBall.2 (by simpa [dist_zero_right] using w.1.2.2.1)⟩,
    fun z ↦ ⟨⟨z.1, mem_beamBase_of_re_lt z.2.1.2
      (by linarith [Complex.abs_re_le_norm z.1, le_abs_self z.1.re, z.2.1.1])
      (by simpa [dist_zero_right] using Metric.mem_closedBall.1 z.2.2)⟩, z.2.1.2, z.2.1.1⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, by fun_prop, by fun_prop⟩ : ↥(beamLeft ∩ beamRight) ≃ₜ ↥S)
    ).simplyConnectedSpace
private lemma beamLeft_union_beamRight : beamLeft ∪ beamRight = Set.univ :=
  Set.eq_univ_of_forall fun w ↦ (lt_or_ge w.1.re (7 / 4 : ℝ)).elim Or.inl
    fun h ↦ Or.inr (show (3 / 2 : ℝ) < w.1.re by linarith)
instance instPathConnectedSpaceBeamBase : PathConnectedSpace ↥beamBaseSet :=
  pathConnectedSpace_iff_univ.2 (beamLeft_union_beamRight ▸ isPathConnected_beamLeft.union
    isPathConnected_beamRight ⟨beamMidPt, beamMidPt_mem_beamLeft, beamMidPt_mem_beamRight⟩)

theorem pathConnectedSpace_beamCoverSet (n : ℕ) (hn : n ≠ 0) :
    PathConnectedSpace ↥(beamCoverSet n) := by
  have hcov := isCoveringMap_beamMap n hn
  let zOne : ↥(beamCoverSet n) := ⟨(1 : ℂ), one_ne_zero, by
    simpa [one_pow] using mem_beamBase_ofReal le_rfl (by norm_num) (by norm_num)⟩
  let ιC : C(Circle, ↥(beamCoverSet n)) := ⟨fun u ↦ ⟨u, Circle.coe_ne_zero u, by
    simp [norm_pow, u.norm_coe]; have htr := norm_sub_norm_le (5 / 2 : ℂ) ((u : ℂ) ^ n)
    rw [norm_sub_rev, norm_five_halves, norm_pow, u.norm_coe, one_pow] at htr; linarith⟩,
    by fun_prop⟩
  have hjoin (z : ↥(beamCoverSet n)) : Joined z zOne := by
    let γ := PathConnectedSpace.somePath (beamMap n z) (beamMap n zOne)
    let Γ := hcov.liftPath γ z γ.source
    have hΓ1 : (Γ 1).1 ^ n = 1 := by
      have h : (beamMap n (Γ 1) : ℂ) = (beamMap n zOne : ℂ) :=
        congrArg Subtype.val ((congrFun (hcov.liftPath_lifts γ z γ.source) 1).trans γ.target)
      simpa [beamMap, zOne] using h
    have hn1 : ‖(Γ 1).1‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).1
      (by simpa [norm_pow] using congrArg norm hΓ1)
    exact Joined.trans ⟨⟨Γ, hcov.liftPath_zero γ z γ.source, rfl⟩⟩
      ((PathConnectedSpace.joined ⟨(Γ 1).1, mem_sphere_zero_iff_norm.2 hn1⟩ 1).map ιC.continuous)
  exact ⟨⟨zOne⟩, fun z₁ z₂ ↦ (hjoin z₁).trans (hjoin z₂).symm⟩
instance instPathConnectedSpaceBeamCover {n : ℕ} [NeZero n] :
    PathConnectedSpace ↥(beamCoverSet n) := pathConnectedSpace_beamCoverSet n (NeZero.ne n)

private noncomputable def freeUnitCoprodEquivCoprodI :
    (FreeGroup Unit ∗ FreeGroup Unit) ≃* Monoid.CoprodI (fun _ : Fin 2 ↦ FreeGroup Unit) :=
  let F := fun _ : Fin 2 ↦ FreeGroup Unit
  MonoidHom.toMulEquiv
    (Monoid.Coprod.lift (Monoid.CoprodI.of (M := F) (i := (0 : Fin 2)))
      (Monoid.CoprodI.of (M := F) (i := (1 : Fin 2))))
    (Monoid.CoprodI.lift fun i ↦ if i = 0 then Monoid.Coprod.inl else Monoid.Coprod.inr)
    (Monoid.Coprod.hom_ext (FreeGroup.ext_hom _ _ fun _ ↦ rfl)
      (FreeGroup.ext_hom _ _ fun _ ↦ rfl))
    (Monoid.CoprodI.ext_hom _ _ fun i ↦ FreeGroup.ext_hom _ _ fun _ ↦ by fin_cases i <;> rfl)

/-- Fundamental group isomorphism $\pi_1(\mathrm{beamBaseSet}, w_0) \simeq^* F_2$
via Seifert–van Kampen (`TauCeti.vanKampenEquiv`). -/
noncomputable def beamBaseFundamentalGroupEquiv (w₀ : ↥beamBaseSet) :
    FundamentalGroup ↥beamBaseSet w₀ ≃* FreeGroup (Fin 2) :=
  have hCover : interior beamLeft ∪ interior beamRight = Set.univ := by
    rw [isOpen_beamLeft.interior_eq, isOpen_beamRight.interior_eq, beamLeft_union_beamRight]
  have hVK := TauCeti.vanKampenEquiv hCover isPathConnected_beamLeft isPathConnected_beamRight
    isSimplyConnected_beamLeft_inter_beamRight beamMidPt_mem_beamLeft beamMidPt_mem_beamRight
  let toFree (A : Set ↥beamBaseSet) (hA : beamMidPt ∈ A) (e : ↥A ≃ₕ Circle) :
      FundamentalGroup A ⟨beamMidPt, hA⟩ ≃* FreeGroup Unit :=
    (e.fundamentalGroupMulEquiv ⟨beamMidPt, hA⟩).trans
      ((Circle.fundamentalGroupMulEquiv _).trans FreeGroup.mulEquivIntOfUnique.symm)
  ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected w₀ beamMidPt).trans hVK.symm).trans
    (((MulEquiv.coprodCongr (toFree _ beamMidPt_mem_beamLeft beamLeftEquivCircle)
      (toFree _ beamMidPt_mem_beamRight beamRightEquivCircle)).trans
      freeUnitCoprodEquivCoprodI).trans freeGroupEquivCoprodI.symm)
theorem isFreeGroup_fundamentalGroup_beamBase (w₀ : ↥beamBaseSet) :
    IsFreeGroup (FundamentalGroup ↥beamBaseSet w₀) :=
  IsFreeGroup.ofMulEquiv (beamBaseFundamentalGroupEquiv w₀).symm
theorem fg_fundamentalGroup_beamBase (w₀ : ↥beamBaseSet) :
    Group.FG (FundamentalGroup ↥beamBaseSet w₀) :=
  Group.fg_of_surjective (f := (beamBaseFundamentalGroupEquiv w₀).symm.toMonoidHom)
    (beamBaseFundamentalGroupEquiv w₀).symm.surjective
theorem rank_fundamentalGroup_beamBase (w₀ : ↥beamBaseSet)
    [Group.FG (FundamentalGroup ↥beamBaseSet w₀)] :
    Group.rank (FundamentalGroup ↥beamBaseSet w₀) = 2 := by
  rw [Group.rank_congr (beamBaseFundamentalGroupEquiv w₀), FreeGroup.rank_eq_card, Nat.card_fin]

end BaseFundamentalGroup

/-! ### 3. General covering Schreier rank formula and mutual non-covering theorems -/
section CoveringRankAndObstruction

private lemma finite_fiber_of_compact {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    [CompactSpace E] [T1Space B] {q : E → B} (hq : IsCoveringMap q) (b : B) :
    Finite (q ⁻¹' {b}) :=
  have : DiscreteTopology (q ⁻¹' {b}) := (hq b).discreteTopology_fiber
  have : CompactSpace (q ⁻¹' {b}) :=
    isCompact_iff_compactSpace.1 (isClosed_singleton.preimage hq.continuous).isCompact
  finite_of_compact_of_discrete

/-- General covering rank identity via `IsCoveringMap.map_injective`, orbit-stabilizer
(`IsCoveringMap.card_fiber_eq_index`), and Schreier's exact rank formula. -/
theorem covering_freeGroup_rank_eq {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    [CompactSpace E] [PathConnectedSpace E] [T1Space B]
    {q : E → B} (hq : IsCoveringMap q) (e₀ : E)
    [IsFreeGroup (FundamentalGroup B (q e₀))] [Group.FG (FundamentalGroup B (q e₀))] :
    IsFreeGroup (FundamentalGroup E e₀) ∧ Group.FG (FundamentalGroup E e₀) ∧
      ∀ [Group.FG (FundamentalGroup E e₀)],
        Group.rank (FundamentalGroup E e₀) + Nat.card (q ⁻¹' {q e₀}) =
          Nat.card (q ⁻¹' {q e₀}) * Group.rank (FundamentalGroup B (q e₀)) + 1 := by
  let H := (FundamentalGroup.map ⟨q, hq.continuous⟩ e₀).range
  have hidx : Nat.card (q ⁻¹' {q e₀}) = H.index := by
    simpa [H, FundamentalGroup.mapOfEq_rfl ⟨q, hq.continuous⟩] using
      hq.card_fiber_eq_index ⟨e₀, rfl⟩
  have := finite_fiber_of_compact hq (q e₀)
  have : H.FiniteIndex := ⟨by rw [← hidx]; exact Nat.card_ne_zero.2 ⟨⟨⟨e₀, rfl⟩⟩, inferInstance⟩⟩
  have : IsFreeGroup H := Subgroup.isFreeGroupOfIsFreeGroup H
  have eH : FundamentalGroup E e₀ ≃* H := MonoidHom.ofInjective (hq.map_injective e₀)
  refine ⟨IsFreeGroup.ofMulEquiv eH.symm, Group.fg_of_surjective
    (f := eH.symm.toMonoidHom) eH.symm.surjective, fun {_} ↦ ?_⟩
  have hsch := IsFreeGroup.rank_subgroup_add_index_eq H
  rwa [← Group.rank_congr eH, ← hidx] at hsch

private lemma beamCover_fg_rank (n : ℕ) [NeZero n] (z₀ : ↥(beamCoverSet n)) :
    IsFreeGroup (FundamentalGroup ↥(beamCoverSet n) z₀) ∧
      Group.FG (FundamentalGroup ↥(beamCoverSet n) z₀) ∧
      ∀ [Group.FG (FundamentalGroup ↥(beamCoverSet n) z₀)],
        Group.rank (FundamentalGroup ↥(beamCoverSet n) z₀) = n + 1 := by
  have hn := NeZero.ne n; have := isFreeGroup_fundamentalGroup_beamBase (beamMap n z₀)
  have := fg_fundamentalGroup_beamBase (beamMap n z₀)
  obtain ⟨hfree, hfg, hr⟩ := covering_freeGroup_rank_eq (isCoveringMap_beamMap n hn) z₀
  exact ⟨hfree, hfg, fun {_} ↦ by
    have hsch := hr
    rw [natCard_fiber_beamMap n hn, rank_fundamentalGroup_beamBase] at hsch; omega⟩
theorem isFreeGroup_fundamentalGroup_beamCover3 (z₀ : ↥beamCover3Set) :
    IsFreeGroup (FundamentalGroup ↥beamCover3Set z₀) := (beamCover_fg_rank 3 z₀).1
theorem fg_fundamentalGroup_beamCover3 (z₀ : ↥beamCover3Set) :
    Group.FG (FundamentalGroup ↥beamCover3Set z₀) := (beamCover_fg_rank 3 z₀).2.1
theorem rank_fundamentalGroup_beamCover3 (z₀ : ↥beamCover3Set)
    [Group.FG (FundamentalGroup ↥beamCover3Set z₀)] :
    Group.rank (FundamentalGroup ↥beamCover3Set z₀) = 4 := (beamCover_fg_rank 3 z₀).2.2
theorem isFreeGroup_fundamentalGroup_beamCover4 (z₀ : ↥beamCover4Set) :
    IsFreeGroup (FundamentalGroup ↥beamCover4Set z₀) := (beamCover_fg_rank 4 z₀).1
theorem fg_fundamentalGroup_beamCover4 (z₀ : ↥beamCover4Set) :
    Group.FG (FundamentalGroup ↥beamCover4Set z₀) := (beamCover_fg_rank 4 z₀).2.1
theorem rank_fundamentalGroup_beamCover4 (z₀ : ↥beamCover4Set)
    [Group.FG (FundamentalGroup ↥beamCover4Set z₀)] :
    Group.rank (FundamentalGroup ↥beamCover4Set z₀) = 5 := (beamCover_fg_rank 4 z₀).2.2

private lemma no_covering_beamCover (m n : ℕ) [NeZero m] [NeZero n]
    (himp : ∀ d : ℕ, 1 ≤ d → (m + 1) + d ≠ d * (n + 1) + 1) :
    ¬ ∃ q : ↥(beamCoverSet m) → ↥(beamCoverSet n), IsCoveringMap q := by
  rintro ⟨q, hq⟩; obtain ⟨z₀⟩ := (inferInstance : PathConnectedSpace ↥(beamCoverSet m)).nonempty
  have := (beamCover_fg_rank n (q z₀)).1; have := (beamCover_fg_rank n (q z₀)).2.1
  have := (beamCover_fg_rank m z₀).2.1; have := finite_fiber_of_compact hq (q z₀)
  have hsch := (covering_freeGroup_rank_eq hq z₀).2.2
  rw [(beamCover_fg_rank m z₀).2.2, (beamCover_fg_rank n (q z₀)).2.2] at hsch
  exact himp _ (Nat.pos_of_ne_zero (Nat.card_ne_zero.2 ⟨⟨⟨z₀, rfl⟩⟩, inferInstance⟩)) hsch
/-- No covering map from `beamCover3Set` to `beamCover4Set` ($4 + d = 5d + 1$ impossible). -/
theorem no_covering_beamCover3_to_beamCover4 :
    ¬ ∃ q : ↥beamCover3Set → ↥beamCover4Set, IsCoveringMap q :=
  no_covering_beamCover 3 4 fun d _ h ↦ by nlinarith
/-- No covering map from `beamCover4Set` to `beamCover3Set` ($5 + d = 4d + 1$ impossible). -/
theorem no_covering_beamCover4_to_beamCover3 :
    ¬ ∃ q : ↥beamCover4Set → ↥beamCover3Set, IsCoveringMap q :=
  no_covering_beamCover 4 3 fun d _ h ↦ by omega
/-- `beamCover3Set` and `beamCover4Set` are not homeomorphic ($\pi_1$ ranks $4 \ne 5$). -/
theorem not_homeomorph_beamCover3_beamCover4 : IsEmpty (↥beamCover3Set ≃ₜ ↥beamCover4Set) := by
  refine ⟨fun e ↦ ?_⟩; obtain ⟨z₀⟩ := (inferInstance : PathConnectedSpace ↥beamCover3Set).nonempty
  have := fg_fundamentalGroup_beamCover3 z₀
  have := fg_fundamentalGroup_beamCover4 (e.toHomotopyEquiv z₀)
  have hr := Group.rank_congr (e.toHomotopyEquiv.fundamentalGroupMulEquiv z₀)
  rw [rank_fundamentalGroup_beamCover3 z₀, rank_fundamentalGroup_beamCover4] at hr; omega

private lemma no_map_over_beamBase (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) (hndvd : ¬ n ∣ m) :
    ¬ ∃ f : C(↥(beamCoverSet m), ↥(beamCoverSet n)), beamMap n ∘ f = beamMap m := by
  rintro ⟨f, hcomp⟩; have := NeZero.mk hm; have := NeZero.mk hn
  obtain ⟨z₀⟩ := (inferInstance : PathConnectedSpace ↥(beamCoverSet m)).nonempty
  have hw₀ : beamMap n (f z₀) = beamMap m z₀ := congrFun hcomp z₀
  have hle : (FundamentalGroup.mapOfEq ⟨beamMap m, continuous_beamMap m⟩ rfl).range ≤
      (FundamentalGroup.mapOfEq ⟨beamMap n, continuous_beamMap n⟩ hw₀).range := by
    rintro _ ⟨γ, rfl⟩; refine ⟨FundamentalGroup.map f z₀ γ, ?_⟩
    rw [← FundamentalGroup.mapOfEq_rfl f, FundamentalGroup.mapOfEq_comp]
    exact FundamentalGroup.mapOfEq_congr (ContinuousMap.ext fun z ↦ congrFun hcomp z) _ _ γ
  have hdvd := Subgroup.index_dvd_of_le hle
  rw [← (isCoveringMap_beamMap m hm).card_fiber_eq_index ⟨z₀, rfl⟩,
    ← (isCoveringMap_beamMap n hn).card_fiber_eq_index ⟨f z₀, hw₀⟩,
    natCard_fiber_beamMap m hm, natCard_fiber_beamMap n hn] at hdvd; exact hndvd hdvd
/-- No continuous map factors `beamMap3` through `beamMap4` ($4 \nmid 3$). -/
theorem no_map_over_beamBase_3_to_4 :
    ¬ ∃ f : C(↥beamCover3Set, ↥beamCover4Set), beamMap4 ∘ f = beamMap3 :=
  no_map_over_beamBase 3 4 (by decide) (by decide) (by decide)
/-- No continuous map factors `beamMap4` through `beamMap3` ($3 \nmid 4$). -/
theorem no_map_over_beamBase_4_to_3 :
    ¬ ∃ f : C(↥beamCover4Set, ↥beamCover3Set), beamMap3 ∘ f = beamMap4 :=
  no_map_over_beamBase 4 3 (by decide) (by decide) (by decide)

end CoveringRankAndObstruction

/-! ### 4. Green/blue beam sensors, lifting, full path actions, and pullback bisimulation -/
section BeamsAndBisimulation

/-- Single (green) beam cross-cut in `beamBaseSet` above the $5/2$ hole (`fig:Beam2`(a)). -/
def beamGreenSet : Set ℂ := {w : ℂ | w.re = (5 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ w.im}
/-- Double (blue) beam cross-cut in `beamBaseSet` to the left of $0$ (`fig:Beam2`(a)). -/
def beamBlueSet : Set ℂ := {w : ℂ | w.re ≤ (-1 : ℝ) ∧ w.im = 0}
theorem beamGreenSet_def :
    beamGreenSet = {w : ℂ | w.re = (5 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ w.im} := by rfl
theorem beamBlueSet_def : beamBlueSet = {w : ℂ | w.re ≤ (-1 : ℝ) ∧ w.im = 0} := by rfl
theorem disjoint_beamGreenSet_beamBlueSet : Disjoint beamGreenSet beamBlueSet :=
  Set.disjoint_left.2 fun _ ⟨hg, _⟩ ⟨hb, _⟩ ↦ by linarith
/-- Three-valued beam sensor on `beamBaseSet`: `0` = open, `1` = green, `2` = blue. -/
noncomputable def beamSensor (w : ↥beamBaseSet) : Fin 3 := by
  classical
  exact if w.1 ∈ beamGreenSet then 1 else if w.1 ∈ beamBlueSet then 2 else 0
@[simp] theorem beamSensor_of_mem_green {w : ↥beamBaseSet} (hg : w.1 ∈ beamGreenSet) :
    beamSensor w = 1 := by
  classical
  rw [beamSensor, ite_eq_left_iff.2 fun h ↦ (h hg).elim]
@[simp] theorem beamSensor_of_mem_blue {w : ↥beamBaseSet} (hb : w.1 ∈ beamBlueSet) :
    beamSensor w = 2 := by
  classical
  rw [beamSensor, ite_eq_right_iff.2 fun h ↦ (Set.disjoint_right.1
    disjoint_beamGreenSet_beamBlueSet hb h).elim, ite_eq_left_iff.2 fun h ↦ (h hb).elim]
@[simp] theorem beamSensor_of_not_mem {w : ↥beamBaseSet} (hg : w.1 ∉ beamGreenSet)
    (hb : w.1 ∉ beamBlueSet) : beamSensor w = 0 := by
  classical
  rw [beamSensor, ite_eq_right_iff.2 fun h ↦ (hg h).elim, ite_eq_right_iff.2 fun h ↦ (hb h).elim]
theorem measurable_beamSensor : Measurable beamSensor := by
  classical
  exact Measurable.ite (((isClosed_eq Complex.continuous_re continuous_const).inter
    (isClosed_Ici.preimage Complex.continuous_im)).measurableSet.preimage
      continuous_subtype_val.measurable) measurable_const (Measurable.ite
    (((isClosed_Iic.preimage Complex.continuous_re).inter (isClosed_eq Complex.continuous_im
      continuous_const)).measurableSet.preimage continuous_subtype_val.measurable)
    measurable_const measurable_const)
/-- Lifted beam sensor on `beamCover3Set` (3 green + 3 blue beams, `fig:Beam2`(b)). -/
noncomputable def beamSensor3 (z : ↥beamCover3Set) : Fin 3 := beamSensor (beamMap3 z)
@[simp] theorem beamSensor3_apply (z : ↥beamCover3Set) :
    beamSensor3 z = beamSensor (beamMap3 z) := by rfl
theorem measurable_beamSensor3 : Measurable beamSensor3 :=
  measurable_beamSensor.comp (continuous_beamMap 3).measurable
/-- Lifted beam sensor on `beamCover4Set` (4 green + 4 blue beams, `fig:Beam2`(c)). -/
noncomputable def beamSensor4 (z : ↥beamCover4Set) : Fin 3 := beamSensor (beamMap4 z)
@[simp] theorem beamSensor4_apply (z : ↥beamCover4Set) :
    beamSensor4 z = beamSensor (beamMap4 z) := by rfl
theorem measurable_beamSensor4 : Measurable beamSensor4 :=
  measurable_beamSensor.comp (continuous_beamMap 4).measurable

/-- Outer rational basepoint $w_* = (11/10)^{12} \in (3, 4] \subset \mathrm{beamBaseSet}$. -/
noncomputable def beamStarPt : ↥beamBaseSet :=
  ⟨(((11 / 10 : ℝ) ^ 12 : ℝ) : ℂ), mem_beamBase_ofReal (by norm_num) (by norm_num)
    (by rw [abs_of_nonneg (by norm_num)]; norm_num)⟩
private lemma beamCoverStarPt_mem {k n : ℕ} (hk : k * n = 12) :
    (((11 / 10 : ℝ) ^ k : ℝ) : ℂ) ∈ beamCoverSet n :=
  ⟨by norm_num, by rw [← Complex.ofReal_pow, ← pow_mul, hk]; exact beamStarPt.2⟩
/-- Outer rational basepoint $z_{3,*} = (11/10)^4$ in `beamCover3Set` with $z_{3,*}^3 = w_*$. -/
noncomputable def beamCover3StarPt : ↥beamCover3Set :=
  ⟨(((11 / 10 : ℝ) ^ 4 : ℝ) : ℂ), beamCoverStarPt_mem rfl⟩
/-- Outer rational basepoint $z_{4,*} = (11/10)^3$ in `beamCover4Set` with $z_{4,*}^4 = w_*$. -/
noncomputable def beamCover4StarPt : ↥beamCover4Set :=
  ⟨(((11 / 10 : ℝ) ^ 3 : ℝ) : ℂ), beamCoverStarPt_mem rfl⟩
@[simp] theorem beamMap3_starPt : beamMap3 beamCover3StarPt = beamStarPt := Subtype.ext (by
  change (((11 / 10 : ℝ) ^ 4 : ℝ) : ℂ) ^ 3 = (((11 / 10 : ℝ) ^ 12 : ℝ) : ℂ); push_cast; ring)
@[simp] theorem beamMap4_starPt : beamMap4 beamCover4StarPt = beamStarPt := Subtype.ext (by
  change (((11 / 10 : ℝ) ^ 3 : ℝ) : ℂ) ^ 4 = (((11 / 10 : ℝ) ^ 12 : ℝ) : ℂ); push_cast; ring)
private lemma beamPointed3 : IsPointedCoveringMap beamMap3 beamCover3StarPt beamStarPt :=
  IsPointedCoveringMap.mk isCoveringMap_beamMap3 beamMap3_starPt
private lemma beamPointed4 : IsPointedCoveringMap beamMap4 beamCover4StarPt beamStarPt :=
  IsPointedCoveringMap.mk isCoveringMap_beamMap4 beamMap4_starPt

/-- Canonical witness on the green beam: $5/2 + i/2$. -/
noncomputable def beamGreenPt : ↥beamBaseSet := ⟨(5 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I, by
  have : ‖(5 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I‖ ^ 2 = (13 / 2 : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; norm_num
  have := norm_nonneg ((5 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I)
  exact ⟨by nlinarith, by nlinarith, by
    rw [add_sub_cancel_left, norm_mul, norm_div, Complex.norm_I, mul_one]; norm_num⟩⟩
/-- Canonical witness on the blue beam: $-1$. -/
noncomputable def beamBluePt : ↥beamBaseSet := ⟨(-1 : ℂ), ⟨by simp, by norm_num, by
  rw [show (-1 : ℂ) - 5 / 2 = ((-7 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
  norm_num⟩⟩
private lemma beamSensor_beamGreenPt : beamSensor beamGreenPt = 1 :=
  beamSensor_of_mem_green ⟨by simp [beamGreenPt], by simp [beamGreenPt]⟩
private lemma beamSensor_beamBluePt : beamSensor beamBluePt = 2 :=
  beamSensor_of_mem_blue ⟨by simp [beamBluePt], by simp [beamBluePt]⟩
theorem natCard_beamGreen_preimage_3 :
    Nat.card {z : ↥beamCover3Set // beamMap3 z = beamGreenPt} = 3 ∧
      ∀ z : ↥beamCover3Set, beamMap3 z = beamGreenPt → beamSensor3 z = 1 :=
  ⟨natCard_fiber_beamMap3 _, fun _ hz ↦ by simp [hz, beamSensor_beamGreenPt]⟩
theorem natCard_beamBlue_preimage_3 :
    Nat.card {z : ↥beamCover3Set // beamMap3 z = beamBluePt} = 3 ∧
      ∀ z : ↥beamCover3Set, beamMap3 z = beamBluePt → beamSensor3 z = 2 :=
  ⟨natCard_fiber_beamMap3 _, fun _ hz ↦ by simp [hz, beamSensor_beamBluePt]⟩
theorem natCard_beamGreen_preimage_4 :
    Nat.card {z : ↥beamCover4Set // beamMap4 z = beamGreenPt} = 4 ∧
      ∀ z : ↥beamCover4Set, beamMap4 z = beamGreenPt → beamSensor4 z = 1 :=
  ⟨natCard_fiber_beamMap4 _, fun _ hz ↦ by simp [hz, beamSensor_beamGreenPt]⟩
theorem natCard_beamBlue_preimage_4 :
    Nat.card {z : ↥beamCover4Set // beamMap4 z = beamBluePt} = 4 ∧
      ∀ z : ↥beamCover4Set, beamMap4 z = beamBluePt → beamSensor4 z = 2 :=
  ⟨natCard_fiber_beamMap4 _, fun _ hz ↦ by simp [hz, beamSensor_beamBluePt]⟩

section InitializedLifting
variable {U : Type*} [MetricSpace U] [BoundedSpace U] [Nonempty U]
  (p : InitPathAction (MeasurableSignal U) ↥beamBaseSet beamStarPt)
/-- Base beam environment on `(beamBaseSet, beamStarPt)` for any initialized action `p`. -/
@[expose] noncomputable def beamBaseInitEnv : Environment.{0} (MeasurableSignal U) (Fin 3) :=
  ⟨↥beamBaseSet, beamStarPt, beamSensor, measurable_beamSensor, p⟩
/-- Canonical lift of `beamBaseInitEnv p` to `beamCover3Set` via `liftEnvironment`. -/
noncomputable def beamCover3InitEnv : Environment.{0} (MeasurableSignal U) (Fin 3) :=
  liftEnvironment (beamBaseInitEnv p) beamCover3StarPt beamMap3 beamPointed3
/-- Canonical lift of `beamBaseInitEnv p` to `beamCover4Set` via `liftEnvironment`. -/
noncomputable def beamCover4InitEnv : Environment.{0} (MeasurableSignal U) (Fin 3) :=
  liftEnvironment (beamBaseInitEnv p) beamCover4StarPt beamMap4 beamPointed4
/-- Corollary `cor:Lift` (`cor_lift_measurableSignal`) lifting any measurable-signal beam
environment on `beamBaseSet` to `beamCover3Set` and `beamCover4Set`. -/
theorem cor_lift_beamBase_covers : HistEquiv (beamBaseInitEnv p) (beamCover3InitEnv p) ∧
    HistEquiv (beamBaseInitEnv p) (beamCover4InitEnv p) ∧
    HistEquiv (beamCover3InitEnv p) (beamCover4InitEnv p) ∧
    IEquiv (beamCover3InitEnv p) (beamCover4InitEnv p) :=
  let h3 := liftEnvironment_histEquiv (beamBaseInitEnv p) beamCover3StarPt beamMap3 beamPointed3
  let h4 := liftEnvironment_histEquiv (beamBaseInitEnv p) beamCover4StarPt beamMap4 beamPointed4
  let h34 := histEquiv_trans (histEquiv_symm h3) h4; ⟨h3, h4, h34, (equivEquiv _ _).2 h34⟩
/-- Existential `cor_lift_measurableSignal` form for `(beamBaseSet, beamStarPt)` lifted to both
3-sheeted and 4-sheeted planar covers. -/
theorem exists_cor_lift_beamBase_3_and_4 :
    (∃ (h' : ↥beamCover3Set → Fin 3) (hh' : Measurable h')
        (p' : InitPathAction (MeasurableSignal U) ↥beamCover3Set beamCover3StarPt),
        HistEquiv (beamBaseInitEnv p) (Environment.ofStructure beamCover3StarPt ⟨h', hh', p'⟩)) ∧
      (∃ (h' : ↥beamCover4Set → Fin 3) (hh' : Measurable h')
        (p' : InitPathAction (MeasurableSignal U) ↥beamCover4Set beamCover4StarPt),
        HistEquiv (beamBaseInitEnv p) (Environment.ofStructure beamCover4StarPt ⟨h', hh', p'⟩)) :=
  ⟨cor_lift_measurableSignal (beamBaseInitEnv p) beamCover3StarPt beamMap3 beamPointed3,
    cor_lift_measurableSignal (beamBaseInitEnv p) beamCover4StarPt beamMap4 beamPointed4⟩
end InitializedLifting

private def beamSpeed (r : ℝ) : ℝ := max 0 (2 - r) + max 0 (r - 3)
private noncomputable def beamFlow (n : ℕ) (t : ℝ) (z : ℂ) : ℂ :=
  (Circle.exp ((t / (n : ℝ)) * beamSpeed ‖z ^ n‖) : ℂ) * z
private lemma norm_beamFlow (n : ℕ) (t : ℝ) (z : ℂ) : ‖beamFlow n t z‖ = ‖z‖ := by
  rw [beamFlow, norm_mul, Circle.norm_coe, one_mul]
private lemma beamFlow_pow (n : ℕ) (hn : n ≠ 0) (t : ℝ) (z : ℂ) :
    (beamFlow n t z) ^ n = beamFlow 1 t (z ^ n) := by
  rw [beamFlow, beamFlow, Nat.cast_one, div_one, pow_one, mul_pow, ← Circle.coe_pow,
    ← Circle.exp_nsmul, nsmul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn)]
private lemma beamFlow_one_mem {t : ℝ} {w : ℂ} (hw : w ∈ beamBaseSet) :
    beamFlow 1 t w ∈ beamBaseSet := by
  refine ⟨by simpa [norm_beamFlow] using hw.1, by simpa [norm_beamFlow] using hw.2.1, ?_⟩
  by_cases hmid : 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 3
  · have hsp : beamSpeed ‖w‖ = 0 := by
      simp [beamSpeed, max_eq_left (sub_nonpos.2 hmid.1), max_eq_left (sub_nonpos.2 hmid.2)]
    simpa [beamFlow, hsp] using hw.2.2
  · rcases not_and_or.1 hmid with hlt | hgt
    · have := norm_sub_norm_le (5 / 2 : ℂ) (beamFlow 1 t w)
      rw [norm_sub_rev, norm_five_halves, norm_beamFlow] at this; linarith [not_le.1 hlt]
    · have := norm_sub_norm_le (beamFlow 1 t w) (5 / 2 : ℂ)
      rw [norm_five_halves, norm_beamFlow] at this; linarith [not_le.1 hgt]

private noncomputable def mkBeamPathAction (n : ℕ) (S : Set ℂ)
    (hmem : ∀ t z, z ∈ S → beamFlow n t z ∈ S) :
    PathAction (MeasurableSignal TwoSignControl) ↥S :=
  PathAction.ofConcatLaw (fun u x ↦ ⟨beamFlow n (u.duration : ℝ) x.1, hmem _ _ x.2⟩)
    (Continuous.subtype_mk (by
      have := MeasurableSignal.continuous_duration (U := TwoSignControl)
      dsimp [beamFlow, beamSpeed]; fun_prop) _)
    (fun x ↦ Subtype.ext (by
      change beamFlow n ((ControlSpace.empty : MeasurableSignal TwoSignControl).duration : ℝ)
        x.1 = x.1
      rw [MeasurableSignal.controlSpace_empty_eq, MeasurableSignal.duration_empty,
        NNReal.coe_zero]; simp [beamFlow]))
    ((satisfiesConcatLaw_def _).2 fun u₀ u₁ x ↦ Subtype.ext (by
      have hnorm : ‖(beamFlow n (u₀.duration : ℝ) x.1) ^ n‖ = ‖x.1 ^ n‖ := by
        rw [norm_pow, norm_beamFlow, ← norm_pow]
      have h : beamFlow n (u₁.duration : ℝ) (beamFlow n (u₀.duration : ℝ) x.1) =
          (Circle.exp (((u₁.duration : ℝ) / (n : ℝ)) * beamSpeed ‖x.1 ^ n‖) : ℂ) *
            beamFlow n (u₀.duration : ℝ) x.1 := by rw [beamFlow, hnorm]
      change beamFlow n ((ClosedUnderAppend.append u₀ u₁).duration : ℝ) x.1 =
        beamFlow n (u₁.duration : ℝ) (beamFlow n (u₀.duration : ℝ) x.1)
      rw [MeasurableSignal.closedUnderAppend_append_eq, MeasurableSignal.duration_append,
        NNReal.coe_add, h, beamFlow, beamFlow, add_div, add_mul, Circle.exp_add, Circle.coe_mul,
        mul_assoc, mul_left_comm]))
private lemma mkBeamPathAction_val (n : ℕ) (S : Set ℂ)
    (hmem : ∀ t z, z ∈ S → beamFlow n t z ∈ S) (u : MeasurableSignal TwoSignControl) (x : ↥S) :
    (mkBeamPathAction n S hmem u x).1 = beamFlow n (u.duration : ℝ) x.1 :=
  congrArg Subtype.val (PathAction.ofConcatLaw_apply _ _ _ _ u x)

/-- Equivariant full `PathAction` on `beamBaseSet` driven by `TwoSignControl` signals. -/
noncomputable def beamBasePathAction :
    PathAction (MeasurableSignal TwoSignControl) ↥beamBaseSet :=
  mkBeamPathAction 1 beamBaseSet fun _ _ ↦ beamFlow_one_mem
private lemma beamCover_mem (n : ℕ) (hn : n ≠ 0) (t : ℝ) (z : ℂ) (hz : z ∈ beamCoverSet n) :
    beamFlow n t z ∈ beamCoverSet n :=
  mem_beamCoverSet_iff.2 ⟨mul_ne_zero (Circle.coe_ne_zero _) (mem_beamCoverSet_iff.1 hz).1,
    by rw [beamFlow_pow n hn]; exact beamFlow_one_mem (mem_beamCoverSet_iff.1 hz).2⟩
/-- Equivariant full `PathAction` on `beamCoverSet n` lifting `beamBasePathAction`. -/
noncomputable def beamCoverPathAction (n : ℕ) (hn : n ≠ 0) :
    PathAction (MeasurableSignal TwoSignControl) ↥(beamCoverSet n) :=
  mkBeamPathAction n (beamCoverSet n) (beamCover_mem n hn)
theorem beamMap_beamCoverPathAction (n : ℕ) (hn : n ≠ 0) (u : MeasurableSignal TwoSignControl)
    (z : ↥(beamCoverSet n)) :
    beamMap n (beamCoverPathAction n hn u z) = beamBasePathAction u (beamMap n z) :=
  Subtype.ext (by
    change (mkBeamPathAction n _ _ u z).1 ^ n = (mkBeamPathAction 1 _ _ u (beamMap n z)).1
    rw [mkBeamPathAction_val, mkBeamPathAction_val, beamMap_apply, beamFlow_pow n hn])

/-- Full beam-sensing environment on `beamBaseSet` (`fig:Beam2`(a)). -/
@[expose] noncomputable def beamBaseFullEnv :
    FullEnvironment.{0} (MeasurableSignal TwoSignControl) (Fin 3) :=
  ⟨↥beamBaseSet, beamStarPt, beamSensor, measurable_beamSensor, beamBasePathAction⟩
/-- Full 3-sheeted beam-sensing environment on `beamCover3Set` (`fig:Beam2`(b)). -/
@[expose] noncomputable def beamCover3FullEnv :
    FullEnvironment.{0} (MeasurableSignal TwoSignControl) (Fin 3) :=
  ⟨↥beamCover3Set, beamCover3StarPt, beamSensor3, measurable_beamSensor3,
    beamCoverPathAction 3 (by decide)⟩
/-- Full 4-sheeted beam-sensing environment on `beamCover4Set` (`fig:Beam2`(c)). -/
@[expose] noncomputable def beamCover4FullEnv :
    FullEnvironment.{0} (MeasurableSignal TwoSignControl) (Fin 3) :=
  ⟨↥beamCover4Set, beamCover4StarPt, beamSensor4, measurable_beamSensor4,
    beamCoverPathAction 4 (by decide)⟩
/-- Equivariant full-environment homomorphism from `beamCover3FullEnv` to `beamBaseFullEnv`. -/
noncomputable def beamCover3_fullHomomorphism :
    FullEnvHomomorphism beamCover3FullEnv beamBaseFullEnv :=
  ⟨beamMap3, continuous_beamMap 3, beamMap3_starPt, beamMap_beamCoverPathAction 3 (by decide),
    fun _ ↦ rfl⟩
/-- Equivariant full-environment homomorphism from `beamCover4FullEnv` to `beamBaseFullEnv`. -/
noncomputable def beamCover4_fullHomomorphism :
    FullEnvHomomorphism beamCover4FullEnv beamBaseFullEnv :=
  ⟨beamMap4, continuous_beamMap 4, beamMap4_starPt, beamMap_beamCoverPathAction 4 (by decide),
    fun _ ↦ rfl⟩

/-- `beamCover3FullEnv` and `beamCover4FullEnv` are historically equivalent via their common
quotient `beamBaseFullEnv` (`thm:CoveringEquiv`(B), `ex:Beams2`). -/
theorem beamCover3_beamCover4_histEquiv_quotient :
    HistEquiv beamCover3FullEnv.toEnvironment beamCover4FullEnv.toEnvironment :=
  histEquiv_of_common_quotient beamPointed3 beamPointed4 (funext fun u ↦ by
    dsimp [Function.comp]
    rw [FullEnvironment.toEnvironment_p_apply, FullEnvironment.toEnvironment_p_apply]
    exact (beamMap_beamCoverPathAction 3 (by decide) u beamCover3StarPt).trans
      ((congrArg (beamBasePathAction u) (beamMap3_starPt.trans beamMap4_starPt.symm)).trans
        (beamMap_beamCoverPathAction 4 (by decide) u beamCover4StarPt).symm))
    measurable_beamSensor rfl rfl
/-- `beamCover3FullEnv` and `beamCover4FullEnv` are $\mathcal{I}$-equivalent via their common
quotient `beamBaseFullEnv` (`ex:Beams2`). -/
theorem beamCover3_beamCover4_iEquiv_quotient :
    IEquiv beamCover3FullEnv.toEnvironment beamCover4FullEnv.toEnvironment :=
  (equivEquiv _ _).2 beamCover3_beamCover4_histEquiv_quotient

/-- Many-to-many fiber pullback relation $z^3 = w^4$ (`ex:Beams2`, `thm:Bisimulation`). -/
def beamPullbackRel (z : ↥beamCover3Set) (w : ↥beamCover4Set) : Prop := z.1 ^ 3 = w.1 ^ 4
theorem beamPullbackRel_def (z : ↥beamCover3Set) (w : ↥beamCover4Set) :
    beamPullbackRel z w ↔ z.1 ^ 3 = w.1 ^ 4 := by rfl
/-- Explicit many-to-many bisimulation witnessing equivalence between `beamCover3FullEnv` and
`beamCover4FullEnv` despite non-existence of any covering map between them (`ex:Beams2`). -/
theorem isBisimulation_beamPullback :
    IsBisimulation beamCover3FullEnv beamCover4FullEnv beamPullbackRel := by
  refine (isBisimulation_def beamCover3FullEnv beamCover4FullEnv beamPullbackRel).2
    ⟨(congrArg Subtype.val beamMap3_starPt).trans (congrArg Subtype.val beamMap4_starPt).symm,
      fun z w hzw ↦ ⟨congrArg beamSensor (Subtype.ext hzw), fun u ↦ ?_⟩⟩
  have h3 := congrArg Subtype.val (beamMap_beamCoverPathAction 3 (by decide) u z)
  have h4 := congrArg Subtype.val (beamMap_beamCoverPathAction 4 (by decide) u w)
  change (beamCover3FullEnv.p u z).1 ^ 3 = (beamBasePathAction u (beamMap3 z)).1 at h3
  change (beamCover4FullEnv.p u w).1 ^ 4 = (beamBasePathAction u (beamMap4 w)).1 at h4
  change (beamCover3FullEnv.p u z).1 ^ 3 = (beamCover4FullEnv.p u w).1 ^ 4
  rw [h3, h4, show beamMap3 z = beamMap4 w from Subtype.ext hzw]
/-- Historical equivalence between `beamCover3FullEnv` and `beamCover4FullEnv` via
`beamPullbackRel` (`thm:Bisimulation`). -/
theorem beamCover3_beamCover4_histEquiv_bisimulation :
    HistEquiv beamCover3FullEnv.toEnvironment beamCover4FullEnv.toEnvironment :=
  (histEquiv_iff_exists_bisimulation beamCover3FullEnv beamCover4FullEnv).2
    ⟨beamPullbackRel, isBisimulation_beamPullback⟩
/-- $\mathcal{I}$-equivalence between `beamCover3FullEnv` and `beamCover4FullEnv` via
`beamPullbackRel` (`thm:Bisimulation`). -/
theorem beamCover3_beamCover4_iEquiv_bisimulation :
    IEquiv beamCover3FullEnv.toEnvironment beamCover4FullEnv.toEnvironment :=
  (iEquiv_iff_exists_bisimulation beamCover3FullEnv beamCover4FullEnv).2
    ⟨beamPullbackRel, isBisimulation_beamPullback⟩

private lemma beamStar_speed_pos : 0 < beamSpeed ((11 / 10 : ℝ) ^ 12) := by
  have hr : (3 : ℝ) < (11 / 10 : ℝ) ^ 12 := by norm_num
  rw [beamSpeed, max_eq_left (by linarith), zero_add, max_eq_right (by linarith)]; linarith
private noncomputable def beamStarCtrl (x : ℝ) : MeasurableSignal TwoSignControl :=
  MeasurableSignal.const ⟨1, Or.inr rfl⟩ (Real.toNNReal (x / beamSpeed ((11 / 10 : ℝ) ^ 12)))
private lemma beamCoverStarPt_norm {k n : ℕ} (hk : k * n = 12) :
    ‖((((11 / 10 : ℝ) ^ k : ℝ) : ℂ) ^ n)‖ = (11 / 10 : ℝ) ^ 12 := by
  rw [← Complex.ofReal_pow, ← pow_mul, hk, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
private lemma mkBeamPathAction_beamStarCtrl (n : ℕ) (hn : n ≠ 0) (S : Set ℂ)
    (hmem : ∀ t z, z ∈ S → beamFlow n t z ∈ S) {z : ↥S} (hzn : ‖z.1 ^ n‖ = (11 / 10 : ℝ) ^ 12)
    {x : ℝ} (hx : 0 ≤ x) :
    (mkBeamPathAction n S hmem (beamStarCtrl x) z).1 = (Circle.exp (x / n) : ℂ) * z.1 := by
  let sp := beamSpeed ((11 / 10 : ℝ) ^ 12); have hsp : 0 < sp := beamStar_speed_pos
  have hmul : x / sp / (n : ℝ) * sp = x / (n : ℝ) := by field_simp [hsp.ne']
  rw [beamStarCtrl, mkBeamPathAction_val, MeasurableSignal.duration_const, beamFlow, hzn,
    Real.coe_toNNReal _ (div_nonneg hx hsp.le)]
  change (Circle.exp (x / sp / (n : ℝ) * sp) : ℂ) * z.1 = _; rw [hmul]

private lemma beamCover_no_hom {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) [NeZero m] [NeZero n]
    {zm : ↥(beamCoverSet m)} {zn : ↥(beamCoverSet n)}
    (hzm : ‖zm.1 ^ m‖ = (11 / 10 : ℝ) ^ 12) (hzn : ‖zn.1 ^ n‖ = (11 / 10 : ℝ) ^ 12)
    (hcos : Real.cos ((m : ℝ) * (2 * Real.pi) / (n : ℝ)) ≠ 1)
    {hm_sen : Measurable fun z : ↥(beamCoverSet m) ↦ beamSensor (beamMap m z)}
    {hn_sen : Measurable fun z : ↥(beamCoverSet n) ↦ beamSensor (beamMap n z)}
    (f : EnvHomomorphism
      (FullEnvironment.mk ↥(beamCoverSet m) zm _ hm_sen (beamCoverPathAction m hm)).toEnvironment
      (FullEnvironment.mk ↥(beamCoverSet n) zn _ hn_sen
        (beamCoverPathAction n hn)).toEnvironment) : False := by
  let x : ℝ := (m : ℝ) * (2 * Real.pi); have hx : 0 ≤ x := by positivity
  have hm_eq : beamCoverPathAction m hm (beamStarCtrl x) zm = zm := Subtype.ext <| by
    rw [beamCoverPathAction, mkBeamPathAction_beamStarCtrl m hm _ (beamCover_mem m hm) hzm hx,
      show x / (m : ℝ) = 2 * Real.pi by dsimp [x]; field_simp [Nat.cast_ne_zero.2 hm],
      Circle.exp_two_pi, Circle.coe_one, one_mul]
  have hn_eq : beamCoverPathAction n hn (beamStarCtrl x) zn = zn := by
    have ha := f.map_act (beamStarCtrl x)
    rw [FullEnvironment.toEnvironment_p_apply, FullEnvironment.toEnvironment_p_apply] at ha
    change f (beamCoverPathAction m hm (beamStarCtrl x) zm) =
      beamCoverPathAction n hn (beamStarCtrl x) zn at ha
    have hi : f zm = zn := f.map_init; rw [hm_eq, hi] at ha; exact ha.symm
  have hact : zn.1 = (Circle.exp (x / n) : ℂ) * zn.1 := (congrArg Subtype.val hn_eq).symm.trans
    (mkBeamPathAction_beamStarCtrl n hn _ (beamCover_mem n hn) hzn hx)
  have hre := congrArg Complex.re (mul_right_cancel₀ zn.2.1 (hact.symm.trans (one_mul _).symm))
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre; exact hcos hre

/-- No `EnvHomomorphism` from `beamCover3FullEnv.toEnvironment` to
`beamCover4FullEnv.toEnvironment` (`ex:Beams2`). -/
theorem no_envHomomorphism_beamCover3_beamCover4 : IsEmpty
    (EnvHomomorphism beamCover3FullEnv.toEnvironment beamCover4FullEnv.toEnvironment) :=
  ⟨fun f ↦ beamCover_no_hom (by decide) (by decide) (beamCoverStarPt_norm rfl)
    (beamCoverStarPt_norm rfl) (by
      rw [show ((3 : ℕ) : ℝ) * (2 * Real.pi) / ((4 : ℕ) : ℝ) = 2 * Real.pi - Real.pi / 2 by
        norm_num; ring, Real.cos_two_pi_sub, Real.cos_pi_div_two]; norm_num) f⟩
/-- No `EnvHomomorphism` from `beamCover4FullEnv.toEnvironment` to
`beamCover3FullEnv.toEnvironment` (`ex:Beams2`). -/
theorem no_envHomomorphism_beamCover4_beamCover3 : IsEmpty
    (EnvHomomorphism beamCover4FullEnv.toEnvironment beamCover3FullEnv.toEnvironment) :=
  ⟨fun f ↦ beamCover_no_hom (by decide) (by decide) (beamCoverStarPt_norm rfl)
    (beamCoverStarPt_norm rfl) (fun h ↦ by
      rw [show ((4 : ℕ) : ℝ) * (2 * Real.pi) / ((3 : ℕ) : ℝ) = 2 * Real.pi / 3 + 2 * Real.pi by
        norm_num; ring, Real.cos_add_two_pi] at h
      have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by positivity : (0 : ℝ) < 2 * Real.pi / 3)
      linarith [Real.cos_zero]) f⟩
/-- No `FullEnvHomomorphism` from `beamCover3FullEnv` to `beamCover4FullEnv`. -/
theorem no_fullEnvHomomorphism_beamCover3_beamCover4 :
    IsEmpty (FullEnvHomomorphism beamCover3FullEnv beamCover4FullEnv) :=
  ⟨fun f ↦ no_envHomomorphism_beamCover3_beamCover4.false f.toEnvHomomorphism⟩
/-- No `FullEnvHomomorphism` from `beamCover4FullEnv` to `beamCover3FullEnv`. -/
theorem no_fullEnvHomomorphism_beamCover4_beamCover3 :
    IsEmpty (FullEnvHomomorphism beamCover4FullEnv beamCover3FullEnv) :=
  ⟨fun f ↦ no_envHomomorphism_beamCover4_beamCover3.false f.toEnvHomomorphism⟩

private lemma exists_controls_realizing_all_beamSensors_base :
    ∃ u₀ u₁ u₂ : MeasurableSignal TwoSignControl,
      beamBaseFullEnv.h (beamBaseFullEnv.p u₀ beamBaseFullEnv.x₀) = 0 ∧
      beamBaseFullEnv.h (beamBaseFullEnv.p u₁ beamBaseFullEnv.x₀) = 1 ∧
      beamBaseFullEnv.h (beamBaseFullEnv.p u₂ beamBaseFullEnv.x₀) = 2 := by
  let r : ℝ := (11 / 10 : ℝ) ^ 12; have hr3 : 3 < r := by norm_num [r]
  have hact {x : ℝ} (hx : 0 ≤ x) :
      (beamBasePathAction (beamStarCtrl x) beamStarPt).1 = (Circle.exp x : ℂ) * (r : ℂ) := by
    have hzn : ‖beamStarPt.1 ^ 1‖ = (11 / 10 : ℝ) ^ 12 := by
      change ‖(((11 / 10 : ℝ) ^ 12 : ℝ) : ℂ) ^ 1‖ = _; exact beamCoverStarPt_norm (n := 1) rfl
    exact (mkBeamPathAction_beamStarCtrl 1 one_ne_zero beamBaseSet _ hzn hx).trans
      (by change (Circle.exp (x / ((1 : ℕ) : ℝ)) : ℂ) * (r : ℂ) = _; simp)
  let θ₁ := Real.arccos ((5 / 2 : ℝ) / r); have hθ := Real.arccos_nonneg ((5 / 2 : ℝ) / r)
  refine ⟨MeasurableSignal.empty, beamStarCtrl θ₁, beamStarCtrl Real.pi, ?_, ?_, ?_⟩
  · change beamSensor (beamBasePathAction MeasurableSignal.empty beamStarPt) = 0
    rw [← MeasurableSignal.controlSpace_empty_eq, PathAction.apply_empty]
    have : beamStarPt.1.re = r := Complex.ofReal_re _
    exact beamSensor_of_not_mem (fun h ↦ by linarith [h.1]) (fun h ↦ by linarith [h.1])
  · change beamSensor (beamBasePathAction (beamStarCtrl θ₁) beamStarPt) = 1
    have hcos : Real.cos θ₁ = (5 / 2 : ℝ) / r := Real.cos_arccos
      (le_trans (by norm_num) (div_nonneg (by norm_num) (by linarith)))
      ((div_le_one (by linarith)).2 (by linarith))
    have hsin : 0 ≤ Real.sin θ₁ := Real.sin_nonneg_of_mem_Icc ⟨hθ, Real.arccos_le_pi _⟩
    have hsq : (r * Real.sin θ₁) ^ 2 = r ^ 2 - (5 / 2 : ℝ) ^ 2 := by
      rw [mul_pow, show Real.sin θ₁ ^ 2 = 1 - Real.cos θ₁ ^ 2 by
        linarith [Real.sin_sq_add_cos_sq θ₁], hcos]; field_simp
    have hge : (1 / 2 : ℝ) ≤ r * Real.sin θ₁ := by nlinarith
    exact beamSensor_of_mem_green ⟨by rw [hact hθ, Circle.coe_exp, Complex.re_mul_ofReal,
      Complex.exp_ofReal_mul_I_re, hcos, div_mul_cancel₀ _ (by linarith)], by rw [hact hθ,
      Circle.coe_exp, Complex.im_mul_ofReal, Complex.exp_ofReal_mul_I_im, mul_comm]; exact hge⟩
  · change beamSensor (beamBasePathAction (beamStarCtrl Real.pi) beamStarPt) = 2
    have hblue : (beamBasePathAction (beamStarCtrl Real.pi) beamStarPt).1 = (-r : ℂ) := by
      rw [hact Real.pi_pos.le, Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_mul]
    exact beamSensor_of_mem_blue ⟨by rw [hblue]; simp; linarith, by rw [hblue]; simp⟩
/-- Non-vacuity witness: all three sensor labels (`0`, `1` green, `2` blue) are dynamically
realized in both `beamCover3FullEnv` and `beamCover4FullEnv`. -/
theorem exists_beamCover3_and_beamCover4_all_sensors :
    ∃ u₀ u₁ u₂ : MeasurableSignal TwoSignControl,
      beamCover3FullEnv.h (beamCover3FullEnv.p u₀ beamCover3FullEnv.x₀) = 0 ∧
      beamCover3FullEnv.h (beamCover3FullEnv.p u₁ beamCover3FullEnv.x₀) = 1 ∧
      beamCover3FullEnv.h (beamCover3FullEnv.p u₂ beamCover3FullEnv.x₀) = 2 ∧
      beamCover4FullEnv.h (beamCover4FullEnv.p u₀ beamCover4FullEnv.x₀) = 0 ∧
      beamCover4FullEnv.h (beamCover4FullEnv.p u₁ beamCover4FullEnv.x₀) = 1 ∧
      beamCover4FullEnv.h (beamCover4FullEnv.p u₂ beamCover4FullEnv.x₀) = 2 := by
  obtain ⟨u₀, u₁, u₂, h0, h1, h2⟩ := exists_controls_realizing_all_beamSensors_base
  have hl {E' : FullEnvironment.{0} (MeasurableSignal TwoSignControl) (Fin 3)}
      (f : FullEnvHomomorphism E' beamBaseFullEnv) {u k}
      (hk : beamBaseFullEnv.h (beamBaseFullEnv.p u beamBaseFullEnv.x₀) = k) :
      E'.h (E'.p u E'.x₀) = k := by rw [f.map_sensor, f.map_act, f.map_init, hk]
  exact ⟨u₀, u₁, u₂, hl beamCover3_fullHomomorphism h0, hl beamCover3_fullHomomorphism h1,
    hl beamCover3_fullHomomorphism h2, hl beamCover4_fullHomomorphism h0,
    hl beamCover4_fullHomomorphism h1, hl beamCover4_fullHomomorphism h2⟩

end BeamsAndBisimulation
end Papers.arxiv_2402_18323
