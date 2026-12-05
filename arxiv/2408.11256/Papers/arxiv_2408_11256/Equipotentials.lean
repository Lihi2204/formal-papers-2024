module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Broderius, Alastair Fletcher, "An
   analogue of Green's Functions for Quasiregular Maps", arXiv:2408.11256v1,
   https://arxiv.org/abs/2408.11256v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11256.GreenFunction
public import TauCeti.Topology.JordanCurve.Basic

import PaperLib.Topology.JordanCurve.Enclosure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Compactification.OnePoint.Sphere
import TauCeti.Topology.Frontier

/-!
# Equipotential Curves and Superlevel Sets for $G_{K,\theta,c}$

Formalization of Definition 4.1 (`\label{def:equip}`) and Lemmas 4.2–4.4
(`\label{lem:euconj}`, `\label{lem:eubdry}`, `\label{lem:euprops}`) of Broderius and Fletcher,
*An analogue of Green's functions for quasiregular maps* (`arXiv:2408.11256`), under standard
Lean axioms.

## Main declarations

- `equipotentialSet` & `superlevelSet`: Definition 4.1 (`\label{def:equip}`),
  $E_{K,\theta,c}(t) = \{z \in \mathbb{C} : G_{K,\theta,c}(z) = t\}$ and
  $U_{K,\theta,c}(t) = \{z \in \mathbb{C} : G_{K,\theta,c}(z) > t\}$.
- `image_iterate_equipotentialSet`, `image_iterate_superlevelSet`,
  `preimage_iterate_equipotentialSet`, `preimage_iterate_superlevelSet`:
  Lemma 4.2 (`\label{lem:euconj}`).
- `frontier_superlevelSet_eq`: Lemma 4.3 (`\label{lem:eubdry}`), $E(t) = \partial U(t)$.
- `isJordanCurve_frontier_escapingSet_zero`, `exists_isJordanCurve_equipotentialSet`,
  `isOpen_superlevelSet`, `exists_radius_subset_superlevelSet`, `superlevelSet_mem_cobounded`,
  `isConnected_superlevelSet`, `closure_superlevelSet_subset`,
  `equipotentialSet_subset_superlevelSet`, `disjoint_equipotentialSet_closure_superlevelSet`,
  `connectedComponentIn_equipotentialSet_subset_bounded_component_compl`,
  `equipotentialSet_component_subset_bounded_component_compl`:
  Lemma 4.4 (`\label{lem:euprops}` (a)–(c); the general finite-closed-curve component
  decomposition for arbitrary $t > 0$ in part (b) is completed in
  `Papers.«arxiv-2408.11256».EquipotentialCurves`).
-/

public section

namespace Papers.arxiv_2408_11256

open Set Filter Topology Metric TauCeti

/-! ### 1. Equipotentials $E(t)$ and Superlevel Sets $U(t)$ (Definition 4.1 & Lemmas 4.2–4.3) -/

/-- **Definition 4.1 (part 1)** (`\label{def:equip}`): Equipotential level set
$E_{K,\theta,c}(t) = \{z \in \mathbb{C} : G_{K,\theta,c}(z) = t\}$. -/
@[expose] noncomputable def equipotentialSet (K θ : ℝ) (c : ℂ) (t : ℝ) : Set ℂ :=
  {z : ℂ | qrGreen K θ c z = t}

lemma equipotentialSet_def (K θ : ℝ) (c : ℂ) (t : ℝ) :
    equipotentialSet K θ c t = {z : ℂ | qrGreen K θ c z = t} := rfl

@[simp] lemma mem_equipotentialSet_iff {K θ : ℝ} {c : ℂ} {t : ℝ} {z : ℂ} :
    z ∈ equipotentialSet K θ c t ↔ qrGreen K θ c z = t := Iff.rfl

/-- **Definition 4.1 (part 2)** (`\label{def:equip}`): Superlevel set
$U_{K,\theta,c}(t) = \{z \in \mathbb{C} : G_{K,\theta,c}(z) > t\}$. -/
@[expose] noncomputable def superlevelSet (K θ : ℝ) (c : ℂ) (t : ℝ) : Set ℂ :=
  {z : ℂ | t < qrGreen K θ c z}

lemma superlevelSet_def (K θ : ℝ) (c : ℂ) (t : ℝ) :
    superlevelSet K θ c t = {z : ℂ | t < qrGreen K θ c z} := rfl

@[simp] lemma mem_superlevelSet_iff {K θ : ℝ} {c : ℂ} {t : ℝ} {z : ℂ} :
    z ∈ superlevelSet K θ c t ↔ t < qrGreen K θ c z := Iff.rfl

private theorem qrGreen_iterate_qrQuad {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) (n : ℕ) (z : ℂ) :
    qrGreen K θ c ((qrQuad K θ c)^[n] z) = (2 : ℝ) ^ n * qrGreen K θ c z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', qrGreen_qrQuad hK θ c, ih, pow_succ']
    ring

private theorem surjective_iterate_qrQuad {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) (n : ℕ) :
    Function.Surjective ((qrQuad K θ c)^[n]) := by
  induction n with
  | zero => exact Function.surjective_id
  | succ n ih =>
    rw [Function.iterate_succ']
    have hsurj : Function.Surjective (qrQuad K θ c) := by
      intro w
      obtain ⟨u, hu⟩ := IsAlgClosed.isSquare (w - c)
      refine ⟨(stretchHomeomorph (zero_lt_one.trans hK) θ).symm u, ?_⟩
      rw [qrQuad_apply, quadPoly_apply, stretchHomeomorph_symm_apply,
        stretchMap_stretchMap_inv (zero_lt_one.trans hK).ne', sq, ← hu, sub_add_cancel]
    exact hsurj.comp ih

theorem isOpenMap_iterate_qrQuad {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) (n : ℕ) :
    IsOpenMap ((qrQuad K θ c)^[n]) := by
  induction n with
  | zero => exact IsOpenMap.id
  | succ n ih =>
    rw [Function.iterate_succ']
    have hsq : IsOpenMap (fun z : ℂ ↦ z ^ 2) := by
      rw [isOpenMap_iff_nhds_le]; intro z
      by_cases hz : z = 0
      · subst hz; rw [zero_pow (by norm_num)]; intro U hU
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
          (show (fun z : ℂ ↦ z ^ 2) ⁻¹' U ∈ 𝓝 0 from hU)
        refine Metric.mem_nhds_iff.mpr ⟨ε ^ 2, sq_pos_of_pos hε, fun w hw ↦ ?_⟩
        obtain ⟨u, hu⟩ := IsAlgClosed.isSquare w
        rw [hu, ← sq, Metric.mem_ball, dist_zero_right, norm_pow] at hw
        have hu' : ‖u‖ < ε := lt_of_pow_lt_pow_left₀ 2 hε.le hw
        rw [hu, ← sq]; exact hball (by simpa [Metric.mem_ball, dist_zero_right] using hu')
      · have hderiv : HasStrictDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by
          simpa using hasStrictDerivAt_pow 2 z
        exact (hderiv.map_nhds_eq (mul_ne_zero (by norm_num) hz)).ge
    have hopen : IsOpenMap (qrQuad K θ c) :=
      ((Homeomorph.addRight c).isOpenMap.comp hsq).comp
        (stretchHomeomorph (zero_lt_one.trans hK) θ).isOpenMap
    exact hopen.comp ih

theorem preimage_iterate_equipotentialSet {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) (n : ℕ) (t : ℝ) :
    ((qrQuad K θ c)^[n]) ⁻¹' equipotentialSet K θ c ((2 : ℝ) ^ n * t) =
      equipotentialSet K θ c t := by
  ext z
  simp only [mem_preimage, mem_equipotentialSet_iff, qrGreen_iterate_qrQuad hK θ c]
  exact mul_right_inj' (by positivity)

theorem preimage_iterate_superlevelSet {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) (n : ℕ) (t : ℝ) :
    ((qrQuad K θ c)^[n]) ⁻¹' superlevelSet K θ c ((2 : ℝ) ^ n * t) =
      superlevelSet K θ c t := by
  ext z
  simp only [mem_preimage, mem_superlevelSet_iff, qrGreen_iterate_qrQuad hK θ c]
  exact mul_lt_mul_iff_of_pos_left (by positivity)

/-- **Lemma 4.2 (part 1)** (`\label{lem:euconj}`):
$E(2^n t) = H_{K,\theta,c}^n(E(t))$. -/
theorem image_iterate_equipotentialSet {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) (n : ℕ) (t : ℝ) :
    (qrQuad K θ c)^[n] '' equipotentialSet K θ c t =
      equipotentialSet K θ c ((2 : ℝ) ^ n * t) := by
  rw [← preimage_iterate_equipotentialSet hK θ c n t]
  exact Set.image_preimage_eq _ (surjective_iterate_qrQuad hK θ c n)

/-- **Lemma 4.2 (part 2)** (`\label{lem:euconj}`):
$U(2^n t) = H_{K,\theta,c}^n(U(t))$. -/
theorem image_iterate_superlevelSet {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) (n : ℕ) (t : ℝ) :
    (qrQuad K θ c)^[n] '' superlevelSet K θ c t =
      superlevelSet K θ c ((2 : ℝ) ^ n * t) := by
  rw [← preimage_iterate_superlevelSet hK θ c n t]
  exact Set.image_preimage_eq _ (surjective_iterate_qrQuad hK θ c n)

theorem isOpen_superlevelSet {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) (t : ℝ) :
    IsOpen (superlevelSet K θ c t) :=
  (isOpen_lt continuous_const (continuous_qrGreen hK θ c))

theorem isClosed_equipotentialSet {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) (t : ℝ) :
    IsClosed (equipotentialSet K θ c t) :=
  isClosed_eq (continuous_qrGreen hK θ c) continuous_const

/-- **Lemma 4.3** (`\label{lem:eubdry}`): For any $t > 0$, $E(t) = \partial U(t)$. -/
theorem frontier_superlevelSet_eq {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) {t : ℝ} (ht : 0 < t) :
    frontier (superlevelSet K θ c t) = equipotentialSet K θ c t := by
  apply Subset.antisymm
  · intro z hz
    rw [frontier, (isOpen_superlevelSet hK θ c t).interior_eq, Set.mem_sdiff] at hz
    have hle : qrGreen K θ c z ≤ t := by
      by_contra hgt; push Not at hgt; exact hz.2 hgt
    have hge : t ≤ qrGreen K θ c z :=
      (isClosed_le continuous_const (continuous_qrGreen hK θ c)).closure_subset_iff.mpr
        (fun _ hw ↦ le_of_lt hw) hz.1
    exact le_antisymm hle hge
  · intro z hz
    rw [frontier, (isOpen_superlevelSet hK θ c t).interior_eq, Set.mem_sdiff]
    refine ⟨?_, fun h ↦ by
      change t < qrGreen K θ c z at h; change qrGreen K θ c z = t at hz; linarith⟩
    rw [_root_.mem_closure_iff]
    intro V hV hzV
    have hz_esc : z ∈ escapingSet (qrQuad K θ c) :=
      (qrGreen_pos_iff hK θ c z).mp (hz ▸ ht)
    obtain ⟨n, hn⟩ := (mem_escapingSet_iff_exists_iterate_mem_bottcherDomain hK θ c z).mp hz_esc
    let U₀ : Set ℂ := V ∩ ((qrQuad K θ c)^[n]) ⁻¹' bottcherDomain K c
    have hU₀_open : IsOpen U₀ :=
      hV.inter ((isOpen_bottcherDomain K c).preimage ((continuous_qrQuad K θ c).iterate n))
    have hz_U₀ : z ∈ U₀ := ⟨hzV, hn⟩
    let w₀ : ℂ := bottcherCoord K θ c ((qrQuad K θ c)^[n] z)
    have hw₀_ne : w₀ ≠ 0 := by
      intro h0
      have htau0 : radialScale K θ c ((qrQuad K θ c)^[n] z) = 0 := by
        simp [radialScale_def, w₀, h0, radialScaleZero_zero]
      linarith [one_lt_radialScale_of_mem_bottcherDomain hK θ c hn]
    have hopen_img : IsOpen (bottcherCoord K θ c '' ((qrQuad K θ c)^[n] '' U₀)) := by
      obtain ⟨_, _, hqc⟩ := isQuasiconformalHomeomorphOn_bottcherCoord hK θ c
      obtain ⟨e, he⟩ := hqc.2.1
      have hsub : (qrQuad K θ c)^[n] '' U₀ ⊆ bottcherDomain K c := by
        rintro _ ⟨u, hu, rfl⟩; exact hu.2
      have himg_eq : bottcherCoord K θ c '' ((qrQuad K θ c)^[n] '' U₀) =
          Subtype.val '' (e '' {x : bottcherDomain K c | x.1 ∈ (qrQuad K θ c)^[n] '' U₀}) := by
        ext y; constructor
        · rintro ⟨u, hu, rfl⟩
          exact ⟨⟨bottcherCoord K θ c u, (he ⟨u, hsub hu⟩) ▸ (e ⟨u, hsub hu⟩).2⟩,
            ⟨⟨u, hsub hu⟩, hu, Subtype.ext (he ⟨u, hsub hu⟩)⟩, rfl⟩
        · rintro ⟨_, ⟨⟨u, huW⟩, hu, rfl⟩, rfl⟩
          exact ⟨u, hu, (he ⟨u, huW⟩).symm⟩
      rw [himg_eq]
      exact (isOpen_bottcherImage hK θ c).isOpenMap_subtype_val _
        (e.isOpenMap _ (isOpen_induced (isOpenMap_iterate_qrQuad hK θ c n U₀ hU₀_open)))
    have hw₀_mem : w₀ ∈ bottcherCoord K θ c '' ((qrQuad K θ c)^[n] '' U₀) :=
      ⟨(qrQuad K θ c)^[n] z, ⟨z, hz_U₀, rfl⟩, rfl⟩
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen_img w₀ hw₀_mem
    let s : ℝ := 1 + δ / (2 * ‖w₀‖)
    have hs_gt : 1 < s := by
      have : 0 < δ / (2 * ‖w₀‖) := div_pos hδ_pos (mul_pos two_pos (norm_pos_iff.mpr hw₀_ne))
      dsimp [s]; linarith
    let w₁ : ℂ := s • w₀
    have hw₁_ball : w₁ ∈ Metric.ball w₀ δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : w₁ - w₀ = ((δ / (2 * ‖w₀‖) : ℝ) : ℂ) * w₀ := by
        dsimp [w₁, s]; push_cast; ring
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos hδ_pos (mul_pos two_pos (norm_pos_iff.mpr hw₀_ne)))]
      calc δ / (2 * ‖w₀‖) * ‖w₀‖ = δ / 2 * (‖w₀‖ / ‖w₀‖) := by ring
        _ = δ / 2 := by rw [div_self (norm_ne_zero_iff.mpr hw₀_ne), mul_one]
        _ < δ := half_lt_self hδ_pos
    obtain ⟨_, ⟨u, hu_U₀, rfl⟩, hu_eq⟩ := hball hw₁_ball
    refine ⟨u, hu_U₀.1, ?_⟩
    rw [mem_superlevelSet_iff, qrGreen_eq_div_two_pow hK θ c hu_U₀.2,
      ← hz, qrGreen_eq_div_two_pow hK θ c hn]
    refine div_lt_div_of_pos_right ?_ (by positivity)
    rw [qrGreenOnBottcher_def, qrGreenOnBottcher_def]
    refine Real.log_lt_log ?_ ?_
    · exact zero_lt_one.trans (one_lt_radialScale_of_mem_bottcherDomain hK θ c hn)
    · rw [radialScale_def, radialScale_def, hu_eq,
        radialScaleZero_smul_real K θ (zero_le_one.trans hs_gt.le)]
      have htau_pos : 0 < radialScaleZero K θ w₀ := by
        have h := one_lt_radialScale_of_mem_bottcherDomain hK θ c hn
        rw [radialScale_def] at h
        exact zero_lt_one.trans h
      simpa only [one_mul] using mul_lt_mul_of_pos_right hs_gt htau_pos

/-! ### 2. Topological Properties of Equipotentials and Superlevel Sets (Lemma 4.4) -/

/-- For $K > 1$ and $\theta \in \mathbb{R}$, $\partial I(H_{K,\theta,0})$ is a planar Jordan curve
(`BF_greens.tex` line 557). -/
theorem isJordanCurve_frontier_escapingSet_zero {K : ℝ} (hK : 1 < K) (θ : ℝ) :
    IsJordanCurve (frontier (escapingSet (qrQuad K θ 0))) := by
  let F : Set ℂ := frontier (escapingSet (qrQuad K θ 0))
  have hF_comp : IsCompact F :=
    (isCompact_boundedOrbitSet_qrQuad hK θ 0).of_isClosed_subset isClosed_frontier fun z hz ↦ by
      rw [boundedOrbitSet_qrQuad_eq_compl hK θ 0, mem_compl_iff]
      intro hesc
      exact hz.2 ((isOpen_escapingSet_qrQuad hK θ 0).interior_eq.symm ▸ hesc)
  have _ : CompactSpace F := isCompact_iff_compactSpace.mp hF_comp
  let p : Circle → F := fun u ↦
    ⟨rayBoundaryPt K θ (Complex.arg (u : ℂ)), rayBoundaryPt_mem_frontier hK θ _⟩
  have hp_inj : Function.Injective p := by
    intro u v huv
    have heq : rayBoundaryPt K θ (Complex.arg (u : ℂ)) =
        rayBoundaryPt K θ (Complex.arg (v : ℂ)) := congrArg Subtype.val huv
    have hnorm_b : ‖rayBoundaryPt K θ (Complex.arg (u : ℂ))‖ =
        ‖rayBoundaryPt K θ (Complex.arg (v : ℂ))‖ := congrArg norm heq
    have hb_pos : 0 < ‖rayBoundaryPt K θ (Complex.arg (u : ℂ))‖ :=
      norm_pos_iff.mpr (rayBoundaryPt_ne_zero hK θ _)
    have hexp_eq : Complex.exp (Complex.I * ((Complex.arg (u : ℂ) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((Complex.arg (v : ℂ) : ℝ) : ℂ)) := by
      have h1 := rayBoundaryPt_eq_norm_mul_exp hK θ (Complex.arg (u : ℂ))
      have h2 := rayBoundaryPt_eq_norm_mul_exp hK θ (Complex.arg (v : ℂ))
      conv_lhs at h1 => rw [heq]
      conv_rhs at h1 => rw [hnorm_b]
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hnorm_b ▸ hb_pos.ne')) (h1.symm.trans h2)
    have hcoe_eq : (u : ℂ) = (v : ℂ) := by
      have hu1 := Complex.norm_mul_exp_arg_mul_I (u : ℂ)
      have hv1 := Complex.norm_mul_exp_arg_mul_I (v : ℂ)
      rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at hu1 hv1
      conv_lhs at hexp_eq => rw [mul_comm Complex.I]
      conv_rhs at hexp_eq => rw [mul_comm Complex.I]
      rw [← hu1, ← hv1]
      exact hexp_eq
    exact Subtype.ext hcoe_eq
  have hp_surj : Function.Surjective p := by
    rintro ⟨z, hz⟩
    have hz0 : z ≠ 0 := by
      intro h0; subst h0
      have hint : (0 : ℂ) ∈ interior (boundedOrbitSet (qrQuad K θ 0)) :=
        interior_maximal (ball_subset_boundedOrbitSet_zero hK θ) Metric.isOpen_ball
          (Metric.mem_ball_self (by positivity))
      rw [boundedOrbitSet_qrQuad_eq_compl hK θ 0, interior_compl] at hint
      exact hint hz.1
    let u : Circle := Circle.exp (Complex.arg z)
    refine ⟨u, Subtype.ext ?_⟩
    have harg_u : Complex.arg (u : ℂ) = Complex.arg z := by
      have hdiv : (u : ℂ) = z * (((‖z‖ : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [Circle.coe_exp]
        apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0))
        calc ((‖z‖ : ℝ) : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z :=
              Complex.norm_mul_exp_arg_mul_I z
          _ = ((‖z‖ : ℝ) : ℂ) * (z * (((‖z‖ : ℝ)⁻¹ : ℝ) : ℂ)) := by
              rw [← mul_assoc, mul_comm ((‖z‖ : ℝ) : ℂ) z, mul_assoc, ← Complex.ofReal_mul,
                mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz0), Complex.ofReal_one, mul_one]
      rw [hdiv]
      exact Complex.arg_mul_real (inv_pos.mpr (norm_pos_iff.mpr hz0)) z
    change rayBoundaryPt K θ (Complex.arg (u : ℂ)) = z
    rw [harg_u]
    exact rayBoundaryPt_arg_eq_self hK θ hz
  have hmem_slitPlane : ∀ w : ℂ, w ≠ 0 → Complex.arg w ≠ Real.pi → w ∈ Complex.slitPlane := by
    intro w hw0 hne_pi
    rw [Complex.mem_slitPlane_iff]
    by_contra hnot; push Not at hnot
    obtain ⟨hre, him⟩ := hnot
    have hre_lt : w.re < 0 := lt_of_le_of_ne hre fun h0 ↦ hw0 (Complex.ext h0 him)
    exact hne_pi (Complex.arg_eq_pi_iff.mpr ⟨hre_lt, him⟩)
  have hp_cont : Continuous p := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_iff_continuousAt]; intro u
    by_cases harg : (u : ℂ).arg = Real.pi
    · have hneg_arg : (-(u : ℂ)).arg ≠ Real.pi := by
        intro hneg
        have h1 := Complex.norm_mul_exp_arg_mul_I (u : ℂ)
        have h2 := Complex.norm_mul_exp_arg_mul_I (-(u : ℂ))
        rw [harg, Complex.exp_pi_mul_I, mul_neg_one] at h1
        rw [hneg, Complex.exp_pi_mul_I, mul_neg_one, norm_neg] at h2
        have hneg_eq : (u : ℂ) = -(u : ℂ) := h1.symm.trans h2
        have hsum : (u : ℂ) + (u : ℂ) = 0 := by
          nth_rw 2 [hneg_eq]
          exact add_neg_cancel (u : ℂ)
        have h0 : (u : ℂ) = 0 := by linear_combination hsum / 2
        exact Circle.coe_ne_zero u h0
      have hev : (fun v : Circle ↦ rayBoundaryPt K θ (Complex.arg (v : ℂ))) =ᶠ[𝓝 u]
          (fun v : Circle ↦ rayBoundaryPt K θ (Complex.arg (-(v : ℂ)) + Real.pi)) := by
        refine Filter.Eventually.of_forall fun v ↦ ?_
        have hexp_eq : Complex.exp (Complex.I * ((Complex.arg (v : ℂ) : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (((Complex.arg (-(v : ℂ)) + Real.pi : ℝ)) : ℂ)) := by
          have h1 := Complex.norm_mul_exp_arg_mul_I (v : ℂ)
          have h2 := Complex.norm_mul_exp_arg_mul_I (-(v : ℂ))
          rw [norm_neg] at h2
          have harg2 : Complex.I * (((Complex.arg (-(v : ℂ)) + Real.pi : ℝ)) : ℂ) =
              (Complex.arg (-(v : ℂ)) : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I := by
            push_cast; ring
          rw [harg2, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, mul_comm Complex.I]
          have h1' : (‖(v : ℂ)‖ : ℂ) * Complex.exp ((Complex.arg (v : ℂ) : ℂ) * Complex.I) =
              (‖(v : ℂ)‖ : ℂ) * (-Complex.exp ((Complex.arg (-(v : ℂ)) : ℂ) * Complex.I)) := by
            rw [h1, mul_neg, h2, neg_neg]
          exact mul_left_cancel₀
            (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (Circle.coe_ne_zero v))) h1'
        refine eq_rayBoundaryPt_of_mem hK θ _ (rayBoundaryPt_mem_frontier hK θ _) ?_
        obtain ⟨t, ht0, ht⟩ := rayBoundaryPt_mem_ray hK θ (Complex.arg (v : ℂ))
        exact ⟨t, ht0, ht.trans (congrArg _ hexp_eq)⟩
      refine ContinuousAt.congr ?_ hev.symm
      exact (continuous_rayBoundaryPt hK θ).continuousAt.comp
        ((ContinuousAt.comp (g := Complex.arg) (f := fun v : Circle ↦ -(v : ℂ))
          (Complex.continuousAt_arg
            (hmem_slitPlane (-(u : ℂ)) (neg_ne_zero.mpr (Circle.coe_ne_zero u)) hneg_arg))
          (Continuous.continuousAt (continuous_neg.comp continuous_subtype_val))).add
          continuousAt_const)
    · exact (continuous_rayBoundaryPt hK θ).continuousAt.comp
        ((Complex.continuousAt_arg (hmem_slitPlane (u : ℂ) (Circle.coe_ne_zero u) harg)).comp
          continuous_subtype_val.continuousAt)
  let e : Circle ≃ₜ F :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective p ⟨hp_inj, hp_surj⟩) hp_cont
  exact TauCeti.isJordanCurve_iff.mpr ⟨e.symm⟩

/-- **Lemma 4.4 (b, part 2)** (`\label{lem:euprops}`): For every $t \in \mathbb{R}$, there is a
radius $R_t > 0$ such that $\{z \in \mathbb{C} : R_t < \|z\|\} \subseteq U_{K,\theta,c}(t)$, so
$U_{K,\theta,c}(t)$ is a neighborhood of $\infty$ (`Bornology.cobounded ℂ`). -/
theorem exists_radius_subset_superlevelSet {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) (t : ℝ) :
    ∃ R_t > 0, {z : ℂ | R_t < ‖z‖} ⊆ superlevelSet K θ c t := by
  obtain ⟨M, hM, hsub_φ⟩ := norm_bottcherCoord_sub_self_le hK θ c
  have hb_le4 : ∀ φ : ℝ, ‖rayBoundaryPt K θ φ‖ ≤ 4 := fun φ ↦ by
    by_contra hgt4; push Not at hgt4
    have h4 : max (max ‖(0 : ℂ)‖ 2) 4 ≤ ‖rayBoundaryPt K θ φ‖ := by norm_num; linarith
    have hesc_b : rayBoundaryPt K θ φ ∈ escapingSet (qrQuad K θ 0) :=
      exterior_subset_escapingSet_qrQuad hK θ 0 h4
    have hfr := rayBoundaryPt_mem_frontier hK θ φ
    rw [frontier, (isOpen_escapingSet_qrQuad hK θ 0).interior_eq, Set.mem_sdiff] at hfr
    exact hfr.2 hesc_b
  let R_t : ℝ := max (bottcherRadius K c + 1) (max 1 (M + 4 * Real.exp (max t 0) + 1))
  have hR_pos : 0 < R_t := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨R_t, hR_pos, fun x hx ↦ ?_⟩
  change R_t < ‖x‖ at hx
  have hx_W : x ∈ bottcherDomain K c := by
    rw [mem_bottcherDomain_iff]
    linarith [le_max_left (bottcherRadius K c + 1) (max 1 (M + 4 * Real.exp (max t 0) + 1))]
  have hx1 : 1 ≤ ‖x‖ :=
    le_trans ((le_max_left 1 _).trans (le_max_right _ _)) hx.le
  have hdiff := (hsub_φ x hx_W).trans (div_le_self hM.le hx1)
  have htri := norm_add_le (bottcherCoord K θ c x) (x - bottcherCoord K θ c x)
  rw [add_sub_cancel, norm_sub_rev] at htri
  have hR_ge : M + 4 * Real.exp (max t 0) + 1 ≤ R_t :=
    (le_max_right 1 _).trans (le_max_right _ _)
  have hφ_gt : 4 * Real.exp (max t 0) < ‖bottcherCoord K θ c x‖ := by linarith
  have hφ_ne : bottcherCoord K θ c x ≠ 0 := norm_ne_zero_iff.mp (by
    have : 0 < 4 * Real.exp (max t 0) := by positivity
    linarith)
  have htau_gt : Real.exp (max t 0) < radialScale K θ c x := by
    rw [radialScale_def, radialScaleZero_of_ne_zero hφ_ne]
    have hb4 := hb_le4 (Complex.arg (bottcherCoord K θ c x))
    have hb_pos : 0 < ‖rayBoundaryPt K θ (Complex.arg (bottcherCoord K θ c x))‖ :=
      norm_pos_iff.mpr (rayBoundaryPt_ne_zero hK θ _)
    rw [lt_div_iff₀ hb_pos]
    nlinarith [Real.exp_pos (max t 0)]
  have hG_gt : max t 0 < qrGreen K θ c x := by
    rw [qrGreen_eq_on_bottcherDomain hK θ c hx_W, qrGreenOnBottcher_def,
      ← Real.log_exp (max t 0)]
    exact Real.log_lt_log (Real.exp_pos _) htau_gt
  change t < qrGreen K θ c x
  exact lt_of_le_of_lt (le_max_left t 0) hG_gt

theorem superlevelSet_mem_cobounded {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) (t : ℝ) :
    superlevelSet K θ c t ∈ Bornology.cobounded ℂ := by
  obtain ⟨R_t, _, hsub⟩ := exists_radius_subset_superlevelSet hK θ c t
  refine Filter.mem_of_superset
    ((Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_of_mem (i := R_t) trivial)
    fun z hz ↦ hsub ?_
  rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
  exact hz

private lemma isBounded_equipotentialSet {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) (t : ℝ) :
    Bornology.IsBounded (equipotentialSet K θ c t) := by
  obtain ⟨R_t, _, hsub⟩ := exists_radius_subset_superlevelSet hK θ c t
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := R_t)).subset fun z hz ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt
  have hzU : t < qrGreen K θ c z := hsub hgt
  change qrGreen K θ c z = t at hz
  linarith

private lemma isCompact_equipotentialSet {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) (t : ℝ) :
    IsCompact (equipotentialSet K θ c t) :=
  (isBounded_equipotentialSet hK θ c t).isCompact_closure.of_isClosed_subset
    (isClosed_equipotentialSet hK θ c t) subset_closure

/-- **Lemma 4.4 (a)** (`\label{lem:euprops}`): There exists $T > 0$ such that for all $t > T$,
$E_{K,\theta,c}(t)$ is a planar Jordan curve (`IsJordanCurve`). -/
theorem exists_isJordanCurve_equipotentialSet {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    ∃ T > 0, ∀ t : ℝ, T < t → IsJordanCurve (equipotentialSet K θ c t) := by
  let R : ℝ := bottcherRadius K c
  have hRpos : 0 < R := bottcherRadius_pos hK c
  let B : Set ℂ := Metric.closedBall (0 : ℂ) (R + 1)
  have hB_comp : IsCompact B := isCompact_closedBall (0 : ℂ) (R + 1)
  have hB_ne : B.Nonempty := ⟨0, Metric.mem_closedBall_self (by linarith)⟩
  obtain ⟨T₀, hT₀⟩ := hB_comp.exists_bound_of_continuousOn
    (continuous_qrGreen hK θ c).continuousOn
  obtain ⟨_, hR'_sub⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_iff.mp
    (tendsto_cobounded_bottcherImage hK θ c)
  rename_i R'
  let T₁ : ℝ := Real.log ((max R' 0 + 1) * (2 * K ^ 2))
  let T : ℝ := max (max T₀ 1) T₁
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_right T₀ 1).trans (le_max_left _ _))
  refine ⟨T, hT_pos, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_trans hT_pos ht
  have ht_gt_T₀ : T₀ < t :=
    lt_of_le_of_lt ((le_max_left T₀ 1).trans (le_max_left _ _)) ht
  have ht_gt_T₁ : T₁ < t := lt_of_le_of_lt (le_max_right _ _) ht
  have hE_sub_W : equipotentialSet K θ c t ⊆ bottcherDomain K c := fun z hz ↦ by
    rw [mem_bottcherDomain_iff]
    by_contra hle; push Not at hle
    have hzB : z ∈ B := by rw [Metric.mem_closedBall, dist_zero_right]; linarith
    have hleT₀ : qrGreen K θ c z ≤ T₀ := (le_abs_self _).trans (hT₀ z hzB)
    have hzt : qrGreen K θ c z = t := hz
    linarith
  obtain ⟨_, _, hqc⟩ := isQuasiconformalHomeomorphOn_bottcherCoord hK θ c
  obtain ⟨e, he⟩ := hqc.2.1
  let s : ℝ := Real.exp t
  have hs_pos : 0 < s := Real.exp_pos t
  let C₀ : Set ℂ := (fun w : ℂ ↦ s • w) '' frontier (escapingSet (qrQuad K θ 0))
  have hC₀_jordan : IsJordanCurve C₀ := by
    let e_scale : ℂ ≃ₜ ℂ :=
      { toFun := fun w ↦ s • w
        invFun := fun w ↦ s⁻¹ • w
        left_inv := fun w ↦ by
          simp only [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
            inv_mul_cancel₀ hs_pos.ne', Complex.ofReal_one, one_mul]
        right_inv := fun w ↦ by
          simp only [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
            mul_inv_cancel₀ hs_pos.ne', Complex.ofReal_one, one_mul]
        continuous_toFun := by
          simp only [Complex.real_smul]; exact continuous_const.mul continuous_id
        continuous_invFun := by
          simp only [Complex.real_smul]; exact continuous_const.mul continuous_id }
    exact (isJordanCurve_frontier_escapingSet_zero hK θ).image_homeomorph e_scale
  have hE_eq : equipotentialSet K θ c t =
      Subtype.val '' (e.symm '' {w : bottcherImage K θ c | w.1 ∈ C₀}) := by
    ext z; constructor
    · intro hz
      have hzW : z ∈ bottcherDomain K c := hE_sub_W hz
      have hG_eq : qrGreenOnBottcher K θ c z = t := by
        rw [← qrGreen_eq_on_bottcherDomain hK θ c hzW]; exact hz
      have htau_eq : radialScale K θ c z = s := by
        have hpos_tau : 0 < radialScale K θ c z :=
          zero_lt_one.trans (one_lt_radialScale_of_mem_bottcherDomain hK θ c hzW)
        rw [qrGreenOnBottcher_def] at hG_eq
        dsimp [s]; rw [← hG_eq, Real.exp_log hpos_tau]
      set φz := bottcherCoord K θ c z
      have hφz_ne : φz ≠ 0 := by
        intro h0
        have htau0 : radialScale K θ c z = 0 := by
          rw [radialScale_def]; change radialScaleZero K θ φz = 0; rw [h0, radialScaleZero_zero]
        linarith
      have hdiv_fr : ((s⁻¹ : ℝ) • φz) ∈ frontier (escapingSet (qrQuad K θ 0)) := by
        rw [← radialScaleZero_eq_one_iff hK θ,
          radialScaleZero_smul_real K θ (inv_nonneg.mpr hs_pos.le)]
        change s⁻¹ * radialScaleZero K θ φz = 1
        rw [← radialScale_def, htau_eq, inv_mul_cancel₀ hs_pos.ne']
      have hφz_C₀ : φz ∈ C₀ := by
        refine ⟨s⁻¹ • φz, hdiv_fr, ?_⟩
        simp only [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hs_pos.ne', Complex.ofReal_one, one_mul]
      have he_eq : (e ⟨z, hzW⟩).1 = φz := he ⟨z, hzW⟩
      have he_mem : (⟨φz, ⟨z, hzW, rfl⟩⟩ : bottcherImage K θ c) = e ⟨z, hzW⟩ :=
        Subtype.ext he_eq.symm
      refine ⟨⟨z, hzW⟩, ⟨⟨φz, ⟨z, hzW, rfl⟩⟩, hφz_C₀, ?_⟩, rfl⟩
      rw [he_mem, e.symm_apply_apply]
    · rintro ⟨⟨z, hzW⟩, ⟨w, hwC₀, hwe⟩, rfl⟩
      have hew : e ⟨z, hzW⟩ = w := (e.symm_apply_eq.mp hwe).symm
      have hφz : bottcherCoord K θ c z = w.1 :=
        ((he ⟨z, hzW⟩).symm).trans (congrArg Subtype.val hew)
      rcases hwC₀ with ⟨u, hu_fr, hu_eq⟩
      have htau_u : radialScaleZero K θ u = 1 := (radialScaleZero_eq_one_iff hK θ u).mpr hu_fr
      have htau_z : radialScale K θ c z = s := by
        rw [radialScale_def, hφz, ← hu_eq, radialScaleZero_smul_real K θ hs_pos.le, htau_u, mul_one]
      change qrGreen K θ c z = t
      rw [qrGreen_eq_on_bottcherDomain hK θ c hzW, qrGreenOnBottcher_def, htau_z, Real.log_exp]
  rw [hE_eq]
  have hC₀_sub : C₀ ⊆ bottcherImage K θ c := by
    rintro w ⟨u, hu_fr, rfl⟩
    apply hR'_sub.2
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
    have hu_b : rayBoundaryPt K θ (Complex.arg u) = u := rayBoundaryPt_arg_eq_self hK θ hu_fr
    have hu_lb : (2 * K ^ 2)⁻¹ ≤ ‖u‖ := hu_b ▸ inv_two_mul_sq_le_norm_rayBoundaryPt hK θ _
    have hs_gt : (max R' 0 + 1) * (2 * K ^ 2) < s := by
      have hexp := Real.exp_lt_exp.mpr ht_gt_T₁
      rwa [Real.exp_log (by positivity)] at hexp
    have hmul : (max R' 0 + 1) < s * ‖u‖ := by
      calc max R' 0 + 1 = ((max R' 0 + 1) * (2 * K ^ 2)) * (2 * K ^ 2)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
        _ < s * (2 * K ^ 2)⁻¹ := mul_lt_mul_of_pos_right hs_gt (by positivity)
        _ ≤ s * ‖u‖ := mul_le_mul_of_nonneg_left hu_lb hs_pos.le
    have hnorm : ‖s • u‖ = s * ‖u‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
    rw [hnorm]
    linarith [le_max_left R' 0]
  obtain ⟨hCirc⟩ := TauCeti.isJordanCurve_iff.mp hC₀_jordan
  let S_im : Set (bottcherImage K θ c) := {w : bottcherImage K θ c | w.1 ∈ C₀}
  have hS_im_homeo : S_im ≃ₜ C₀ :=
    { toFun := fun w ↦ ⟨w.1.1, w.2⟩
      invFun := fun u ↦ ⟨⟨u.1, hC₀_sub u.2⟩, u.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      continuous_toFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun w ↦ w.2
      continuous_invFun :=
        ((continuous_subtype_val.subtype_mk (fun u : C₀ ↦ hC₀_sub u.2)).subtype_mk fun u ↦ u.2) }
  have hS_dom_mem : ∀ z : Subtype.val '' (e.symm '' S_im), z.1 ∈ bottcherDomain K c := by
    rintro ⟨_, ⟨_, ⟨w, _, rfl⟩, rfl⟩⟩; exact (e.symm w).2
  have hS_dom_im : ∀ z : Subtype.val '' (e.symm '' S_im), e ⟨z.1, hS_dom_mem z⟩ ∈ S_im := by
    rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩⟩; simpa [S_im] using hw
  have hS_dom_homeo : (Subtype.val '' (e.symm '' S_im)) ≃ₜ S_im :=
    { toFun := fun z ↦ ⟨e ⟨z.1, hS_dom_mem z⟩, hS_dom_im z⟩
      invFun := fun w ↦ ⟨(e.symm w.1).1, ⟨e.symm w.1, ⟨w.1, w.2, rfl⟩, rfl⟩⟩
      left_inv := fun z ↦
        Subtype.ext (by
          dsimp
          exact congrArg Subtype.val (e.symm_apply_apply ⟨z.1, hS_dom_mem z⟩))
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1)
      continuous_toFun :=
        (e.continuous.comp (continuous_subtype_val.subtype_mk hS_dom_mem)).subtype_mk hS_dom_im
      continuous_invFun :=
        (continuous_subtype_val.comp (e.symm.continuous.comp continuous_subtype_val)).subtype_mk _ }
  exact TauCeti.isJordanCurve_iff.mpr ⟨(hS_dom_homeo.trans hS_im_homeo).trans hCirc⟩

/-- For $t > T$, $U_{K,\theta,c}(t)$ coincides with the Jordan exterior `jordanOutside E(t)`. -/
private lemma superlevelSet_eq_jordanOutside_of_isJordanCurve {K : ℝ} (hK : 1 < K) (θ : ℝ)
    (c : ℂ) {t : ℝ} (ht : 0 < t) (hE : IsJordanCurve (equipotentialSet K θ c t)) :
    superlevelSet K θ c t = jordanOutside (equipotentialSet K θ c t) := by
  let C : Set ℂ := equipotentialSet K θ c t
  let U : Set ℂ := superlevelSet K θ c t
  have hU_open : IsOpen U := isOpen_superlevelSet hK θ c t
  have hU_disj : Disjoint U C := disjoint_left.mpr fun z hzU hzC ↦ by
    change t < qrGreen K θ c z at hzU
    change qrGreen K θ c z = t at hzC
    linarith
  have hfrU : frontier U = C := frontier_superlevelSet_eq hK θ c ht
  have hconn_sub : ∀ S : Set ℂ, IsConnected S → Disjoint S C → (S ∩ U).Nonempty → S ⊆ U := by
    intro S hS hSC ⟨z₀, hz₀S, hz₀U⟩
    have hdisj_fr : Disjoint S (frontier U) := hfrU ▸ hSC
    have hS_decomp : S ⊆ U ∪ interior Uᶜ := fun x hxS ↦ by
      by_cases hxU : x ∈ U
      · exact Or.inl hxU
      · refine Or.inr ?_
        have hx_cl : x ∈ closure Uᶜ := subset_closure hxU
        have hx_not_fr : x ∉ frontier U := disjoint_left.mp hdisj_fr hxS
        rw [frontier_eq_closure_inter_closure, mem_inter_iff, not_and] at hx_not_fr
        have hx_not_clU : x ∉ closure U := fun h ↦ hx_not_fr h hx_cl
        rw [← compl_compl U, interior_compl, mem_compl_iff]
        intro hcl; rw [compl_compl] at hcl; exact hx_not_clU hcl
    have hU_ne : (S ∩ U).Nonempty := ⟨z₀, hz₀S, hz₀U⟩
    by_contra hnot_sub
    obtain ⟨w, hwS, hw_notU⟩ := not_subset.mp hnot_sub
    have hw_int : w ∈ interior Uᶜ := (hS_decomp hwS).resolve_left hw_notU
    have h_sep := hS.isPreconnected U (interior Uᶜ) hU_open isOpen_interior hS_decomp hU_ne
      ⟨w, hwS, hw_int⟩
    obtain ⟨y, _, hyU, hy_int⟩ := h_sep
    exact interior_subset hy_int hyU
  obtain ⟨R_t, hR_t_pos, hR_sub⟩ := exists_radius_subset_superlevelSet hK θ c t
  obtain ⟨R_out, hR_out⟩ := hE.isCompact_filledHull.isBounded.subset_closedBall 0
  let R_big : ℝ := max (max R_t R_out) 0 + 1
  let z_big : ℂ := ((R_big : ℝ) : ℂ)
  have hz_big_norm : ‖z_big‖ = R_big := by
    simp [z_big, abs_of_pos (by positivity : 0 < R_big)]
  have hz_big_U : z_big ∈ U := by
    have hz_big_lt : R_t < ‖z_big‖ := by
      rw [hz_big_norm]; dsimp [R_big]
      linarith [le_max_left R_t R_out, le_max_left (max R_t R_out) 0]
    exact hR_sub hz_big_lt
  have hz_big_out : z_big ∈ jordanOutside C := by
    rw [TauCeti.jordanOutside_def, mem_compl_iff]
    intro hmem
    have hle := hR_out hmem
    rw [Metric.mem_closedBall, dist_zero_right, hz_big_norm] at hle
    linarith [le_max_right R_t R_out, le_max_left (max R_t R_out) 0]
  have hout_sub : jordanOutside C ⊆ U :=
    hconn_sub (jordanOutside C) hE.isConnected_jordanOutside
      (TauCeti.disjoint_self_jordanOutside C).symm ⟨z_big, hz_big_out, hz_big_U⟩
  refine Subset.antisymm (fun z hzU ↦ ?_) hout_sub
  have hz_compl : z ∈ Cᶜ := disjoint_left.mp hU_disj hzU
  rw [← TauCeti.jordanInside_union_jordanOutside] at hz_compl
  rcases hz_compl with hz_in | hz_out
  · exfalso
    have hdisj_in : Disjoint (jordanInside C) C := disjoint_left.mpr fun w hwIn hwC ↦ by
      have hw_u : w ∈ jordanInside C ∪ jordanOutside C := Or.inl hwIn
      rw [TauCeti.jordanInside_union_jordanOutside] at hw_u
      exact hw_u hwC
    have hin_sub : jordanInside C ⊆ U :=
      hconn_sub (jordanInside C) hE.isConnected_jordanInside hdisj_in ⟨z, hz_in, hzU⟩
    have h_ge_t : ∀ x : ℂ, t ≤ qrGreen K θ c x := by
      intro x
      by_contra hlt_x; push Not at hlt_x
      have hx_notU : x ∉ U := fun h ↦ by change t < qrGreen K θ c x at h; linarith
      have hxC : x ∈ C := by
        by_contra hx_notC
        have hx_c : x ∈ jordanInside C ∪ jordanOutside C := by
          rw [TauCeti.jordanInside_union_jordanOutside]; exact hx_notC
        exact hx_notU (hx_c.elim (fun h ↦ hin_sub h) (fun h ↦ hout_sub h))
      change qrGreen K θ c x = t at hxC
      linarith
    obtain ⟨z_min, _, hz_min⟩ :=
      (isCompact_closedBall (0 : ℂ) R_t).exists_isMinOn
        ⟨0, Metric.mem_closedBall_self hR_t_pos.le⟩ (continuous_qrGreen hK θ c).continuousOn
    obtain ⟨heC⟩ := TauCeti.isJordanCurve_iff.mp hE
    let c₀ : ℂ := (heC.symm 1).1
    have hc₀C : c₀ ∈ C := (heC.symm 1).2
    have hmin_le_t : qrGreen K θ c z_min ≤ t := by
      have hc₀_ball : c₀ ∈ Metric.closedBall (0 : ℂ) R_t := by
        rw [Metric.mem_closedBall, dist_zero_right]
        by_contra hgt; push Not at hgt
        have hc₀U : t < qrGreen K θ c c₀ := hR_sub hgt
        change qrGreen K θ c c₀ = t at hc₀C
        linarith
      have hle := hz_min hc₀_ball
      change qrGreen K θ c z_min ≤ qrGreen K θ c c₀ at hle
      change qrGreen K θ c c₀ = t at hc₀C
      linarith
    have hglobal_min : ∀ x : ℂ, qrGreen K θ c z_min ≤ qrGreen K θ c x := by
      intro x
      by_cases hx_ball : x ∈ Metric.closedBall (0 : ℂ) R_t
      · exact hz_min hx_ball
      · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx_ball
        have hxU : t < qrGreen K θ c x := hR_sub hx_ball
        linarith
    obtain ⟨w_min, hw_min⟩ : ∃ w : ℂ, qrQuad K θ c w = z_min := by
      obtain ⟨u, hu⟩ := IsAlgClosed.isSquare (z_min - c)
      refine ⟨(stretchHomeomorph (zero_lt_one.trans hK) θ).symm u, ?_⟩
      rw [qrQuad_apply, quadPoly_apply, stretchHomeomorph_symm_apply,
        stretchMap_stretchMap_inv (zero_lt_one.trans hK).ne', sq, ← hu, sub_add_cancel]
    have hG_half : qrGreen K θ c z_min = 2 * qrGreen K θ c w_min := by
      rw [← hw_min, qrGreen_qrQuad hK θ c]
    have hmin_ge_t : t ≤ qrGreen K θ c z_min := h_ge_t z_min
    have hmin_le_w : qrGreen K θ c z_min ≤ qrGreen K θ c w_min := hglobal_min w_min
    linarith
  · exact hz_out

/-- **Lemma 4.4 (b, part 3)** (`\label{lem:euprops}`): $U_{K,\theta,c}(t)$ is connected for all
$t > 0$. -/
theorem isConnected_superlevelSet {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) {t : ℝ} (ht : 0 < t) :
    IsConnected (superlevelSet K θ c t) := by
  obtain ⟨T, hT_pos, hT_jordan⟩ := exists_isJordanCurve_equipotentialSet hK θ c
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (T / t) (by norm_num : (1 : ℝ) < 2)
  have h2nt_gt_T : T < (2 : ℝ) ^ n * t := by
    have := (div_lt_iff₀ ht).mp hn; linarith
  have h2nt_pos : 0 < (2 : ℝ) ^ n * t := lt_trans hT_pos h2nt_gt_T
  have hUn_eq : superlevelSet K θ c ((2 : ℝ) ^ n * t) =
      jordanOutside (equipotentialSet K θ c ((2 : ℝ) ^ n * t)) :=
    superlevelSet_eq_jordanOutside_of_isJordanCurve hK θ c h2nt_pos (hT_jordan _ h2nt_gt_T)
  have hUn_conn : IsConnected (superlevelSet K θ c ((2 : ℝ) ^ n * t)) := by
    rw [hUn_eq]; exact (hT_jordan _ h2nt_gt_T).isConnected_jordanOutside
  obtain ⟨R_t, hR_t_pos, hR_sub⟩ := exists_radius_subset_superlevelSet hK θ c t
  let Ext : Set ℂ := {z : ℂ | R_t < ‖z‖}
  have hExt_eq : Ext = (Metric.closedBall (0 : ℂ) R_t)ᶜ := by
    ext z; simp [Ext, Metric.mem_closedBall, dist_zero_right]
  have hExt_conn : IsConnected Ext := by
    rw [hExt_eq, ← TauCeti.jordanOutside_sphere 0 hR_t_pos.le]
    exact (TauCeti.isJordanCurve_sphere 0 hR_t_pos).isConnected_jordanOutside
  let U : Set ℂ := superlevelSet K θ c t
  have hU_open : IsOpen U := isOpen_superlevelSet hK θ c t
  have hU_ne : U.Nonempty := hExt_conn.nonempty.mono hR_sub
  have hU_pre : U = ((qrQuad K θ c)^[n]) ⁻¹' superlevelSet K θ c ((2 : ℝ) ^ n * t) :=
    (preimage_iterate_superlevelSet hK θ c n t).symm
  have hf_open : IsOpenMap ((qrQuad K θ c)^[n]) := isOpenMap_iterate_qrQuad hK θ c n
  have hf_closed : IsClosedMap ((qrQuad K θ c)^[n]) := by
    intro F hF
    rw [← isSeqClosed_iff_isClosed]
    intro u x hu_mem hx_lim
    have hex : ∀ k, ∃ w, w ∈ F ∧ (qrQuad K θ c)^[n] w = u k := hu_mem
    choose v hv_mem hv_eq using hex
    have hv_bdd : Bornology.IsBounded (Set.range v) := by
      by_contra hnot_bdd
      rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)] at hnot_bdd
      push Not at hnot_bdd
      obtain ⟨M, hM⟩ := Tendsto.bddAbove_range ((continuous_norm.tendsto x).comp hx_lim)
      let R_m : ℝ := max (max ‖c‖ 2) 4 + M + 1
      have hnot_sub_Rm := hnot_bdd R_m
      rw [not_subset] at hnot_sub_Rm
      obtain ⟨_, ⟨k, rfl⟩, hk_out⟩ := hnot_sub_Rm
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hk_out
      have hk_ge : max (max ‖c‖ 2) 4 ≤ ‖v k‖ := by
        linarith [le_max_left (max ‖c‖ 2) 4, show (0 : ℝ) ≤ M from
          le_trans (norm_nonneg _) (hM ⟨0, rfl⟩)]
      have hiter_ge := norm_iterate_qrQuad_ge hK θ c (v k) hk_ge n
      have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hvk_norm : ‖v k‖ ≤ ‖u k‖ := by
        rw [← hv_eq k]
        nlinarith [norm_nonneg (v k)]
      have huk_le : ‖u k‖ ≤ M := hM ⟨k, rfl⟩
      dsimp [R_m] at hk_out
      linarith [le_max_right (max ‖c‖ 2) 4]
    obtain ⟨w, hw_cl, φ, hφ_mono, hφ_tend⟩ :=
      hv_bdd.isCompact_closure.tendsto_subseq fun k ↦ subset_closure (mem_range_self k)
    have hrange_sub : Set.range v ⊆ F := by rintro _ ⟨k, rfl⟩; exact hv_mem k
    have hw_F : w ∈ F := hF.closure_subset_iff.mpr hrange_sub hw_cl
    have hlim_eq : ((qrQuad K θ c)^[n] w) = x := by
      have hcont : Continuous ((qrQuad K θ c)^[n]) := (continuous_qrQuad K θ c).iterate n
      have ht1 := (hcont.tendsto w).comp hφ_tend
      have ht2 := hx_lim.comp hφ_mono.tendsto_atTop
      have hseq : ((qrQuad K θ c)^[n]) ∘ (v ∘ φ) = u ∘ φ := funext fun k ↦ hv_eq (φ k)
      rw [hseq] at ht1
      exact tendsto_nhds_unique ht1 ht2
    exact ⟨w, hw_F, hlim_eq⟩
  refine ⟨hU_ne, isPreconnected_of_forall_pair fun x hxU y hyU ↦ ?_⟩
  let Cx : Set ℂ := connectedComponentIn U x
  let Cy : Set ℂ := connectedComponentIn U y
  have hcomp_meets_Ext : ∀ z ∈ U, (connectedComponentIn U z ∩ Ext).Nonempty := by
    intro z hzU
    let C : Set ℂ := connectedComponentIn U z
    have hC_open : IsOpen C := hU_open.connectedComponentIn
    have hC_ne : C.Nonempty := ⟨z, mem_connectedComponentIn hzU⟩
    have hC_cl_in_U : closure C ∩ U = C := by
      refine Subset.antisymm (fun w ⟨hw_cl, hwU⟩ ↦ ?_) (fun w hwC ↦ ⟨subset_closure hwC,
        connectedComponentIn_subset U z hwC⟩)
      by_contra hw_notC
      have hCw_open : IsOpen (connectedComponentIn U w) := hU_open.connectedComponentIn
      have hCw_disj : Disjoint (connectedComponentIn U w) C := by
        rw [disjoint_left]
        intro u huCw huC
        have heq : connectedComponentIn U w = C :=
          (connectedComponentIn_eq huCw).trans (connectedComponentIn_eq huC).symm
        exact hw_notC (heq ▸ mem_connectedComponentIn hwU)
      obtain ⟨u, hu_Cw, hu_C⟩ :=
        _root_.mem_closure_iff.mp hw_cl (connectedComponentIn U w) hCw_open
          (mem_connectedComponentIn hwU)
      exact disjoint_left.mp hCw_disj hu_Cw hu_C
    have himg_open : IsOpen (((qrQuad K θ c)^[n]) '' C) := hf_open C hC_open
    have himg_ne : (((qrQuad K θ c)^[n]) '' C).Nonempty := hC_ne.image _
    have himg_sub : ((qrQuad K θ c)^[n]) '' C ⊆ superlevelSet K θ c ((2 : ℝ) ^ n * t) := by
      rintro _ ⟨w, hwC, rfl⟩
      have hwU : w ∈ U := connectedComponentIn_subset U z hwC
      rw [hU_pre] at hwU; exact hwU
    have himg_closed_sub :
        ∀ w ∈ superlevelSet K θ c ((2 : ℝ) ^ n * t),
          w ∈ closure (((qrQuad K θ c)^[n]) '' C) → w ∈ ((qrQuad K θ c)^[n]) '' C := by
      intro w hwUn hw_cl
      have hcl_eq : closure (((qrQuad K θ c)^[n]) '' C) = ((qrQuad K θ c)^[n]) '' closure C :=
        Subset.antisymm
          ((hf_closed (closure C) isClosed_closure).closure_subset_iff.mpr
            (image_mono subset_closure))
          (image_closure_subset_closure_image ((continuous_qrQuad K θ c).iterate n))
      rw [hcl_eq] at hw_cl
      obtain ⟨u, hu_cl, rfl⟩ := hw_cl
      have huU : u ∈ U := by rw [hU_pre]; exact hwUn
      have huC : u ∈ C := hC_cl_in_U ▸ ⟨hu_cl, huU⟩
      exact ⟨u, huC, rfl⟩
    have himg_eq : ((qrQuad K θ c)^[n]) '' C = superlevelSet K θ c ((2 : ℝ) ^ n * t) := by
      by_contra hne
      have hnot_sub : ¬ superlevelSet K θ c ((2 : ℝ) ^ n * t) ⊆ ((qrQuad K θ c)^[n]) '' C :=
        fun hsub ↦ hne (Subset.antisymm himg_sub hsub)
      obtain ⟨w₀, hw₀Un, hw₀_not⟩ := not_subset.mp hnot_sub
      have hw₀_int : w₀ ∈ interior ((((qrQuad K θ c)^[n]) '' C)ᶜ) := by
        rw [interior_compl, mem_compl_iff]
        exact fun hcl ↦ hw₀_not (himg_closed_sub w₀ hw₀Un hcl)
      have hsep := hUn_conn.isPreconnected
        (((qrQuad K θ c)^[n]) '' C) (interior ((((qrQuad K θ c)^[n]) '' C)ᶜ))
        himg_open isOpen_interior
        (fun w hwUn ↦ by
          by_cases hw_im : w ∈ ((qrQuad K θ c)^[n]) '' C
          · exact Or.inl hw_im
          · exact Or.inr (by
              rw [interior_compl, mem_compl_iff]
              exact fun hcl ↦ hw_im (himg_closed_sub w hwUn hcl)))
        (himg_ne.mono fun w hw ↦ ⟨himg_sub hw, hw⟩)
        ⟨w₀, hw₀Un, hw₀_int⟩
      obtain ⟨y₀, _, hy₀_im, hy₀_int⟩ := hsep
      exact interior_subset hy₀_int hy₀_im
    by_contra hdisj_Ext
    rw [not_nonempty_iff_eq_empty] at hdisj_Ext
    have hC_bdd : Bornology.IsBounded C := by
      refine (isBounded_closedBall (x := (0 : ℂ)) (r := R_t)).subset fun w hwC ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt
      have hw_empty : w ∈ (∅ : Set ℂ) := hdisj_Ext ▸ ⟨hwC, hgt⟩
      exact hw_empty
    have himg_bdd : Bornology.IsBounded (((qrQuad K θ c)^[n]) '' C) :=
      (hC_bdd.isCompact_closure.image
        ((continuous_qrQuad K θ c).iterate n)).isBounded.subset (image_mono subset_closure)
    rw [himg_eq] at himg_bdd
    obtain ⟨R_n, _, hRn_sub⟩ := exists_radius_subset_superlevelSet hK θ c ((2 : ℝ) ^ n * t)
    obtain ⟨B_n, hBn⟩ := himg_bdd.subset_closedBall 0
    let w_big : ℂ := ((max (max R_n B_n) 0 + 1 : ℝ) : ℂ)
    have hw_big_norm : ‖w_big‖ = max (max R_n B_n) 0 + 1 := by
      dsimp [w_big]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hw_big_mem : w_big ∈ superlevelSet K θ c ((2 : ℝ) ^ n * t) :=
      hRn_sub (by change R_n < ‖w_big‖; linarith [le_max_left R_n B_n, le_max_left (max R_n B_n) 0])
    have hle := hBn hw_big_mem
    rw [Metric.mem_closedBall, dist_zero_right, hw_big_norm] at hle
    linarith [le_max_right R_n B_n, le_max_left (max R_n B_n) 0]
  obtain ⟨ex, hex_Cx, hex_Ext⟩ := hcomp_meets_Ext x hxU
  obtain ⟨ey, hey_Cy, hey_Ext⟩ := hcomp_meets_Ext y hyU
  let S_union : Set ℂ := Cx ∪ (Ext ∪ Cy)
  have hCy_conn : IsConnected Cy :=
    ⟨⟨y, mem_connectedComponentIn hyU⟩, isPreconnected_connectedComponentIn⟩
  have hExt_Cy : IsConnected (Ext ∪ Cy) :=
    hExt_conn.union ⟨ey, hey_Ext, hey_Cy⟩ hCy_conn
  have hCx_conn : IsConnected Cx :=
    ⟨⟨x, mem_connectedComponentIn hxU⟩, isPreconnected_connectedComponentIn⟩
  have hS_conn : IsConnected S_union :=
    hCx_conn.union ⟨ex, hex_Cx, Or.inl hex_Ext⟩ hExt_Cy
  have hS_sub : S_union ⊆ U := by
    rintro w (hw | hw | hw)
    · exact connectedComponentIn_subset U x hw
    · exact hR_sub hw
    · exact connectedComponentIn_subset U y hw
  exact ⟨S_union, hS_sub, Or.inl (mem_connectedComponentIn hxU),
    Or.inr (Or.inr (mem_connectedComponentIn hyU)), hS_conn.isPreconnected⟩

/-- **Lemma 4.4 (c, part 1)** (`\label{lem:euprops}`): If $0 < s < t$, then
$\overline{U_{K,\theta,c}(t)} \subseteq U_{K,\theta,c}(s)$. -/
theorem closure_superlevelSet_subset {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) {s t : ℝ} (hst : s < t) :
    closure (superlevelSet K θ c t) ⊆ superlevelSet K θ c s := by
  have hle : closure (superlevelSet K θ c t) ⊆ {z : ℂ | t ≤ qrGreen K θ c z} :=
    (isClosed_le continuous_const (continuous_qrGreen hK θ c)).closure_subset_iff.mpr
      fun _ hz ↦ le_of_lt hz
  exact hle.trans fun _ hz ↦ lt_of_lt_of_le hst hz

/-- **Lemma 4.4 (c, part 2)** (`\label{lem:euprops}`): If $0 < s < t$, then
$E_{K,\theta,c}(t) \subseteq U_{K,\theta,c}(s)$ and $E_{K,\theta,c}(s)$ is disjoint from
$\overline{U_{K,\theta,c}(t)}$. -/
theorem equipotentialSet_subset_superlevelSet {s t : ℝ} (hst : s < t) (K θ : ℝ) (c : ℂ) :
    equipotentialSet K θ c t ⊆ superlevelSet K θ c s := fun _ hz ↦ by
  change qrGreen K θ c _ = t at hz
  change s < qrGreen K θ c _
  linarith

theorem disjoint_equipotentialSet_closure_superlevelSet {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ)
    {s t : ℝ} (hst : s < t) :
    Disjoint (equipotentialSet K θ c s) (closure (superlevelSet K θ c t)) :=
  disjoint_left.mpr fun _ hzs hzt ↦ by
    have h1 := closure_superlevelSet_subset hK θ c hst hzt
    change qrGreen K θ c _ = s at hzs
    change s < qrGreen K θ c _ at h1
    linarith

/-- **Lemma 4.4 (c, part 3)** (`\label{lem:euprops}`): If $0 < s < t$, then every connected
component `connectedComponentIn (equipotentialSet K θ c s) z` of $E_{K,\theta,c}(s)$ is contained
in the bounded connected component `connectedComponentIn (equipotentialSet K θ c t)ᶜ z` of
$\mathbb{C} \setminus E_{K,\theta,c}(t)$, which is open, connected, bounded, and disjoint from
$U_{K,\theta,c}(t)$. -/
theorem connectedComponentIn_equipotentialSet_subset_bounded_component_compl
    {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    {z : ℂ} (hz : z ∈ equipotentialSet K θ c s) :
    let V := connectedComponentIn (equipotentialSet K θ c t)ᶜ z
    connectedComponentIn (equipotentialSet K θ c s) z ⊆ V ∧
      IsConnected V ∧ IsOpen V ∧ Bornology.IsBounded V ∧
      V ⊆ (superlevelSet K θ c t)ᶜ := by
  intro V
  have ht : 0 < t := lt_trans hs hst
  have hz_compl : z ∈ (equipotentialSet K θ c t)ᶜ := by
    rw [mem_compl_iff, mem_equipotentialSet_iff]
    have hzs : qrGreen K θ c z = s := hz
    linarith
  have hEs_sub : equipotentialSet K θ c s ⊆ (equipotentialSet K θ c t)ᶜ := by
    intro w hw
    rw [mem_compl_iff, mem_equipotentialSet_iff]
    have hws : qrGreen K θ c w = s := hw
    linarith
  have hsub_V : connectedComponentIn (equipotentialSet K θ c s) z ⊆ V :=
    connectedComponentIn_mono z hEs_sub
  have hV_conn : IsConnected V :=
    ⟨⟨z, mem_connectedComponentIn hz_compl⟩, isPreconnected_connectedComponentIn⟩
  have hV_open : IsOpen V :=
    (isClosed_equipotentialSet hK θ c t).isOpen_compl.connectedComponentIn
  have hV_sub_compl : V ⊆ (superlevelSet K θ c t)ᶜ := by
    have hdisj : Disjoint (equipotentialSet K θ c t)ᶜ (frontier (superlevelSet K θ c t)) := by
      rw [frontier_superlevelSet_eq hK θ c ht]
      exact disjoint_compl_left
    have hV_disj_fr : Disjoint V (frontier (superlevelSet K θ c t)) :=
      hdisj.mono_left (connectedComponentIn_subset _ _)
    rcases IsPreconnected.subset_interior_or_subset_compl_closure
        hV_conn.isPreconnected hV_disj_fr with h_in | h_out
    · exfalso
      have hzU : z ∈ superlevelSet K θ c t :=
        interior_subset (h_in (mem_connectedComponentIn hz_compl))
      have hzs : qrGreen K θ c z = s := hz
      have hzt : t < qrGreen K θ c z := hzU
      linarith
    · exact h_out.trans (compl_subset_compl.mpr subset_closure)
  obtain ⟨R_t, _, hRt_sub⟩ := exists_radius_subset_superlevelSet hK θ c t
  have hU_compl_bdd : Bornology.IsBounded (superlevelSet K θ c t)ᶜ := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R_t)).subset fun w hw ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    exact hw (hRt_sub hgt)
  exact ⟨hsub_V, hV_conn, hV_open, hU_compl_bdd.subset hV_sub_compl, hV_sub_compl⟩

/-- `ConnectedComponents` formulation of Lemma 4.4(c): for $0 < s < t$, every connected
component of $E_{K,\theta,c}(s)$ is contained in a bounded connected component of
$\mathbb{C} \setminus E_{K,\theta,c}(t)$. -/
theorem equipotentialSet_component_subset_bounded_component_compl
    {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (cc : ConnectedComponents ↥(equipotentialSet K θ c s)) :
    ∃ w ∈ (equipotentialSet K θ c t)ᶜ,
      let V := connectedComponentIn (equipotentialSet K θ c t)ᶜ w
      Subtype.val '' (ConnectedComponents.mk ⁻¹' {cc}) ⊆ V ∧
        IsConnected V ∧ IsOpen V ∧ Bornology.IsBounded V ∧
        V ⊆ (superlevelSet K θ c t)ᶜ := by
  obtain ⟨x₀, hx₀⟩ := ConnectedComponents.surjective_coe cc
  have hz_compl : x₀.1 ∈ (equipotentialSet K θ c t)ᶜ := by
    rw [mem_compl_iff, mem_equipotentialSet_iff]
    have hxs : qrGreen K θ c x₀.1 = s := x₀.2
    linarith
  have hcomp_eq : Subtype.val '' (ConnectedComponents.mk ⁻¹' {cc}) =
      Subtype.val '' connectedComponent x₀ := by
    ext z; simp only [mem_image, mem_preimage, mem_singleton_iff, ← hx₀,
      ConnectedComponents.coe_eq_coe']
  have hcomp_conn : IsPreconnected (Subtype.val '' (ConnectedComponents.mk ⁻¹' {cc})) := by
    rw [hcomp_eq]
    exact isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have hcomp_sub : Subtype.val '' (ConnectedComponents.mk ⁻¹' {cc}) ⊆
      connectedComponentIn (equipotentialSet K θ c s) x₀.1 :=
    hcomp_conn.subset_connectedComponentIn
      ⟨x₀, by rw [mem_preimage, mem_singleton_iff, hx₀], rfl⟩
      (by rintro _ ⟨x, _, rfl⟩; exact x.2)
  obtain ⟨hsub_V, hV_conn, hV_open, hV_bdd, hV_compl⟩ :=
    connectedComponentIn_equipotentialSet_subset_bounded_component_compl hK θ c hs hst x₀.2
  exact ⟨x₀.1, hz_compl, hcomp_sub.trans hsub_V, hV_conn, hV_open, hV_bdd, hV_compl⟩

end Papers.arxiv_2408_11256
