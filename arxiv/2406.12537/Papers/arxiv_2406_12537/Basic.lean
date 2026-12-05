module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, Pascal J.
   Thomas, "Lipschitzness of the width and diameter functions of convex bodies in $\mathbb
   R^n$", arXiv:2406.12537, https://arxiv.org/abs/2406.12537. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Geometry.Convex.Tomography.Diameter
public import PaperLib.Geometry.Sphere.ProjectiveDistance

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Basic Definitions and Facts for Width, Diameter, and Thickness of Convex Bodies

Formalizes Section 1 and the difference-quotient definitions of Section 2 of
Mushkarov, Nikolov, and Thomas (*Lipschitzness of the width and diameter functions of convex
bodies in $\mathbb{R}^n$*, `arXiv:2406.12537`):

* Directional width $w_K(u)$ (`dirWidth`) and directional diameter $d_K(u)$ (`dirDiam`) on the
  unit sphere $S^{n-1}$ (`Metric.sphere (0 : E) 1`), with $w_K$ and $d_K$ continuous on $S^{n-1}$
  and $d_K(u) \le w_K(u)$.
* Maximum diameter $\delta_K = \mathrm{diam}\,K = \max_{S^{n-1}} w_K = \max_{S^{n-1}} d_K$
  (`maxDiam`) and thickness $\omega_K = \min_{S^{n-1}} w_K = \min_{S^{n-1}} d_K$ (`thickness`),
  with $\omega_K > 0$ when $K$ has nonempty interior.
* Diametral chords (`IsDiametralChord`), parallel supporting hyperplanes
  (`HasParallelSupportingHyperplanesAt`), and double normal chords (`IsDoubleNormal`), including
  the characterization of diametral chords via parallel supporting hyperplanes and the double
  normal property at thickness $\omega_K$.
* Lipschitz constants $M_K = \sqrt{\delta_K^2 - \omega_K^2}$ (`widthLipConst`) and
  $N_K = \frac{\delta_K}{\omega_K}\sqrt{\delta_K^2 - \omega_K^2}$ (`diamLipConst`), projective
  difference quotients $\Delta w_K$, $\Delta d_K$ (`deltaWidth`, `deltaDiam`), and upper
  directional derivatives $w_K'$, $d_K'$ (`widthUpperDeriv`, `diamUpperDeriv`).

## Main declarations

* `Papers.arxiv_2406_12537.dirWidth`, `Papers.arxiv_2406_12537.dirDiam`,
  `Papers.arxiv_2406_12537.maxDiam`, `Papers.arxiv_2406_12537.thickness`.
* `Papers.arxiv_2406_12537.dirDiam_le_dirWidth`,
  `Papers.arxiv_2406_12537.continuousOn_sphere_dirDiam`,
  `Papers.arxiv_2406_12537.maxDiam_eq_sSup_dirWidth`,
  `Papers.arxiv_2406_12537.maxDiam_eq_sSup_dirDiam`,
  `Papers.arxiv_2406_12537.thickness_pos`,
  `Papers.arxiv_2406_12537.thickness_eq_sInf_dirDiam`.
* `Papers.arxiv_2406_12537.IsDiametralChord`,
  `Papers.arxiv_2406_12537.HasParallelSupportingHyperplanesAt`,
  `Papers.arxiv_2406_12537.IsDoubleNormal`,
  `Papers.arxiv_2406_12537.isDiametralChord_iff_hasParallelSupportingHyperplanesAt`,
  `Papers.arxiv_2406_12537.isDoubleNormal_of_isDiametralChord_of_eq_thickness`.
* `Papers.arxiv_2406_12537.widthLipConst`, `Papers.arxiv_2406_12537.diamLipConst`,
  `Papers.arxiv_2406_12537.deltaWidth`, `Papers.arxiv_2406_12537.deltaDiam`,
  `Papers.arxiv_2406_12537.widthUpperDeriv`, `Papers.arxiv_2406_12537.diamUpperDeriv`.

## Source correspondence

* `main.tex` (`arXiv:2406.12537`, Section 1, lines 69–135, and
  Section 2, lines 140–144, 180, 247):
  - Definition 1 (lines 83–94): `dirWidth`, `dirDiam`.
  - Section 1 properties (lines 96–126): `dirDiam_le_dirWidth`, `continuousOn_sphere_dirDiam`,
    `maxDiam_eq_sSup_dirWidth`, `maxDiam_eq_sSup_dirDiam`, `thickness_pos`,
    `thickness_eq_sInf_dirDiam`, `isDiametralChord_iff_hasParallelSupportingHyperplanesAt`,
    `isDoubleNormal_of_isDiametralChord_of_eq_thickness`, `widthLipConst`, `diamLipConst`.
  - Section 2 difference quotients and upper derivatives: `deltaWidth`, `deltaDiam`,
    `widthUpperDeriv`, `diamUpperDeriv`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2406_12537

/-! ### Private analytic and geometric helpers -/

private lemma unit_smul_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']

private lemma chordSet_nonempty {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ConvexBody E) (u : E) :
    {t : ℝ | 0 ≤ t ∧ ∃ x ∈ (K : Set E), x + t • u ∈ (K : Set E)}.Nonempty :=
  let ⟨x₀, hx₀⟩ := K.nonempty
  ⟨0, le_rfl, x₀, hx₀, by simpa using hx₀⟩

private lemma chordSet_bddAbove {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ConvexBody E) {u : E} (hu : u ≠ 0) :
    BddAbove {t : ℝ | 0 ≤ t ∧ ∃ x ∈ (K : Set E), x + t • u ∈ (K : Set E)} := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  refine ⟨Metric.diam (K : Set E) / ‖u‖, ?_⟩
  rintro t ⟨ht, x, hx, hy⟩
  rw [le_div_iff₀ hu_pos]
  calc t * ‖u‖ = ‖t • u‖ := by rw [norm_smul, Real.norm_of_nonneg ht]
    _ = dist (x + t • u) x := by rw [dist_eq_norm, add_sub_cancel_left]
    _ ≤ Metric.diam (K : Set E) := Metric.dist_le_diam_of_mem K.isBounded hy hx

private lemma exists_separating_unit_of_maximal_chord {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) {A B : E} (hA : A ∈ K) (hB : B ∈ K) (hAB : A ≠ B)
    (hmax : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ (K : Set E),
      x + t • (‖B - A‖⁻¹ • (B - A)) ∈ (K : Set E) → t ≤ ‖B - A‖) :
    ∃ v ∈ sphere (0 : E) 1,
      inner ℝ B v = K.innerSupportFun v ∧
      inner ℝ A (-v) = K.innerSupportFun (-v) ∧
      0 < inner ℝ (‖B - A‖⁻¹ • (B - A)) v := by
  let d : ℝ := ‖B - A‖
  have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hAB.symm)
  let u : E := d⁻¹ • (B - A)
  have hu_norm : ‖u‖ = 1 := unit_smul_norm (sub_ne_zero.mpr hAB.symm)
  have hBA_eq : B - A = d • u := by
    simp [u, d, smul_smul, mul_inv_cancel₀ hd_pos.ne']
  let D : Set E := (K : Set E) - (K : Set E)
  have hD_conv : Convex ℝ D := K.convex.sub K.convex
  have h0_int : (0 : E) ∈ interior D := by
    obtain ⟨z₀, hz₀⟩ := hK
    have hsub : (fun x ↦ x - z₀) '' interior (K : Set E) ⊆ D := by
      rintro _ ⟨x, hx, rfl⟩
      exact Set.sub_mem_sub (interior_subset hx) (interior_subset hz₀)
    have hopen : IsOpen ((fun x ↦ x - z₀) '' interior (K : Set E)) :=
      (Homeomorph.subRight z₀).isOpenMap _ isOpen_interior
    have hmem : (0 : E) ∈ (fun x ↦ x - z₀) '' interior (K : Set E) :=
      ⟨z₀, hz₀, sub_self z₀⟩
    exact interior_maximal hsub hopen hmem
  have hnot_int : d • u ∉ interior D := by
    intro hint
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (d • u) hint
    have hmem : (d + ε / 2) • u ∈ Metric.ball (d • u) ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_smul, add_sub_cancel_left, norm_smul, hu_norm,
        mul_one, Real.norm_of_nonneg (by positivity)]
      linarith
    obtain ⟨y, hy, x, hx, hxy⟩ := interior_subset (hball hmem)
    have hx' : x + (d + ε / 2) • u ∈ (K : Set E) := by
      have : x + (y - x) = y := add_sub_cancel x y
      rwa [← hxy, this]
    have hle := hmax (d + ε / 2) (by positivity) x hx hx'
    linarith
  obtain ⟨f, hf_lt⟩ := geometric_hahn_banach_point_open hD_conv.interior isOpen_interior hnot_int
  let w : E := -((InnerProductSpace.toDual ℝ E).symm f)
  have hf_eq : ∀ z : E, f z = -inner ℝ z w := fun z ↦ by
    have h1 : inner ℝ z ((InnerProductSpace.toDual ℝ E).symm f) = f z := by
      rw [real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply
    rw [← h1, show (InnerProductSpace.toDual ℝ E).symm f = -w by simp [w], inner_neg_right]
  have h0_lt : 0 < inner ℝ (d • u) w := by
    have h1 := hf_lt 0 h0_int
    rw [map_zero, hf_eq] at h1
    linarith
  have hw_ne : w ≠ 0 := by
    intro hw0
    rw [hw0, inner_zero_right] at h0_lt
    exact lt_irrefl 0 h0_lt
  let v : E := ‖w‖⁻¹ • w
  have hv_norm : v ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.mpr (unit_smul_norm hw_ne)
  have hpos_uv : 0 < inner ℝ u v := by
    rw [real_inner_smul_left] at h0_lt
    have h1 : 0 < inner ℝ u w := pos_of_mul_pos_right h0_lt hd_pos.le
    dsimp only [v]
    rw [real_inner_smul_right]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hw_ne)) h1
  have hle_D : ∀ z ∈ D, inner ℝ z v ≤ d * inner ℝ u v := by
    have hcl : D ⊆ closure (interior D) := by
      rw [hD_conv.closure_interior_eq_closure_of_nonempty_interior ⟨0, h0_int⟩]
      exact subset_closure
    intro z hz
    have hz_le : f (d • u) ≤ f z :=
      (isClosed_le continuous_const f.continuous).closure_subset_iff.mpr
        (fun x hx ↦ (hf_lt x hx).le) (hcl hz)
    rw [hf_eq, hf_eq] at hz_le
    have hzw : inner ℝ z w ≤ inner ℝ (d • u) w := by linarith
    have hdu : inner ℝ (d • u) v = d * inner ℝ u v := real_inner_smul_left u v d
    rw [← hdu]
    calc inner ℝ z v = ‖w‖⁻¹ * inner ℝ z w := by
          dsimp only [v]; exact real_inner_smul_right z w ‖w‖⁻¹
      _ ≤ ‖w‖⁻¹ * inner ℝ (d • u) w :=
          mul_le_mul_of_nonneg_left hzw (inv_nonneg.mpr (norm_nonneg w))
      _ = inner ℝ (d • u) v := by
          dsimp only [v]; exact (real_inner_smul_right (d • u) w ‖w‖⁻¹).symm
  have hsum : inner ℝ B v + inner ℝ A (-v) = d * inner ℝ u v := by
    rw [inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left, hBA_eq, real_inner_smul_left]
  have hleB : inner ℝ B v ≤ K.innerSupportFun v := K.inner_le_innerSupportFun v hB
  have hleA : inner ℝ A (-v) ≤ K.innerSupportFun (-v) := K.inner_le_innerSupportFun (-v) hA
  have hsup_le : K.innerSupportFun v + K.innerSupportFun (-v) ≤ d * inner ℝ u v := by
    obtain ⟨y₀, hy₀, hy₀_eq⟩ := K.exists_mem_inner_eq_innerSupportFun v
    obtain ⟨x₀, hx₀, hx₀_eq⟩ := K.exists_mem_inner_eq_innerSupportFun (-v)
    rw [← hy₀_eq, ← hx₀_eq, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]
    exact hle_D (y₀ - x₀) (Set.sub_mem_sub hy₀ hx₀)
  refine ⟨v, hv_norm, ?_, ?_, hpos_uv⟩ <;> linarith

/-! ### Directional width, directional diameter, maximum diameter, and thickness -/

section CoreDefinitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The directional width $w_K(u)$ of a convex body $K$ in direction $u$, equal for unit
vectors $u \in S^{n-1}$ to the distance between the two supporting hyperplanes of $K$ orthogonal
to $u$. -/
noncomputable def dirWidth (K : ConvexBody E) (u : E) : ℝ :=
  K.innerWidth u

/-- Definitional unfolding of `dirWidth`. -/
theorem dirWidth_def (K : ConvexBody E) (u : E) :
    dirWidth K u = K.innerWidth u := (rfl)

/-- Directional width is even: $w_K(-u) = w_K(u)$. -/
@[simp, grind =]
theorem dirWidth_neg (K : ConvexBody E) (u : E) :
    dirWidth K (-u) = dirWidth K u :=
  K.innerWidth_neg u

/-- Directional width is nonnegative. -/
theorem dirWidth_nonneg (K : ConvexBody E) (u : E) :
    0 ≤ dirWidth K u :=
  K.innerWidth_nonneg u

/-- Directional width is continuous on the ambient space. -/
theorem continuous_dirWidth (K : ConvexBody E) :
    Continuous (dirWidth K) :=
  K.continuous_innerWidth

/-- The two supporting hyperplanes of $K$ orthogonal to $u$, defined by
$\langle x, u \rangle = h_K(u)$ and $\langle x, u \rangle = -h_K(-u)$. -/
def supportHyperplanePos (K : ConvexBody E) (u : E) : Set E :=
  {x : E | inner ℝ x u = K.innerSupportFun u}

/-- The opposite supporting hyperplane $\{x \mid \langle x, u \rangle = -h_K(-u)\}$ of $K$
orthogonal to $u$. -/
def supportHyperplaneNeg (K : ConvexBody E) (u : E) : Set E :=
  {x : E | inner ℝ x u = -K.innerSupportFun (-u)}

/-- Every point of $K$ lies in the closed strip between `supportHyperplaneNeg K u` and
`supportHyperplanePos K u`. -/
theorem mem_strip_of_mem {K : ConvexBody E} (u : E) {x : E} (hx : x ∈ K) :
    -K.innerSupportFun (-u) ≤ inner ℝ x u ∧ inner ℝ x u ≤ K.innerSupportFun u := by
  refine ⟨?_, K.inner_le_innerSupportFun u hx⟩
  have h := K.inner_le_innerSupportFun (-u) hx
  rw [inner_neg_right] at h
  linarith

/-- For a unit vector $u \in S^{n-1}$, any points $A \in H_1(u)$ and $B \in H_2(u)$ satisfy
$w_K(u) = \langle A - B, u \rangle \le \|A - B\|$. -/
theorem dirWidth_eq_inner_sub_of_mem_supportHyperplane {K : ConvexBody E} {u A B : E}
    (hA : A ∈ supportHyperplanePos K u) (hB : B ∈ supportHyperplaneNeg K u) :
    dirWidth K u = inner ℝ (A - B) u := by
  rw [dirWidth_def, K.innerWidth_def, inner_sub_left, hA, hB]
  ring

/-- The directional diameter $d_K(u)$ of a convex body $K$ in direction $u$, defined as the
maximal length of a chord of $K$ parallel to $u$. -/
noncomputable def dirDiam (K : ConvexBody E) (u : E) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ ∃ x ∈ (K : Set E), x + t • u ∈ (K : Set E)}

/-- Definitional unfolding of `dirDiam`. -/
theorem dirDiam_def (K : ConvexBody E) (u : E) :
    dirDiam K u = sSup {t : ℝ | 0 ≤ t ∧ ∃ x ∈ (K : Set E), x + t • u ∈ (K : Set E)} := (rfl)

/-- Directional diameter is nonnegative. -/
theorem dirDiam_nonneg (K : ConvexBody E) (u : E) :
    0 ≤ dirDiam K u := by
  by_cases hu : u = 0
  · subst hu
    have heq : {t : ℝ | 0 ≤ t ∧ ∃ x ∈ (K : Set E), x + t • (0 : E) ∈ (K : Set E)} =
        Set.Ici 0 := by
      ext t
      simp only [Set.mem_ofPred_eq, smul_zero, add_zero, Set.mem_Ici, and_iff_left_iff_imp]
      exact fun _ ↦ let ⟨x, hx⟩ := K.nonempty; ⟨x, hx, hx⟩
    rw [dirDiam_def, heq, Real.sSup_of_not_bddAbove (not_bddAbove_Ici 0)]
  · exact le_csSup_of_le (chordSet_bddAbove K hu)
      ⟨le_rfl, K.nonempty.some, K.nonempty.some_mem, by simpa using K.nonempty.some_mem⟩ le_rfl

/-- Every chord $x, x + t u \in K$ with $t \ge 0$ satisfies $t \le d_K(u)$ when $u \ne 0$. -/
theorem le_dirDiam_of_mem {K : ConvexBody E} {u : E} (hu : u ≠ 0) {t : ℝ} (ht : 0 ≤ t)
    {x : E} (hx : x ∈ K) (hxt : x + t • u ∈ K) :
    t ≤ dirDiam K u :=
  le_csSup (chordSet_bddAbove K hu) ⟨ht, x, hx, hxt⟩

/-- For any nonzero direction $u \ne 0$, there exists a chord $[x, x + d_K(u) u] \subseteq K$
realizing the directional diameter $d_K(u)$. -/
theorem exists_chord_eq_dirDiam (K : ConvexBody E) {u : E} (hu : u ≠ 0) :
    ∃ x ∈ (K : Set E), x + dirDiam K u • u ∈ (K : Set E) := by
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ ∃ x ∈ (K : Set E), x + t • u ∈ (K : Set E)}
  have hS_ne : S.Nonempty := chordSet_nonempty K u
  have hS_bdd : BddAbove S := chordSet_bddAbove K hu
  let M : ℝ := Metric.diam (K : Set E) / ‖u‖
  let P : Set (E × E × ℝ) :=
    ((K : Set E) ×ˢ ((K : Set E) ×ˢ Set.Icc (0 : ℝ) M)) ∩
      {p : E × E × ℝ | p.2.1 = p.1 + p.2.2 • u}
  have hP_cpt : IsCompact P :=
    (K.isCompact.prod (K.isCompact.prod isCompact_Icc)).inter_right
      (isClosed_eq continuous_snd.fst
        (continuous_fst.add (continuous_snd.snd.smul continuous_const)))
  have hS_eq : S = (fun p : E × E × ℝ ↦ p.2.2) '' P := by
    ext t
    simp only [S, P, Set.mem_ofPred_eq, mem_image, mem_inter_iff, mem_prod, mem_Icc]
    refine ⟨fun ⟨ht, x, hx, hxt⟩ ↦
      ⟨(x, x + t • u, t), ⟨⟨hx, hxt, ht, le_csSup hS_bdd ⟨ht, x, hx, hxt⟩ |>.trans
        (csSup_le hS_ne fun s hs ↦ ?_)⟩, rfl⟩, rfl⟩, ?_⟩
    · rcases hs with ⟨hs0, a, ha, has⟩
      rw [le_div_iff₀ (norm_pos_iff.mpr hu)]
      calc s * ‖u‖ = ‖s • u‖ := by rw [norm_smul, Real.norm_of_nonneg hs0]
        _ = dist (a + s • u) a := by rw [dist_eq_norm, add_sub_cancel_left]
        _ ≤ Metric.diam (K : Set E) := Metric.dist_le_diam_of_mem K.isBounded has ha
    · rintro ⟨⟨x, y, t'⟩, ⟨⟨hx, hy, ht, _⟩, hxy⟩, rfl⟩
      exact ⟨ht, x, hx, hxy ▸ hy⟩
  have hS_cpt : IsCompact S := hS_eq ▸ hP_cpt.image continuous_snd.snd
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := hS_cpt.exists_isMaxOn hS_ne continuousOn_id
  have ht₀_eq : t₀ = dirDiam K u :=
    le_antisymm (le_csSup hS_bdd ht₀_mem) (csSup_le hS_ne fun t ht ↦ ht₀_max ht)
  obtain ⟨_, x, hx, hxt⟩ := ht₀_mem
  exact ⟨x, hx, ht₀_eq ▸ hxt⟩

/-- Directional diameter is even on unit vectors: $d_K(-u) = d_K(u)$. -/
@[simp, grind =]
theorem dirDiam_neg (K : ConvexBody E) (u : E) :
    dirDiam K (-u) = dirDiam K u := by
  by_cases hu : u = 0
  · simp [hu]
  have hneg : -u ≠ 0 := neg_ne_zero.mpr hu
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx, hxt⟩ := exists_chord_eq_dirDiam K hneg
    have h1 : (x + dirDiam K (-u) • (-u)) + dirDiam K (-u) • u = x := by
      rw [smul_neg, add_assoc, neg_add_cancel, add_zero]
    exact le_dirDiam_of_mem hu (dirDiam_nonneg K (-u)) hxt (by simpa [h1] using hx)
  · obtain ⟨x, hx, hxt⟩ := exists_chord_eq_dirDiam K hu
    have h1 : (x + dirDiam K u • u) + dirDiam K u • (-u) = x := by
      rw [smul_neg, add_assoc, add_neg_cancel, add_zero]
    exact le_dirDiam_of_mem hneg (dirDiam_nonneg K u) hxt (by simpa [h1] using hx)

/-- On the unit sphere $S^{n-1}$, directional diameter never exceeds directional width:
$d_K(u) \le w_K(u)$. -/
theorem dirDiam_le_dirWidth (K : ConvexBody E) {u : E} (hu : u ∈ sphere (0 : E) 1) :
    dirDiam K u ≤ dirWidth K u := by
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
  obtain ⟨x, hx, hxt⟩ := exists_chord_eq_dirDiam K hu_ne
  have h1 := K.inner_le_innerSupportFun u hxt
  have h2 := K.inner_le_innerSupportFun (-u) hx
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow,
    mul_one] at h1
  rw [inner_neg_right] at h2
  rw [dirWidth_def, K.innerWidth_def]
  linarith

/-- On the unit sphere $S^{n-1}$, directional diameter never exceeds metric diameter. -/
theorem dirDiam_le_diam (K : ConvexBody E) {u : E} (hu : u ∈ sphere (0 : E) 1) :
    dirDiam K u ≤ Metric.diam (K : Set E) :=
  (dirDiam_le_dirWidth K hu).trans ((K.innerWidth_le_maxWidth hu).trans_eq K.maxWidth_eq_diam)

/-- For a convex body $K$ with nonempty interior, the directional diameter $d_K$ is continuous on
the unit sphere $S^{n-1}$. -/
theorem continuousOn_sphere_dirDiam {K : ConvexBody E} (hK : (interior (K : Set E)).Nonempty) :
    ContinuousOn (dirDiam K) (sphere (0 : E) 1) := by
  rw [Metric.continuousOn_iff]
  intro u hu ε hε
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
  obtain ⟨z₀, hz₀⟩ := hK
  have hlower : ∃ δ₁ > 0, ∀ v ∈ sphere (0 : E) 1,
      dist v u < δ₁ → dirDiam K u - ε < dirDiam K v := by
    by_cases hd0 : dirDiam K u = 0
    · exact ⟨1, zero_lt_one, fun v _ _ ↦ by linarith [dirDiam_nonneg K v]⟩
    · have hd_pos : 0 < dirDiam K u := lt_of_le_of_ne (dirDiam_nonneg K u) (Ne.symm hd0)
      obtain ⟨x, hx, hxt⟩ := exists_chord_eq_dirDiam K hu_ne
      let t₁ : ℝ := max (dirDiam K u - ε / 2) (dirDiam K u / 2)
      have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (half_pos hd_pos) (le_max_right _ _)
      have ht₁_lt : t₁ < dirDiam K u := max_lt (by linarith) (half_lt_self hd_pos)
      let lam : ℝ := t₁ / dirDiam K u
      have hlam_pos : 0 < lam := div_pos ht₁_pos hd_pos
      have hlam_lt : lam < 1 := (div_lt_one hd_pos).mpr ht₁_lt
      let y₁ : E := (1 - lam) • z₀ + lam • (x + dirDiam K u • u)
      have hy₁_int : y₁ ∈ interior (K : Set E) := by
        obtain ⟨r₀, hr₀, hball₀⟩ := (Metric.isOpen_iff (α := E)).mp isOpen_interior z₀ hz₀
        have h1m : 0 < 1 - lam := sub_pos.mpr hlam_lt
        have hsub_ball : Metric.ball y₁ ((1 - lam) * r₀) ⊆ (K : Set E) := by
          intro y hy
          let z' : E := z₀ + (1 - lam)⁻¹ • (y - y₁)
          have hz'_mem : z' ∈ (K : Set E) := interior_subset (hball₀ (by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr h1m.le), inv_mul_lt_iff₀ h1m, ← dist_eq_norm]
            exact Metric.mem_ball.mp hy))
          have hy_eq : y = (1 - lam) • z' + lam • (x + dirDiam K u • u) := by
            dsimp only [z', y₁]
            rw [smul_add, smul_smul, mul_inv_cancel₀ h1m.ne', one_smul]
            abel
          rw [hy_eq]
          exact K.convex hz'_mem hxt h1m.le hlam_pos.le (sub_add_cancel 1 lam)
        exact interior_maximal hsub_ball Metric.isOpen_ball (Metric.mem_ball_self (mul_pos h1m hr₀))
      obtain ⟨r, hr_pos, hball⟩ := (Metric.isOpen_iff (α := E)).mp isOpen_interior y₁ hy₁_int
      let x₁ : E := (1 - lam) • z₀ + lam • x
      have hx₁_mem : x₁ ∈ K :=
        K.convex (interior_subset hz₀) hx (sub_nonneg.mpr hlam_lt.le) hlam_pos.le
          (sub_add_cancel 1 lam)
      refine ⟨r / t₁, div_pos hr_pos ht₁_pos, fun v hv hvu ↦ ?_⟩
      have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv
      have hdiff : (x₁ + t₁ • v) - y₁ = t₁ • (v - u) := by
        have hlam_d : lam * dirDiam K u = t₁ := div_mul_cancel₀ t₁ hd_pos.ne'
        dsimp only [x₁, y₁]
        rw [smul_add, smul_smul, hlam_d, smul_sub]
        abel
      have hmem_ball : x₁ + t₁ • v ∈ Metric.ball y₁ r := by
        rw [Metric.mem_ball, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg ht₁_pos.le,
          ← dist_eq_norm]
        exact (mul_lt_mul_of_pos_left hvu ht₁_pos).trans_eq (mul_div_cancel₀ r ht₁_pos.ne')
      have hle := le_dirDiam_of_mem hv_ne ht₁_pos.le hx₁_mem (interior_subset (hball hmem_ball))
      have hlt_t₁ : dirDiam K u - ε < t₁ :=
        lt_of_lt_of_le (by linarith) (le_max_left _ _)
      linarith
  have hupper : ∃ δ₂ > 0, ∀ v ∈ sphere (0 : E) 1,
      dist v u < δ₂ → dirDiam K v < dirDiam K u + ε := by
    by_contra! hno
    have hseq : ∀ n : ℕ, ∃ v ∈ sphere (0 : E) 1,
        dist v u < (1 : ℝ) / (n + 1) ∧ dirDiam K u + ε ≤ dirDiam K v :=
      fun n ↦ hno (1 / (n + 1)) (by positivity)
    choose v hv_sph hv_dist hv_ge using hseq
    have hx_ex : ∀ n : ℕ, ∃ x ∈ (K : Set E), x + dirDiam K (v n) • v n ∈ (K : Set E) :=
      fun n ↦ exists_chord_eq_dirDiam K (fun h ↦ by have hs := hv_sph n; simp [h] at hs)
    choose x hx_mem hxt_mem using hx_ex
    let tseq : ℕ → ℝ := fun n ↦ dirDiam K (v n)
    have htseq_mem : ∀ n, tseq n ∈ Set.Icc (0 : ℝ) (Metric.diam (K : Set E)) :=
      fun n ↦ ⟨dirDiam_nonneg K (v n), dirDiam_le_diam K (hv_sph n)⟩
    obtain ⟨t₀, ht₀_mem, φ, hφ_mono, htφ⟩ :=
      isCompact_Icc.tendsto_subseq htseq_mem
    obtain ⟨x₀, hx₀_mem, ψ, hψ_mono, hxψ⟩ :=
      K.isCompact.tendsto_subseq (fun n ↦ hx_mem (φ n))
    have hv_tendsto : Tendsto v atTop (nhds u) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ (hv_dist n).trans ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      have hN' : 1 < η * (n + 1 : ℝ) := by
        have := (div_lt_iff₀ hη).mp (hN.trans_le (Nat.cast_le.mpr hn))
        linarith
      linarith
    have hcomp_mono : StrictMono (φ ∘ ψ) := hφ_mono.comp hψ_mono
    have ht_sub : Tendsto (fun k ↦ tseq (φ (ψ k))) atTop (nhds t₀) :=
      htφ.comp hψ_mono.tendsto_atTop
    have hv_sub : Tendsto (fun k ↦ v (φ (ψ k))) atTop (nhds u) :=
      hv_tendsto.comp hcomp_mono.tendsto_atTop
    have hlim_mem : x₀ + t₀ • u ∈ (K : Set E) :=
      K.isClosed.mem_of_tendsto (hxψ.add (ht_sub.smul hv_sub))
        (Filter.Eventually.of_forall fun k ↦ hxt_mem (φ (ψ k)))
    have ht₀_le : t₀ ≤ dirDiam K u := le_dirDiam_of_mem hu_ne ht₀_mem.1 hx₀_mem hlim_mem
    have ht₀_ge : dirDiam K u + ε ≤ t₀ :=
      ge_of_tendsto ht_sub (Filter.Eventually.of_forall fun k ↦ hv_ge (φ (ψ k)))
    linarith
  obtain ⟨δ₁, hδ₁, h1⟩ := hlower
  obtain ⟨δ₂, hδ₂, h2⟩ := hupper
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v hv hvu ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [h1 v hv (lt_of_lt_of_le hvu (min_le_left _ _))],
    by linarith [h2 v hv (lt_of_lt_of_le hvu (min_le_right _ _))]⟩

/-- The maximum diameter $\delta_K := \mathrm{diam}\,K$ of a convex body $K$. -/
noncomputable def maxDiam (K : ConvexBody E) : ℝ :=
  Metric.diam (K : Set E)

/-- Definitional unfolding of `maxDiam`. -/
theorem maxDiam_def (K : ConvexBody E) :
    maxDiam K = Metric.diam (K : Set E) := (rfl)

/-- Maximum diameter is nonnegative. -/
theorem maxDiam_nonneg (K : ConvexBody E) :
    0 ≤ maxDiam K :=
  Metric.diam_nonneg

/-- Maximum diameter equals the supremum of directional widths over $S^{n-1}$:
$\delta_K = \sup_{u \in S^{n-1}} w_K(u)$. -/
theorem maxDiam_eq_sSup_dirWidth (K : ConvexBody E) :
    maxDiam K = sSup (dirWidth K '' sphere (0 : E) 1) := by
  rw [maxDiam_def, ← K.maxWidth_eq_diam, K.maxWidth_def]
  rfl

/-- Maximum diameter equals the supremum of directional diameters over $S^{n-1}$:
$\delta_K = \sup_{u \in S^{n-1}} d_K(u)$. -/
theorem maxDiam_eq_sSup_dirDiam [Nontrivial E] (K : ConvexBody E) :
    maxDiam K = sSup (dirDiam K '' sphere (0 : E) 1) := by
  have hs_ne : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have hbdd : BddAbove (dirDiam K '' sphere (0 : E) 1) :=
    ⟨maxDiam K, by rintro _ ⟨u, hu, rfl⟩; exact dirDiam_le_diam K hu⟩
  refine le_antisymm ?_
    (csSup_le (hs_ne.image (dirDiam K)) fun _ ⟨u, hu, h⟩ ↦ h ▸ dirDiam_le_diam K hu)
  obtain ⟨p, hp_mem, hp_max⟩ := (K.isCompact.prod K.isCompact).exists_isMaxOn
    (K.nonempty.prod K.nonempty) continuous_dist.continuousOn
  rcases mem_prod.mp hp_mem with ⟨hx, hy⟩
  have hdiam_eq : maxDiam K = dist p.1 p.2 :=
    le_antisymm (Metric.diam_le_of_forall_dist_le dist_nonneg
      fun a ha b hb ↦ hp_max (mk_mem_prod ha hb)) (Metric.dist_le_diam_of_mem K.isBounded hx hy)
  by_cases heq : p.1 = p.2
  · rw [hdiam_eq, heq, dist_self]
    obtain ⟨u₀, hu₀⟩ := hs_ne
    exact (dirDiam_nonneg K u₀).trans (le_csSup hbdd ⟨u₀, hu₀, rfl⟩)
  · let u : E := ‖p.2 - p.1‖⁻¹ • (p.2 - p.1)
    have hu_sph : u ∈ sphere (0 : E) 1 :=
      mem_sphere_zero_iff_norm.mpr (unit_smul_norm (sub_ne_zero.mpr (Ne.symm heq)))
    have hxt : p.1 + dist p.1 p.2 • u = p.2 := by
      have hd : 0 < dist p.1 p.2 := dist_pos.mpr heq
      rw [dist_eq_norm, norm_sub_rev] at hd ⊢
      simp [u, smul_smul, mul_inv_cancel₀ hd.ne']
    rw [hdiam_eq]
    exact (le_dirDiam_of_mem (fun h ↦ by simp [h] at hu_sph) dist_nonneg hx
      (by simpa [hxt] using hy)).trans (le_csSup hbdd ⟨u, hu_sph, rfl⟩)

/-- The thickness $\omega_K := \inf_{u \in S^{n-1}} w_K(u)$ of a convex body $K$. -/
noncomputable def thickness (K : ConvexBody E) : ℝ :=
  sInf (dirWidth K '' sphere (0 : E) 1)

/-- Definitional unfolding of `thickness`. -/
theorem thickness_def (K : ConvexBody E) :
    thickness K = sInf (dirWidth K '' sphere (0 : E) 1) := (rfl)

/-- For every unit vector $u \in S^{n-1}$, $\omega_K \le w_K(u)$. -/
theorem thickness_le_dirWidth (K : ConvexBody E) {u : E} (hu : u ∈ sphere (0 : E) 1) :
    thickness K ≤ dirWidth K u :=
  csInf_le ⟨0, by rintro _ ⟨v, _, rfl⟩; exact dirWidth_nonneg K v⟩ ⟨u, hu, rfl⟩

/-- Thickness is nonnegative. -/
theorem thickness_nonneg (K : ConvexBody E) :
    0 ≤ thickness K := by
  by_cases hs : (sphere (0 : E) 1).Nonempty
  · exact le_csInf (hs.image (dirWidth K)) (by rintro _ ⟨u, _, rfl⟩; exact dirWidth_nonneg K u)
  · rw [thickness_def, not_nonempty_iff_eq_empty.mp hs, image_empty, Real.sInf_empty]

/-- Thickness is at most maximum diameter: $\omega_K \le \delta_K$. -/
theorem thickness_le_maxDiam [Nontrivial E] (K : ConvexBody E) :
    thickness K ≤ maxDiam K := by
  obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty (x := (0 : E)) (r := (1 : ℝ))).mpr zero_le_one
  exact (thickness_le_dirWidth K hu).trans
    ((K.innerWidth_le_maxWidth hu).trans_eq K.maxWidth_eq_diam)

/-- If $K$ has nonempty interior, then $\omega_K > 0$. -/
theorem thickness_pos [Nontrivial E] {K : ConvexBody E} (hK : (interior (K : Set E)).Nonempty) :
    0 < thickness K := by
  obtain ⟨x₀, hx₀⟩ := hK
  obtain ⟨r, hr_pos, hball⟩ := (Metric.isOpen_iff (α := E)).mp isOpen_interior x₀ hx₀
  have hsub : Metric.closedBall x₀ (r / 2 : ℝ) ⊆ (K : Set E) := fun y hy ↦
    interior_subset (hball (Metric.closedBall_subset_ball (x := x₀) (half_lt_self hr_pos) hy))
  have hs : (sphere (0 : E) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  have hle : r ≤ thickness K := by
    refine le_csInf (hs.image (dirWidth K)) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have hmem_pos : x₀ + (r / 2 : ℝ) • u ∈ (K : Set E) := hsub (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm, mul_one,
        Real.norm_of_nonneg (by positivity)])
    have hmem_neg : x₀ - (r / 2 : ℝ) • u ∈ (K : Set E) := hsub (by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hu_norm,
        mul_one, Real.norm_of_nonneg (by positivity)])
    have h1 := K.inner_le_innerSupportFun u hmem_pos
    have h2 := K.inner_le_innerSupportFun (-u) hmem_neg
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow,
      mul_one] at h1
    rw [inner_neg_right, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm,
      one_pow, mul_one] at h2
    rw [dirWidth_def, K.innerWidth_def]
    linarith
  linarith

/-- In finite dimension, $\omega_K = \min_{u \in S^{n-1}} w_K(u)$ is attained on $S^{n-1}$. -/
theorem exists_mem_sphere_dirWidth_eq_thickness [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) :
    ∃ u ∈ sphere (0 : E) 1, dirWidth K u = thickness K := by
  have hs_ne : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hs_ne
    (continuous_dirWidth K).continuousOn
  exact ⟨u, hu, le_antisymm (le_csInf (hs_ne.image (dirWidth K)) fun _ ⟨v, hv, h⟩ ↦ h ▸ hmin hv)
    (thickness_le_dirWidth K hu)⟩

/-- Thickness equals the infimum of directional diameters over $S^{n-1}$:
$\omega_K = \inf_{u \in S^{n-1}} d_K(u)$. -/
theorem thickness_eq_sInf_dirDiam [FiniteDimensional ℝ E] [Nontrivial E] {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) :
    thickness K = sInf (dirDiam K '' sphere (0 : E) 1) := by
  have hs_ne : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have hbdd : BddBelow (dirDiam K '' sphere (0 : E) 1) :=
    ⟨0, by rintro _ ⟨v, _, rfl⟩; exact dirDiam_nonneg K v⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hs_ne
      (continuousOn_sphere_dirDiam hK)
    have hinf_eq : sInf (dirDiam K '' sphere (0 : E) 1) = dirDiam K u₀ :=
      le_antisymm (csInf_le hbdd ⟨u₀, hu₀, rfl⟩)
        (le_csInf (hs_ne.image (dirDiam K)) fun _ ⟨v, hv, h⟩ ↦ h ▸ hmin hv)
    rw [hinf_eq]
    have hu₀_norm : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀
    have hu₀_ne : u₀ ≠ 0 := fun h ↦ by simp [h] at hu₀_norm
    obtain ⟨A, hA, hB_mem⟩ := exists_chord_eq_dirDiam K hu₀_ne
    let d : ℝ := dirDiam K u₀
    have hd_pos : 0 < d := by
      obtain ⟨x₀, hx₀⟩ := hK
      obtain ⟨r, hr_pos, hball⟩ := (Metric.isOpen_iff (α := E)).mp isOpen_interior x₀ hx₀
      have hsub : Metric.closedBall x₀ (r / 2 : ℝ) ⊆ (K : Set E) := fun y hy ↦
        interior_subset (hball (Metric.closedBall_subset_ball (x := x₀) (half_lt_self hr_pos) hy))
      have hm1 : x₀ - (r / 2 : ℝ) • u₀ ∈ (K : Set E) := hsub (by
        rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          hu₀_norm, mul_one, Real.norm_of_nonneg (by positivity)])
      have hm2 : (x₀ - (r / 2 : ℝ) • u₀) + r • u₀ ∈ (K : Set E) := by
        have heq : (x₀ - (r / 2 : ℝ) • u₀) + r • u₀ = x₀ + (r / 2 : ℝ) • u₀ := by
          rw [sub_eq_add_neg, add_assoc, ← neg_smul, ← add_smul]
          congr 2
          ring
        rw [heq]
        exact hsub (by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu₀_norm,
            mul_one, Real.norm_of_nonneg (by positivity)])
      exact hr_pos.trans_le (le_dirDiam_of_mem hu₀_ne hr_pos.le hm1 hm2)
    let B : E := A + d • u₀
    have hAB : A ≠ B := fun h ↦ by
      have h0 : d • u₀ = 0 := by
        have := congrArg (· - A) h
        simpa [B] using this.symm
      rcases smul_eq_zero.mp h0 with hd0 | hu0
      · exact hd_pos.ne' hd0
      · exact hu₀_ne hu0
    have hd_norm : ‖B - A‖ = d := by
      rw [show B - A = d • u₀ by simp [B], norm_smul, hu₀_norm, mul_one,
        Real.norm_of_nonneg hd_pos.le]
    have hu_eq : ‖B - A‖⁻¹ • (B - A) = u₀ := by
      rw [hd_norm, show B - A = d • u₀ by simp [B], smul_smul, inv_mul_cancel₀ hd_pos.ne',
        one_smul]
    obtain ⟨v, hv_sph, hvB, hvA, _⟩ :=
      exists_separating_unit_of_maximal_chord hK hA hB_mem hAB fun t ht x hx hxt ↦ by
        have hxt' : x + t • u₀ ∈ (K : Set E) := by rwa [← hu_eq]
        rw [hd_norm]
        exact le_dirDiam_of_mem hu₀_ne ht hx hxt'
    have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv_sph
    have hw_le : dirWidth K v ≤ d := by
      rw [dirWidth_def, K.innerWidth_def, ← hvB, ← hvA, inner_neg_right, ← sub_eq_add_neg,
        ← inner_sub_left]
      exact (le_abs_self _).trans ((abs_real_inner_le_norm (B - A) v).trans
        (by rw [hd_norm, hv_norm, mul_one]))
    exact (thickness_le_dirWidth K hv_sph).trans hw_le
  · obtain ⟨u, hu, hu_eq⟩ := exists_mem_sphere_dirWidth_eq_thickness K
    rw [← hu_eq]
    exact (csInf_le hbdd ⟨u, hu, rfl⟩).trans (dirDiam_le_dirWidth K hu)

/-! ### Diametral chords and double normals -/

/-- A chord $[AB]$ of $K$ ($A \ne B$) is *diametral* if $|AB| = d_K(\overrightarrow{AB}/|AB|)$. -/
def IsDiametralChord (K : ConvexBody E) (A B : E) : Prop :=
  A ∈ K ∧ B ∈ K ∧ A ≠ B ∧ ‖B - A‖ = dirDiam K (‖B - A‖⁻¹ • (B - A))

/-- $K$ admits parallel supporting hyperplanes at $A$ and $B$ (with outer normals $v$ and $-v$ for
some unit vector $v \in S^{n-1}$). -/
def HasParallelSupportingHyperplanesAt (K : ConvexBody E) (A B : E) : Prop :=
  ∃ v ∈ sphere (0 : E) 1,
    inner ℝ B v = K.innerSupportFun v ∧ inner ℝ A (-v) = K.innerSupportFun (-v)

/-- A chord $[AB]$ of $K$ ($A \ne B$) is a *double normal* if $K$ admits supporting hyperplanes at
$A$ and $B$ orthogonal to $AB$. -/
def IsDoubleNormal (K : ConvexBody E) (A B : E) : Prop :=
  A ∈ K ∧ B ∈ K ∧ A ≠ B ∧
    let u := ‖B - A‖⁻¹ • (B - A)
    inner ℝ B u = K.innerSupportFun u ∧ inner ℝ A (-u) = K.innerSupportFun (-u)

/-- Characterization of diametral chords: for $A, B \in K$ with $A \ne B$, $[AB]$ is a
diametral chord if and only if $K$ admits parallel supporting hyperplanes at $A$ and $B$. -/
theorem isDiametralChord_iff_hasParallelSupportingHyperplanesAt [CompleteSpace E]
    {K : ConvexBody E} (hK : (interior (K : Set E)).Nonempty) {A B : E}
    (hA : A ∈ K) (hB : B ∈ K) (hAB : A ≠ B) :
    IsDiametralChord K A B ↔ HasParallelSupportingHyperplanesAt K A B := by
  have : Nontrivial E := ⟨⟨A, B, hAB⟩⟩
  let d : ℝ := ‖B - A‖
  have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hAB.symm)
  let u : E := d⁻¹ • (B - A)
  have hu_norm : ‖u‖ = 1 := unit_smul_norm (sub_ne_zero.mpr hAB.symm)
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
  refine ⟨fun hdiam ↦ ?_, fun ⟨v, hv_sph, hvB, hvA⟩ ↦ ?_⟩
  · obtain ⟨_, _, _, hlen⟩ := hdiam
    obtain ⟨v, hv_sph, hvB, hvA, _⟩ :=
      exists_separating_unit_of_maximal_chord hK hA hB hAB fun t ht x hx hxt ↦ by
        rw [hlen]
        exact le_dirDiam_of_mem hu_ne ht hx hxt
    exact ⟨v, hv_sph, hvB, hvA⟩
  · refine ⟨hA, hB, hAB, le_antisymm ?_ ?_⟩
    · have hxt : A + d • u ∈ (K : Set E) := by
        have : d • u = B - A := by simp [u, d, smul_smul, mul_inv_cancel₀ hd_pos.ne']
        rwa [this, add_sub_cancel]
      exact le_dirDiam_of_mem hu_ne hd_pos.le hA hxt
    · obtain ⟨x, hx, hxt⟩ := exists_chord_eq_dirDiam K hu_ne
      have h1 : inner ℝ (x + dirDiam K u • u) v ≤ inner ℝ B v :=
        hvB ▸ K.inner_le_innerSupportFun v hxt
      have h2 : inner ℝ x (-v) ≤ inner ℝ A (-v) :=
        hvA ▸ K.inner_le_innerSupportFun (-v) hx
      have hBA : inner ℝ (B - A) v = d * inner ℝ u v := by
        rw [show B - A = d • u by simp [u, d, smul_smul, mul_inv_cancel₀ hd_pos.ne'],
          real_inner_smul_left]
      have hpos_uv : 0 < inner ℝ u v := by
        have hsum : d * inner ℝ u v = inner ℝ B v + inner ℝ A (-v) := by
          rw [inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left, hBA]
        have hw_pos : 0 < dirWidth K v :=
          (thickness_pos hK).trans_le (thickness_le_dirWidth K hv_sph)
        rw [dirWidth_def, K.innerWidth_def, ← hvB, ← hvA] at hw_pos
        exact pos_of_mul_pos_right (hsum ▸ hw_pos) hd_pos.le
      rw [inner_add_left, real_inner_smul_left] at h1
      simp only [inner_neg_right] at h2 hvA
      rw [inner_sub_left] at hBA
      have hmul : dirDiam K u * inner ℝ u v ≤ d * inner ℝ u v := by linarith
      exact le_of_mul_le_mul_right hmul hpos_uv

/-- If $[AB]$ is a diametral chord of length $\omega_K$, then $[AB]$ is a double normal chord. -/
theorem isDoubleNormal_of_isDiametralChord_of_eq_thickness [CompleteSpace E] {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) {A B : E}
    (hdiam : IsDiametralChord K A B) (hthick : ‖B - A‖ = thickness K) :
    IsDoubleNormal K A B := by
  obtain ⟨hA, hB, hAB, hlen⟩ := hdiam
  obtain ⟨v, hv_sph, hvB, hvA⟩ :=
    (isDiametralChord_iff_hasParallelSupportingHyperplanesAt hK hA hB hAB).mp
      ⟨hA, hB, hAB, hlen⟩
  let d : ℝ := ‖B - A‖
  have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hAB.symm)
  let u : E := d⁻¹ • (B - A)
  have hu_norm : ‖u‖ = 1 := unit_smul_norm (sub_ne_zero.mpr hAB.symm)
  have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv_sph
  have hBA : B - A = d • u := by simp [u, d, smul_smul, mul_inv_cancel₀ hd_pos.ne']
  have hw_eq : dirWidth K v = d * inner ℝ u v := by
    rw [dirWidth_def, K.innerWidth_def, ← hvB, ← hvA, inner_neg_right, ← sub_eq_add_neg,
      ← inner_sub_left, hBA, real_inner_smul_left]
  have hw_ge : d ≤ dirWidth K v := by
    dsimp only [d]
    rw [hthick]
    exact thickness_le_dirWidth K hv_sph
  have hinner_ge : 1 ≤ inner ℝ u v := by
    nlinarith [hw_eq, hw_ge]
  have hinner_le : inner ℝ u v ≤ 1 := by
    calc inner ℝ u v ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
      _ = 1 := by rw [hu_norm, hv_norm, mul_one]
  have huv_eq : u = v := by
    have hsq : ‖u - v‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hu_norm, hv_norm]
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  refine ⟨hA, hB, hAB, ?_⟩
  dsimp only [u] at huv_eq
  rw [huv_eq]
  exact ⟨hvB, hvA⟩

/-! ### Lipschitz constants, projective difference quotients, and upper derivatives -/

/-- The width Lipschitz constant $M_K = \sqrt{\delta_K^2 - \omega_K^2}$. -/
noncomputable def widthLipConst (K : ConvexBody E) : ℝ :=
  Real.sqrt (maxDiam K ^ 2 - thickness K ^ 2)

/-- Definitional unfolding of `widthLipConst`. -/
theorem widthLipConst_def (K : ConvexBody E) :
    widthLipConst K = Real.sqrt (maxDiam K ^ 2 - thickness K ^ 2) := (rfl)

/-- Width Lipschitz constant is nonnegative. -/
theorem widthLipConst_nonneg (K : ConvexBody E) :
    0 ≤ widthLipConst K :=
  Real.sqrt_nonneg _

/-- The diameter Lipschitz constant
$N_K = \frac{\delta_K}{\omega_K}\sqrt{\delta_K^2 - \omega_K^2}$. -/
noncomputable def diamLipConst (K : ConvexBody E) : ℝ :=
  (maxDiam K / thickness K) * Real.sqrt (maxDiam K ^ 2 - thickness K ^ 2)

/-- Definitional unfolding of `diamLipConst`. -/
theorem diamLipConst_def (K : ConvexBody E) :
    diamLipConst K = (maxDiam K / thickness K) * Real.sqrt (maxDiam K ^ 2 - thickness K ^ 2) :=
  (rfl)

/-- Diameter Lipschitz constant is nonnegative. -/
theorem diamLipConst_nonneg (K : ConvexBody E) :
    0 ≤ diamLipConst K :=
  mul_nonneg (div_nonneg (maxDiam_nonneg K) (thickness_nonneg K)) (Real.sqrt_nonneg _)

/-- For a body of constant width $w$, $M_K = 0$ and $N_K = 0$. -/
theorem widthLipConst_eq_zero_of_hasConstantWidth [CompleteSpace E] [Nontrivial E]
    {K : ConvexBody E} {w : ℝ} (hw : K.HasConstantWidth w) :
    widthLipConst K = 0 ∧ diamLipConst K = 0 := by
  have hall := K.hasConstantWidth_iff_forall_innerWidth.mp hw
  have hs_ne : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have himg : dirWidth K '' sphere (0 : E) 1 = {w} := by
    ext y
    simp only [mem_image, mem_sphere_zero_iff_norm, mem_singleton_iff]
    exact ⟨fun ⟨u, hu, hy⟩ ↦ hy ▸ hall u hu,
      fun hy ↦ let ⟨u, hu⟩ := hs_ne
        ⟨u, mem_sphere_zero_iff_norm.mp hu,
          by rw [hy, dirWidth_def, hall u (mem_sphere_zero_iff_norm.mp hu)]⟩⟩
  have hmax : maxDiam K = w := by rw [maxDiam_eq_sSup_dirWidth, himg, csSup_singleton]
  have hmin : thickness K = w := by rw [thickness_def, himg, csInf_singleton]
  simp [widthLipConst_def, diamLipConst_def, hmax, hmin]

/-- Projective difference quotient $\Delta w_K(u, v) = \frac{|w_K(u) - w_K(v)|}{\rho(u, v)}$. -/
noncomputable def deltaWidth (K : ConvexBody E) (u v : E) : ℝ :=
  |dirWidth K u - dirWidth K v| / Metric.projSphereDist u v

/-- Definitional unfolding of `deltaWidth`. -/
theorem deltaWidth_def (K : ConvexBody E) (u v : E) :
    deltaWidth K u v = |dirWidth K u - dirWidth K v| / Metric.projSphereDist u v := (rfl)

/-- Projective difference quotient $\Delta d_K(u, v) = \frac{|d_K(u) - d_K(v)|}{\rho(u, v)}$. -/
noncomputable def deltaDiam (K : ConvexBody E) (u v : E) : ℝ :=
  |dirDiam K u - dirDiam K v| / Metric.projSphereDist u v

/-- Definitional unfolding of `deltaDiam`. -/
theorem deltaDiam_def (K : ConvexBody E) (u v : E) :
    deltaDiam K u v = |dirDiam K u - dirDiam K v| / Metric.projSphereDist u v := (rfl)

/-- Upper directional derivative $w_K'(u) = \limsup_{u', u'' \to u} \Delta w_K(u', u'')$ along
off-diagonal non-antipodal pairs on the unit sphere. -/
noncomputable def widthUpperDeriv (K : ConvexBody E) (u : E) : ℝ :=
  Filter.limsup (fun p : E × E ↦ deltaWidth K p.1 p.2)
    (nhdsWithin (u, u) (Metric.sphereOffAntipodalPairs E))

/-- Definitional unfolding of `widthUpperDeriv`. -/
theorem widthUpperDeriv_def (K : ConvexBody E) (u : E) :
    widthUpperDeriv K u = Filter.limsup (fun p : E × E ↦ deltaWidth K p.1 p.2)
      (nhdsWithin (u, u) (Metric.sphereOffAntipodalPairs E)) := (rfl)

/-- Upper directional derivative $d_K'(u) = \limsup_{u', u'' \to u} \Delta d_K(u', u'')$ along
off-diagonal non-antipodal pairs on the unit sphere. -/
noncomputable def diamUpperDeriv (K : ConvexBody E) (u : E) : ℝ :=
  Filter.limsup (fun p : E × E ↦ deltaDiam K p.1 p.2)
    (nhdsWithin (u, u) (Metric.sphereOffAntipodalPairs E))

/-- Definitional unfolding of `diamUpperDeriv`. -/
theorem diamUpperDeriv_def (K : ConvexBody E) (u : E) :
    diamUpperDeriv K u = Filter.limsup (fun p : E × E ↦ deltaDiam K p.1 p.2)
      (nhdsWithin (u, u) (Metric.sphereOffAntipodalPairs E)) := (rfl)

end CoreDefinitions

end Papers.arxiv_2406_12537
