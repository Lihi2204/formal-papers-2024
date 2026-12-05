module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. S. Podkorytov, "Homotopy similarity of
   maps. Maps of the circle", arXiv:2406.02526, https://arxiv.org/abs/2406.02526. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.CWComplex.Classical.Finite
public import Mathlib.Topology.MetricSpace.Basic

import PaperLib.Topology.CWComplex.SubcomplexLattice
import Mathlib.Topology.TietzeExtension
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic
import TauCeti.Topology.CWComplex.Classical.Sphere.Basic

/-!
# Finite Hausdorff CW Complexes are Euclidean Neighborhood Retracts

This module proves under standard Lean axioms that every finite CW complex in a Hausdorff ambient
space is a Euclidean neighborhood retract (ENR, Hatcher, *Algebraic Topology*, Theorem A.7).

Starting from the empty base, we induct on the number of cells of a relatively finite subcomplex
by stripping a cell of maximal dimension `d`, transporting the closed cube cell
`closedBall (0 : Fin d → ℝ) 1` to the Euclidean ball `closedBall (0 : EuclideanSpace ℝ (Fin d)) 1`
via `ContinuousLinearEquiv.unitBallHomeomorph`, extending the attaching map radially using the
Tietze extension theorem, and constructing an explicit open neighborhood retraction in
`EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) × ℝ`.

## Main declarations

- `Papers.arxiv_2406_02526.HasEuclideanNeighborhoodRetract`,
  `Papers.arxiv_2406_02526.hasEuclideanNeighborhoodRetract_def`: predicate asserting that a
  topological space embeds as a closed subspace of some `EuclideanSpace ℝ (Fin M)` with a
  continuous retraction from an open neighborhood.
- `Papers.arxiv_2406_02526.hasEuclideanNeighborhoodRetract_of_finite_cwComplex`: every finite
  CW complex in a Hausdorff ambient space is a Euclidean neighborhood retract.
- `Papers.arxiv_2406_02526.hasEuclideanNeighborhoodRetract_unitCircle`: non-vacuity witness on
  the unit circle `S¹ ⊆ EuclideanSpace ℝ (Fin 2)` equipped with `TauCeti.sphereCWComplex`.

## Source correspondence

- Source file: `sim-1.tex` (`arXiv:2406.02526`), finite-CW ENR
  step underlying the open-cover reduction invoked in §10 (`\cite[Corollary~6.2]{sim}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Metric Set Topology Topology.RelCWComplex

namespace Papers.arxiv_2406_02526

/-! ### 1. Euclidean Neighborhood Retracts and Cell Attachment -/

/-- A topological space `K` is a Euclidean neighborhood retract (ENR) if it admits a closed
embedding into `EuclideanSpace ℝ (Fin M)` whose range is a retract of an open neighborhood `O`. -/
def HasEuclideanNeighborhoodRetract (K : Type*) [TopologicalSpace K] : Prop :=
  ∃ (M : ℕ) (emb : K → EuclideanSpace ℝ (Fin M)) (O : Set (EuclideanSpace ℝ (Fin M)))
    (ret : C(O, K)),
    Topology.IsClosedEmbedding emb ∧ IsOpen O ∧
      ∃ hsub : range emb ⊆ O, ∀ k : K, ret ⟨emb k, hsub ⟨k, rfl⟩⟩ = k

theorem hasEuclideanNeighborhoodRetract_def (K : Type*) [TopologicalSpace K] :
    HasEuclideanNeighborhoodRetract K ↔
      ∃ (M : ℕ) (emb : K → EuclideanSpace ℝ (Fin M)) (O : Set (EuclideanSpace ℝ (Fin M)))
        (ret : C(O, K)),
        Topology.IsClosedEmbedding emb ∧ IsOpen O ∧
          ∃ hsub : range emb ⊆ O, ∀ k : K, ret ⟨emb k, hsub ⟨k, rfl⟩⟩ = k :=
  Iff.rfl

private lemma hasEuclideanNeighborhoodRetract_of_isEmpty (K : Type*) [TopologicalSpace K]
    [IsEmpty K] : HasEuclideanNeighborhoodRetract K :=
  ⟨0, isEmptyElim, ∅, ⟨fun x ↦ False.elim x.2, continuous_of_discreteTopology⟩,
    { eq_induced := Subsingleton.elim _ _, injective := fun k ↦ isEmptyElim k
      isClosed_range := by
        convert isClosed_empty; exact eq_empty_of_forall_notMem fun _ ⟨k, _⟩ ↦ isEmptyElim k },
    isOpen_empty, by rintro _ ⟨k, -⟩; exact isEmptyElim k, fun k ↦ isEmptyElim k⟩

private lemma hasEuclideanNeighborhoodRetract_of_homeomorph {K L : Type*}
    [TopologicalSpace K] [TopologicalSpace L] (e : K ≃ₜ L)
    (hK : HasEuclideanNeighborhoodRetract K) : HasEuclideanNeighborhoodRetract L := by
  obtain ⟨M, emb, O, ret, hemb, hO, hsub, hret⟩ := hK
  refine ⟨M, emb ∘ e.symm, O, (e : C(K, L)).comp ret, hemb.comp e.symm.isClosedEmbedding, hO,
    fun _ ⟨l, hl⟩ ↦ hl ▸ hsub ⟨e.symm l, rfl⟩, fun l ↦ by simp [hret (e.symm l)]⟩

private lemma hasEuclideanNeighborhoodRetract_of_normedSpace {K : Type*} [TopologicalSpace K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (emb : K → E) (O : Set E) (ret : C(O, K))
    (hemb : Topology.IsClosedEmbedding emb) (hO : IsOpen O)
    (hsub : range emb ⊆ O) (hret : ∀ k : K, ret ⟨emb k, hsub ⟨k, rfl⟩⟩ = k) :
    HasEuclideanNeighborhoodRetract K := by
  let M := Module.finrank ℝ E
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin M) := ContinuousLinearEquiv.ofFinrankEq (by simp [M])
  let O' : Set (EuclideanSpace ℝ (Fin M)) := L.symm ⁻¹' O
  have hsub' : range (L ∘ emb) ⊆ O' := by rintro _ ⟨k, rfl⟩; simpa [O'] using hsub ⟨k, rfl⟩
  let toO : C(O', O) := ⟨fun x ↦ ⟨L.symm x.1, x.2⟩,
    (L.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨M, L ∘ emb, O', ret.comp toO, L.toHomeomorph.isClosedEmbedding.comp hemb,
    hO.preimage L.symm.continuous, hsub', fun k ↦ ?_⟩
  change ret ⟨L.symm (L (emb k)), _⟩ = k; simpa using hret k

/-- Radial clamping of a vector `w` in a normed space to the closed ball of radius `max 0 r`. -/
private def clampBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) (w : E) : E :=
  if ‖w‖ ≤ max 0 r then w else (max 0 r / ‖w‖) • w

private lemma norm_clampBall_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (w : E) : ‖clampBall r w‖ ≤ max 0 r := by
  rw [clampBall]; split_ifs with h; · exact h
  have hw : 0 < ‖w‖ := (le_max_left 0 r).trans_lt (not_le.1 h)
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg (le_max_left 0 r) hw.le), div_mul_cancel₀ _ hw.ne']

private lemma clampBall_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} {w : E} (h : ‖w‖ ≤ r) : clampBall r w = w :=
  ite_eq_left_iff.2 fun hnot ↦ absurd (h.trans (le_max_right 0 r)) hnot

private lemma continuous_clampBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous (fun p : ℝ × E ↦ clampBall p.1 p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨r₀, w₀⟩
  by_cases hr₀ : r₀ ≤ 0
  · have h0 : clampBall r₀ w₀ = 0 :=
      norm_le_zero_iff.1 (by simpa [max_eq_left hr₀] using norm_clampBall_le r₀ w₀)
    rw [ContinuousAt, h0, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun p : ℝ × E ↦ max 0 p.1) (fun _ ↦ norm_nonneg _)
      (fun p ↦ by simpa using norm_clampBall_le p.1 p.2) ?_
    simpa [max_eq_left hr₀] using
      ((continuous_const.max continuous_fst : Continuous fun p : ℝ × E ↦ max 0 p.1).continuousAt
        (x := (r₀, w₀))).tendsto
  · push Not at hr₀; by_cases hw₀ : w₀ = 0
    · subst hw₀
      have hopen : IsOpen {p : ℝ × E | ‖p.2‖ < p.1} :=
        isOpen_lt (continuous_norm.comp continuous_snd) continuous_fst
      refine continuous_snd.continuousAt.congr (Filter.EventuallyEq.symm ?_)
      filter_upwards [hopen.mem_nhds (by simpa using hr₀)] with p hp
      exact clampBall_eq_self (le_of_lt hp)
    · have heq : (fun p : ℝ × E ↦ clampBall p.1 p.2) =ᶠ[𝓝 (r₀, w₀)]
          (fun p : ℝ × E ↦ min 1 (max 0 p.1 / ‖p.2‖) • p.2) := by
        filter_upwards [(isOpen_compl_singleton.preimage continuous_snd).mem_nhds hw₀] with p hp
        have hpos : 0 < ‖p.2‖ := norm_pos_iff.2 hp
        rw [clampBall]; split_ifs with hle
        · simp [min_eq_left ((one_le_div hpos).2 hle)]
        · simp [min_eq_right ((div_le_one hpos).2 (le_of_lt (not_le.1 hle)))]
      have hdiv : ContinuousAt (fun p : ℝ × E ↦ max 0 p.1 / ‖p.2‖) (r₀, w₀) :=
        (continuous_const.max continuous_fst).continuousAt.div
          (continuous_norm.comp continuous_snd).continuousAt (norm_ne_zero_iff.2 hw₀)
      exact ContinuousAt.congr
        ((continuousAt_const.min hdiv).smul continuous_snd.continuousAt) heq.symm

private lemma hasEuclideanNeighborhoodRetract_of_attach_zero
    {Q : Type*} [TopologicalSpace Q] [CompactSpace Q] [T2Space Q]
    (X₀ : Set Q) (hX₀ : IsClosed X₀) (hENR₀ : HasEuclideanNeighborhoodRetract X₀)
    (q₀ : Q) (hq₀ : q₀ ∉ X₀) (hcov : ∀ q : Q, q ∈ X₀ ∨ q = q₀) :
    HasEuclideanNeighborhoodRetract Q := by
  classical
  obtain ⟨p, emb₀, O₀, ret₀, hemb₀, hO₀, hsub₀, hret₀⟩ := hENR₀
  let Ep := EuclideanSpace ℝ (Fin p)
  let emb : Q → Ep × ℝ := fun q ↦ if h : q ∈ X₀ then (emb₀ ⟨q, h⟩, 0) else (0, 1)
  have hemb_cont : Continuous emb := by
    rw [← continuousOn_univ, ← show X₀ ∪ {q₀} = univ from eq_univ_of_forall hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hX₀ isClosed_singleton
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (hemb₀.continuous.prodMk continuous_const : Continuous (fun q : X₀ ↦
        (emb₀ q, (0 : ℝ)))).congr fun q ↦ by simp [Set.domRestrict_apply, emb]
    · exact (continuousOn_const (c := ((0 : Ep), (1 : ℝ)))).congr fun q hq ↦ by
        have hq' : q = q₀ := hq; simp [emb, hq', hq₀]
  have hemb_inj : Function.Injective emb := by
    intro q₁ q₂ h; dsimp only [emb] at h; split_ifs at h with h₁ h₂ h₂
    · exact congrArg Subtype.val (hemb₀.injective (Prod.mk.inj h).1)
    · exact absurd (Prod.mk.inj h).2 zero_ne_one
    · exact absurd (Prod.mk.inj h).2.symm zero_ne_one
    · exact ((hcov q₁).resolve_left h₁).trans ((hcov q₂).resolve_left h₂).symm
  let O₁ : Set (Ep × ℝ) := O₀ ×ˢ Iio (1 / 2 : ℝ)
  let O₂ : Set (Ep × ℝ) := univ ×ˢ Ioi (1 / 2 : ℝ)
  let O : Set (Ep × ℝ) := O₁ ∪ O₂
  have hO₁ : IsOpen O₁ := hO₀.prod isOpen_Iio
  have hO₂ : IsOpen O₂ := isOpen_univ.prod isOpen_Ioi
  have hsub : range emb ⊆ O := by
    rintro _ ⟨q, rfl⟩; by_cases hq : q ∈ X₀
    · exact Or.inl ⟨by simpa [emb, hq] using hsub₀ ⟨⟨q, hq⟩, rfl⟩, by simp [emb, hq]⟩
    · exact Or.inr ⟨mem_univ _, by simp [emb, hq]; norm_num⟩
  let retFun : O → Q := fun z ↦
    if hz : z.1 ∈ O₁ then (ret₀ ⟨z.1.1, hz.1⟩ : Q) else q₀
  have hret_cont : Continuous retFun := by
    rw [continuous_iff_continuousAt]; intro z; rcases z.2 with hz₁ | hz₂
    · let toO₀ : O → O₀ := fun w ↦ if hw : w.1 ∈ O₁ then ⟨w.1.1, hw.1⟩ else ⟨z.1.1, hz₁.1⟩
      have hmem : {w : O | w.1 ∈ O₁} ∈ 𝓝 z := (hO₁.preimage continuous_subtype_val).mem_nhds hz₁
      have hev : retFun =ᶠ[𝓝 z] fun w : O ↦ (ret₀ (toO₀ w) : Q) := by
        filter_upwards [hmem] with w hw; simp [retFun, toO₀, hw]
      have harg : ContinuousAt toO₀ z := by
        rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
        have hev2 : ((↑) ∘ toO₀ : O → Ep) =ᶠ[𝓝 z] (fun w : O ↦ w.1.1) := by
          filter_upwards [hmem] with w hw; simp [toO₀, hw]
        exact (continuous_fst.comp continuous_subtype_val).continuousAt.congr hev2.symm
      exact (continuous_subtype_val.continuousAt.comp
        (ret₀.continuous.continuousAt.comp harg)).congr hev.symm
    · have hev : retFun =ᶠ[𝓝 z] fun _ ↦ q₀ := by
        filter_upwards [(hO₂.preimage continuous_subtype_val).mem_nhds hz₂] with w hw
        have hnot : w.1 ∉ O₁ := fun h1 ↦ by linarith [mem_Iio.1 h1.2, mem_Ioi.1 hw.2]
        simp [retFun, hnot]
      exact continuousAt_const.congr hev.symm
  refine hasEuclideanNeighborhoodRetract_of_normedSpace emb O ⟨retFun, hret_cont⟩
    (hemb_cont.isClosedEmbedding hemb_inj) (hO₁.union hO₂) hsub fun q ↦ ?_
  change (if hz : emb q ∈ O₁ then (ret₀ ⟨(emb q).1, (mem_prod.1 hz).1⟩ : Q) else q₀) = q
  split_ifs with hz <;> by_cases hq : q ∈ X₀
  · have heq : (⟨(emb q).1, (mem_prod.1 hz).1⟩ : O₀) =
        ⟨emb₀ ⟨q, hq⟩, hsub₀ ⟨⟨q, hq⟩, rfl⟩⟩ := by ext; simp [emb, hq]
    rw [heq]; exact congrArg Subtype.val (hret₀ ⟨q, hq⟩)
  · exfalso; linarith [show (1 : ℝ) < 1 / 2 by simpa [emb, hq] using mem_Iio.1 (mem_prod.1 hz).2]
  · exfalso; exact hz ⟨by simpa [emb, hq] using hsub₀ ⟨⟨q, hq⟩, rfl⟩, by simp [emb, hq]⟩
  · exact ((hcov q).resolve_left hq).symm

private lemma norm_inv_smul_mem_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

private lemma continuousAt_unitSphereVec {Z : Type*} [TopologicalSpace Z] {d : ℕ} (hd : 0 < d)
    {v : Z → EuclideanSpace ℝ (Fin d)} {z₀ : Z} (hv : Continuous v) (hv₀ : v z₀ ≠ 0) :
    let : NeZero d := ⟨hd.ne'⟩
    let s₀ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      ⟨EuclideanSpace.single 0 1, by rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
    ContinuousAt (fun z ↦ if hz : v z = 0 then s₀
      else ⟨‖v z‖⁻¹ • v z, norm_inv_smul_mem_sphere hz⟩) z₀ := by
  intro _ s₀
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
  have hev : (fun z ↦ ((if hz : v z = 0 then s₀ else
      ⟨‖v z‖⁻¹ • v z, norm_inv_smul_mem_sphere hz⟩ :
        sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : EuclideanSpace ℝ (Fin d))) =ᶠ[𝓝 z₀]
      fun z ↦ ‖v z‖⁻¹ • v z := by
    filter_upwards [(isOpen_compl_singleton.preimage hv).mem_nhds hv₀] with z hz
    have hz' : v z ≠ 0 := hz; split_ifs with h0; exacts [absurd h0 hz', rfl]
  exact (((continuous_norm.comp hv).continuousAt.inv₀ (norm_ne_zero_iff.2 hv₀)).smul
    hv.continuousAt).congr hev.symm

/-- Radial extension of a continuous map `ψ : S^{d-1} → E_p` to the closed unit ball `D^d`. -/
private def radialExt {d p : ℕ}
    (ψ : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, EuclideanSpace ℝ (Fin p)))
    (y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) : EuclideanSpace ℝ (Fin p) :=
  if hy : y.1 = 0 then 0 else ‖y.1‖ • ψ ⟨‖y.1‖⁻¹ • y.1, norm_inv_smul_mem_sphere hy⟩

private lemma radialExt_of_mem_sphere {d p : ℕ}
    (ψ : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, EuclideanSpace ℝ (Fin p)))
    (y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hy : y.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    radialExt ψ y = ψ ⟨y.1, hy⟩ := by
  have hnorm : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.1 hy
  rw [radialExt]; split_ifs with h0
  exacts [absurd h0 (fun h ↦ by simp [h] at hnorm), by simp [hnorm]]

private lemma continuous_radialExt {d p : ℕ} (hd : 0 < d)
    (ψ : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, EuclideanSpace ℝ (Fin p))) :
    Continuous (radialExt ψ) := by
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨Cψ, hCψ⟩ :=
    (isCompact_iff_isCompact_univ.1 (isCompact_sphere 0 1)).exists_bound_of_continuousOn
      ψ.continuous.continuousOn
  rw [continuous_iff_continuousAt]; intro y₀
  by_cases hy₀ : y₀.1 = 0
  · rw [ContinuousAt, show radialExt ψ y₀ = 0 by simp [radialExt, hy₀],
      tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero
      (g := fun y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ ‖y.1‖ * max 0 Cψ)
      (fun _ ↦ norm_nonneg _) (fun y ↦ ?_) ?_
    · rw [sub_zero, radialExt]; split_ifs
      · simp [mul_nonneg (norm_nonneg y.1) (le_max_left 0 Cψ)]
      · rw [norm_smul, norm_norm]
        exact mul_le_mul_of_nonneg_left ((hCψ _ (mem_univ _)).trans (le_max_right 0 Cψ))
          (norm_nonneg _)
    · have hc : Continuous (fun y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          ‖y.1‖ * max 0 Cψ) := (continuous_norm.comp continuous_subtype_val).mul continuous_const
      simpa [hy₀] using (hc.continuousAt (x := y₀)).tendsto
  · let s₀ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      ⟨EuclideanSpace.single 0 1, by rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
    let unitProj : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 →
        sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := fun y ↦
      if hy : y.1 = 0 then s₀ else ⟨‖y.1‖⁻¹ • y.1, norm_inv_smul_mem_sphere hy⟩
    have hev : radialExt ψ =ᶠ[𝓝 y₀] fun y ↦ ‖y.1‖ • ψ (unitProj y) := by
      filter_upwards [(isOpen_compl_singleton.preimage continuous_subtype_val).mem_nhds hy₀]
        with y hy
      have hy' : y.1 ≠ 0 := hy; dsimp only [radialExt, unitProj]; split_ifs with h0
      exacts [absurd h0 hy', rfl]
    exact (((continuous_norm.comp continuous_subtype_val).continuousAt.smul
      (ψ.continuous.continuousAt.comp
        (continuousAt_unitSphereVec hd continuous_subtype_val hy₀)))).congr hev.symm

/-- Auxiliary proximity functional `g(u, v, t)` along the collar of an attached `d`-cell. -/
private def coneG {d p : ℕ}
    (ψ : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, EuclideanSpace ℝ (Fin p)))
    (z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  if hv : z.2.1 = 0 then 0
  else max 0 (‖z.2.1‖ - ‖z.1 - max 0 (1 - z.2.2) • ψ ⟨‖z.2.1‖⁻¹ • z.2.1,
    norm_inv_smul_mem_sphere hv⟩‖ - max 0 (z.2.2 - 2 * ‖z.2.1‖))

private lemma coneG_nonneg {d p : ℕ}
    (ψ : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, EuclideanSpace ℝ (Fin p)))
    (z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) × ℝ) : 0 ≤ coneG ψ z := by
  rw [coneG]; split_ifs; exacts [le_rfl, le_max_left _ _]

private lemma coneG_le_norm {d p : ℕ}
    (ψ : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, EuclideanSpace ℝ (Fin p)))
    (z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) × ℝ) : coneG ψ z ≤ ‖z.2.1‖ := by
  rw [coneG]; split_ifs with hv
  · simp [hv]
  · refine max_le (norm_nonneg _) ?_
    linarith [norm_nonneg (z.1 - max 0 (1 - z.2.2) • ψ ⟨‖z.2.1‖⁻¹ • z.2.1,
      norm_inv_smul_mem_sphere hv⟩), le_max_left 0 (z.2.2 - 2 * ‖z.2.1‖)]

private lemma continuous_coneG {d p : ℕ} (hd : 0 < d)
    (ψ : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, EuclideanSpace ℝ (Fin p))) :
    Continuous (coneG ψ) := by
  have : NeZero d := ⟨hd.ne'⟩
  let cv : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ z.2.1
  have hcv : Continuous cv := continuous_fst.comp continuous_snd
  have hct : Continuous (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) × ℝ ↦
      z.2.2) := continuous_snd.comp continuous_snd
  rw [continuous_iff_continuousAt]; intro z₀
  by_cases hv₀ : z₀.2.1 = 0
  · rw [ContinuousAt, show coneG ψ z₀ = 0 by simp [coneG, hv₀], tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun z ↦ ‖z.2.1‖) (fun _ ↦ norm_nonneg _) (fun z ↦ ?_) ?_
    · rw [sub_zero, Real.norm_of_nonneg (coneG_nonneg ψ z)]; exact coneG_le_norm ψ z
    · exact tendsto_norm_zero.comp (hv₀ ▸ (hcv.continuousAt (x := z₀)).tendsto)
  · let s₀ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      ⟨EuclideanSpace.single 0 1, by rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
    let unitV : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) × ℝ →
        sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := fun z ↦
      if hv : cv z = 0 then s₀ else ⟨‖cv z‖⁻¹ • cv z, norm_inv_smul_mem_sphere hv⟩
    have hev : coneG ψ =ᶠ[𝓝 z₀] fun z ↦
        max 0 (‖z.2.1‖ - ‖z.1 - max 0 (1 - z.2.2) • ψ (unitV z)‖ -
          max 0 (z.2.2 - 2 * ‖z.2.1‖)) := by
      filter_upwards [(isOpen_compl_singleton.preimage hcv).mem_nhds hv₀] with z hz
      have hz' : z.2.1 ≠ 0 := hz; dsimp only [coneG, unitV, cv]; split_ifs with h0
      exacts [absurd h0 hz', rfl]
    have hunit := continuousAt_unitSphereVec hd hcv hv₀
    have hterm1 : ContinuousAt (fun z ↦ ‖z.1 - max 0 (1 - z.2.2) • ψ (unitV z)‖) z₀ :=
      continuous_norm.continuousAt.comp (continuous_fst.continuousAt.sub
        ((continuous_const.max (continuous_const.sub hct)).continuousAt.smul
          (ψ.continuous.continuousAt.comp hunit)))
    have hterm2 : ContinuousAt (fun z ↦ max 0 (z.2.2 - 2 * ‖z.2.1‖)) z₀ :=
      (continuous_const.max
        (hct.sub (continuous_const.mul (continuous_norm.comp hcv)))).continuousAt
    exact ContinuousAt.congr
      (continuousAt_const.max (((continuous_norm.comp hcv).continuousAt.sub hterm1).sub hterm2))
      hev.symm

/-- Collar height coordinate `τ(u, v, t) ∈ [0, 1]` used in the positive-dimension ENR retraction. -/
private def coneTau {d p : ℕ}
    (ψ : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, EuclideanSpace ℝ (Fin p)))
    (z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  min 1 (max 0 (min z.2.2 (2 * coneG ψ z + 3 * max 0 z.2.2 * max 0 (2 * z.2.2 - 1))))

private lemma continuous_coneTau {d p : ℕ} (hd : 0 < d)
    (ψ : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, EuclideanSpace ℝ (Fin p))) :
    Continuous (coneTau ψ) := by
  have ct : Continuous (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) × ℝ ↦
      z.2.2) := continuous_snd.comp continuous_snd
  exact continuous_const.min (continuous_const.max (ct.min
    ((continuous_const.mul (continuous_coneG hd ψ)).add
      (((continuous_const.mul (continuous_const.max ct)).mul
        (continuous_const.max ((continuous_const.mul ct).sub continuous_const)))))))

private lemma coneTau_nonneg {d p : ℕ}
    (ψ : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, EuclideanSpace ℝ (Fin p)))
    (z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) × ℝ) : 0 ≤ coneTau ψ z :=
  le_min zero_le_one (le_max_left _ _)

private lemma coneTau_le_one {d p : ℕ}
    (ψ : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, EuclideanSpace ℝ (Fin p)))
    (z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) × ℝ) : coneTau ψ z ≤ 1 :=
  min_le_left _ _

private lemma coneTau_on_cell {d p : ℕ}
    (ψ : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, EuclideanSpace ℝ (Fin p)))
    (y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    coneTau ψ (radialExt ψ y, (1 - ‖y.1‖) • y.1, 1 - ‖y.1‖) = 1 - ‖y.1‖ := by
  set t : ℝ := 1 - ‖y.1‖
  have ht0 : 0 ≤ t := sub_nonneg.2 (mem_closedBall_zero_iff.1 y.2)
  have ht1 : t ≤ 1 := sub_le_self 1 (norm_nonneg y.1)
  have hnorm_y : ‖y.1‖ = 1 - t := by ring
  by_cases hy0 : y.1 = 0
  · have ht_eq1 : t = 1 := by simp [t, hy0]
    simp only [coneTau, coneG, hy0, smul_zero, ↓reduceDIte, ht_eq1]; norm_num
  · by_cases ht_zero : t = 0
    · simp [coneTau, ht_zero]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
      have hv_ne : t • y.1 ≠ 0 := smul_ne_zero ht_pos.ne' hy0
      have hunit_eq : (⟨‖t • y.1‖⁻¹ • (t • y.1), norm_inv_smul_mem_sphere hv_ne⟩ :
          sphere (0 : EuclideanSpace ℝ (Fin d)) 1) =
          ⟨‖y.1‖⁻¹ • y.1, norm_inv_smul_mem_sphere hy0⟩ := by
        apply Subtype.ext; change ‖t • y.1‖⁻¹ • (t • y.1) = ‖y.1‖⁻¹ • y.1
        rw [norm_smul, Real.norm_of_nonneg ht0, mul_inv, smul_smul]; congr 1
        field_simp [ht_pos.ne', norm_ne_zero_iff.2 hy0]
      have hu_diff : radialExt ψ y - max 0 (1 - t) •
          ψ ⟨‖t • y.1‖⁻¹ • (t • y.1), norm_inv_smul_mem_sphere hv_ne⟩ = 0 := by
        rw [hunit_eq, max_eq_right (sub_nonneg.2 ht1)]; dsimp only [radialExt]; split_ifs
        rw [← hnorm_y, sub_self]
      have hg_val : coneG ψ (radialExt ψ y, t • y.1, t) =
          max 0 (t * (1 - t) - max 0 (t - 2 * (t * (1 - t)))) := by
        dsimp only [coneG]; split_ifs with h0
        exacts [absurd h0 hv_ne, by rw [hu_diff, norm_zero, sub_zero, norm_smul,
          Real.norm_of_nonneg ht0, hnorm_y]]
      change min 1 (max 0 (min t (2 * coneG ψ (radialExt ψ y, t • y.1, t) +
        3 * max 0 t * max 0 (2 * t - 1)))) = t
      rw [hg_val, max_eq_right ht0]
      have hmin_t : min t (2 * max 0 (t * (1 - t) - max 0 (t - 2 * (t * (1 - t)))) +
          3 * t * max 0 (2 * t - 1)) = t := by
        apply min_eq_left
        rcases le_or_gt t (1 / 2) with hhalf | hhalf
        · rw [max_eq_left (by nlinarith : t - 2 * (t * (1 - t)) ≤ 0), sub_zero,
            max_eq_right (mul_nonneg ht0 (sub_nonneg.2 ht1)),
            max_eq_left (by linarith : 2 * t - 1 ≤ 0)]; nlinarith
        · rw [max_eq_right (by nlinarith : 0 ≤ t - 2 * (t * (1 - t))),
            max_eq_right (by linarith : 0 ≤ 2 * t - 1)]
          rcases le_or_gt t (2 / 3) with htwo | htwo
          · rw [max_eq_right (by nlinarith : 0 ≤ t * (1 - t) - (t - 2 * (t * (1 - t))))]; linarith
          · rw [max_eq_left (by nlinarith : t * (1 - t) - (t - 2 * (t * (1 - t))) ≤ 0)]; nlinarith
      rw [hmin_t, max_eq_right ht0, min_eq_right ht1]

private lemma continuousAt_clampBall_comp {Z E : Type*} [TopologicalSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : Z → ℝ} {w : Z → E} {z₀ : Z}
    (hr : ContinuousAt r z₀) (hw : ContinuousAt w z₀) :
    ContinuousAt (fun z ↦ clampBall (r z) (w z)) z₀ :=
  Continuous.continuousAt continuous_clampBall |>.comp (hr.prodMk hw)

/-- Radial coordinate map `y(u, v, t) ∈ closedBall 0 1` used when `τ(u, v, t) > 0`. -/
private def coneBallCoord {d p : ℕ}
    (ψ : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, EuclideanSpace ℝ (Fin p)))
    (z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) × ℝ) :
    closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  let τ := coneTau ψ z
  let y₁ : EuclideanSpace ℝ (Fin d) := if z.2.1 = 0 then 0 else (1 - τ) • (‖z.2.1‖⁻¹ • z.2.1)
  let y₂ : EuclideanSpace ℝ (Fin d) := clampBall (1 - τ) (τ⁻¹ • z.2.1)
  let lam : ℝ := min 1 (max 0 (4 * (τ - 1 / 2)))
  refine ⟨(1 - lam) • y₁ + lam • y₂, mem_closedBall_zero_iff.2 ?_⟩
  have hτ1 : τ ≤ 1 := coneTau_le_one ψ z
  have hlam0 : 0 ≤ lam := le_min zero_le_one (le_max_left _ _)
  have hlam1 : lam ≤ 1 := min_le_left _ _
  have hy₁ : ‖y₁‖ ≤ 1 - τ := by
    dsimp only [y₁]; split_ifs with hv; · simp [hτ1]
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hτ1),
      mem_sphere_zero_iff_norm.1 (norm_inv_smul_mem_sphere hv), mul_one]
  have hy₂ : ‖y₂‖ ≤ 1 - τ := by
    simpa [y₂, max_eq_right (sub_nonneg.2 hτ1)] using norm_clampBall_le (1 - τ) (τ⁻¹ • z.2.1)
  calc ‖(1 - lam) • y₁ + lam • y₂‖
      ≤ ‖(1 - lam) • y₁‖ + ‖lam • y₂‖ := norm_add_le _ _
    _ = (1 - lam) * ‖y₁‖ + lam * ‖y₂‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hlam1), Real.norm_of_nonneg hlam0]
    _ ≤ (1 - lam) * (1 - τ) + lam * (1 - τ) := by gcongr
    _ = 1 - τ := by ring
    _ ≤ 1 := by linarith [coneTau_nonneg ψ z]

private lemma coneBallCoord_on_cell {d p : ℕ}
    (ψ : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, EuclideanSpace ℝ (Fin p)))
    (y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) (hy : ‖y.1‖ < 1) :
    coneBallCoord ψ (radialExt ψ y, (1 - ‖y.1‖) • y.1, 1 - ‖y.1‖) = y := by
  apply Subtype.ext
  have hτ := coneTau_on_cell ψ y
  set τ : ℝ := 1 - ‖y.1‖; have hτ_pos : 0 < τ := sub_pos.2 hy
  have h1mτ : 1 - τ = ‖y.1‖ := by simp [τ]
  have hy₁_eq : (if τ • y.1 = 0 then (0 : EuclideanSpace ℝ (Fin d))
      else (1 - τ) • (‖τ • y.1‖⁻¹ • (τ • y.1))) = y.1 := by
    by_cases hy0 : y.1 = 0; · simp [hy0]
    split_ifs with h0; · exact absurd h0 (smul_ne_zero hτ_pos.ne' hy0)
    rw [h1mτ, norm_smul, Real.norm_of_nonneg hτ_pos.le, mul_inv, smul_smul, smul_smul,
      show ‖y.1‖ * (τ⁻¹ * ‖y.1‖⁻¹) * τ = 1 by field_simp [hτ_pos.ne', norm_ne_zero_iff.2 hy0],
      one_smul]
  have hy₂_eq : clampBall (1 - τ) (τ⁻¹ • (τ • y.1)) = y.1 := by
    rw [inv_smul_smul₀ hτ_pos.ne', h1mτ, clampBall_eq_self le_rfl]
  change ((coneBallCoord ψ (radialExt ψ y, τ • y.1, τ) : closedBall _ 1) :
    EuclideanSpace ℝ (Fin d)) = y.1
  dsimp only [coneBallCoord]; rw [hτ, hy₁_eq, hy₂_eq, ← add_smul, sub_add_cancel, one_smul]

/-- Clamped collar-boundary projection `coneUTilde M ψ (u, v, t)` eliminating jumps at `τ = 0`. -/
private def coneUTilde {d p : ℕ} (M : ℝ)
    (ψ : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, EuclideanSpace ℝ (Fin p)))
    (z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) × ℝ) : EuclideanSpace ℝ (Fin p) :=
  if hv : z.2.1 = 0 then z.1
  else z.1 + clampBall (M * ‖z.2.1‖) (ψ ⟨‖z.2.1‖⁻¹ • z.2.1, norm_inv_smul_mem_sphere hv⟩ - z.1)

private lemma continuous_coneUTilde {d p : ℕ} (hd : 0 < d) {M : ℝ} (hM : 0 ≤ M)
    (ψ : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, EuclideanSpace ℝ (Fin p))) :
    Continuous (coneUTilde M ψ) := by
  have : NeZero d := ⟨hd.ne'⟩
  let cv : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ z.2.1
  have hcv : Continuous cv := continuous_fst.comp continuous_snd
  rw [continuous_iff_continuousAt]; intro z₀
  by_cases hv₀ : z₀.2.1 = 0
  · rw [ContinuousAt, show coneUTilde M ψ z₀ = z₀.1 by simp [coneUTilde, hv₀],
      tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun z ↦ ‖z.1 - z₀.1‖ + M * ‖z.2.1‖)
      (fun _ ↦ norm_nonneg _) (fun z ↦ ?_) ?_
    · dsimp only [coneUTilde]; split_ifs with hv; · simp [hv]
      rw [add_sub_right_comm]; refine (norm_add_le _ _).trans ?_; gcongr
      simpa [max_eq_right (mul_nonneg hM (norm_nonneg z.2.1))] using
        norm_clampBall_le (M * ‖z.2.1‖) (ψ ⟨‖z.2.1‖⁻¹ • z.2.1, norm_inv_smul_mem_sphere hv⟩ - z.1)
    · have hc : Continuous (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) × ℝ ↦
          ‖z.1 - z₀.1‖ + M * ‖z.2.1‖) :=
        (continuous_norm.comp (continuous_fst.sub continuous_const)).add
          (continuous_const.mul (continuous_norm.comp hcv))
      simpa [hv₀] using (hc.continuousAt (x := z₀)).tendsto
  · let s₀ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      ⟨EuclideanSpace.single 0 1, by rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
    let unitV : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) × ℝ →
        sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := fun z ↦
      if hv : cv z = 0 then s₀ else ⟨‖cv z‖⁻¹ • cv z, norm_inv_smul_mem_sphere hv⟩
    have hev : coneUTilde M ψ =ᶠ[𝓝 z₀] fun z ↦
        z.1 + clampBall (M * ‖z.2.1‖) (ψ (unitV z) - z.1) := by
      filter_upwards [(isOpen_compl_singleton.preimage hcv).mem_nhds hv₀] with z hz
      have hz' : z.2.1 ≠ 0 := hz; dsimp only [coneUTilde, unitV, cv]; split_ifs with h0
      exacts [absurd h0 hz', rfl]
    have hcb : ContinuousAt (fun z ↦ clampBall (M * ‖z.2.1‖) (ψ (unitV z) - z.1)) z₀ :=
      continuousAt_clampBall_comp
        ((continuous_const (y := M)).mul (continuous_norm.comp hcv)).continuousAt
        ((ψ.continuous.continuousAt.comp (continuousAt_unitSphereVec hd hcv hv₀)).sub
          continuous_fst.continuousAt)
    exact (continuous_fst.continuousAt.add hcb).congr hev.symm

private lemma conePos_bounds {d p : ℕ}
    (ψ : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, EuclideanSpace ℝ (Fin p)))
    {z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) × ℝ}
    (hτ : 0 < coneTau ψ z) (ht_half : z.2.2 < 1 / 2) :
    ∃ hv : z.2.1 ≠ 0, 0 ≤ z.2.2 ∧ z.2.2 ≤ 3 * ‖z.2.1‖ ∧
      ‖z.1 - (1 - z.2.2) • ψ ⟨‖z.2.1‖⁻¹ • z.2.1, norm_inv_smul_mem_sphere hv⟩‖ ≤ ‖z.2.1‖ := by
  have h2t : max 0 (2 * z.2.2 - 1) = 0 := max_eq_left (by linarith)
  have hmin_pos : 0 < min z.2.2 (2 * coneG ψ z) := by
    dsimp only [coneTau] at hτ; rw [h2t, mul_zero, add_zero] at hτ
    by_contra hle; push Not at hle; rw [max_eq_left hle, min_eq_right zero_le_one] at hτ
    exact lt_irrefl 0 hτ
  have ht_pos : 0 < z.2.2 := (lt_min_iff.1 hmin_pos).1
  have hg_pos : 0 < coneG ψ z := by linarith [(lt_min_iff.1 hmin_pos).2]
  have hv : z.2.1 ≠ 0 := fun hv0 ↦ by simp [coneG, hv0] at hg_pos
  have hg_pos' : 0 < max 0 (‖z.2.1‖ -
      ‖z.1 - max 0 (1 - z.2.2) • ψ ⟨‖z.2.1‖⁻¹ • z.2.1, norm_inv_smul_mem_sphere hv⟩‖ -
      max 0 (z.2.2 - 2 * ‖z.2.1‖)) := by
    dsimp only [coneG] at hg_pos; split_ifs at hg_pos with h0; exacts [absurd h0 hv, hg_pos]
  have hsub_pos : 0 < ‖z.2.1‖ -
      ‖z.1 - (1 - z.2.2) • ψ ⟨‖z.2.1‖⁻¹ • z.2.1, norm_inv_smul_mem_sphere hv⟩‖ -
      max 0 (z.2.2 - 2 * ‖z.2.1‖) := by
    rw [max_eq_right (by linarith : 0 ≤ 1 - z.2.2)] at hg_pos'
    by_contra hle; push Not at hle; rw [max_eq_left hle] at hg_pos'; exact lt_irrefl 0 hg_pos'
  refine ⟨hv, ht_pos.le, ?_, by linarith [le_max_left 0 (z.2.2 - 2 * ‖z.2.1‖)]⟩
  linarith [le_max_right 0 (z.2.2 - 2 * ‖z.2.1‖),
    norm_nonneg (z.1 - (1 - z.2.2) • ψ ⟨‖z.2.1‖⁻¹ • z.2.1, norm_inv_smul_mem_sphere hv⟩)]

/-- Attaching a positive-dimensional closed Euclidean cell `D^d` (`d ≥ 1`) to a closed ENR
subspace `X₀` of a compact Hausdorff space `Q` preserves `HasEuclideanNeighborhoodRetract`. -/
private lemma hasEuclideanNeighborhoodRetract_of_attach_pos
    {Q : Type*} [TopologicalSpace Q] [CompactSpace Q] [T2Space Q]
    (X₀ : Set Q) (hX₀ : IsClosed X₀) (hENR₀ : HasEuclideanNeighborhoodRetract X₀)
    {d : ℕ} (hd : 0 < d) (φ : C(closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, Q))
    (hfront : ∀ y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      y.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → φ y ∈ X₀)
    (hopen_disj : ∀ y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      ‖y.1‖ < 1 → φ y ∉ X₀)
    (hinj : ∀ y₁ y₂ : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      ‖y₁.1‖ < 1 → ‖y₂.1‖ < 1 → φ y₁ = φ y₂ → y₁ = y₂)
    (hcov : ∀ q : Q, q ∈ X₀ ∨ ∃ y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, φ y = q) :
    HasEuclideanNeighborhoodRetract Q := by
  classical
  obtain ⟨p, emb₀, O₀, ret₀, hemb₀, hO₀, hsub₀, hret₀⟩ := hENR₀
  let Ep := EuclideanSpace ℝ (Fin p); let Ed := EuclideanSpace ℝ (Fin d); let E := Ep × Ed × ℝ
  let ψ : C(sphere (0 : Ed) 1, Ep) :=
    ⟨fun s ↦ emb₀ ⟨φ ⟨s.1, sphere_subset_closedBall s.2⟩,
      hfront ⟨s.1, sphere_subset_closedBall s.2⟩ s.2⟩,
      hemb₀.continuous.comp
        ((φ.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _)⟩
  let cellEmb : C(closedBall (0 : Ed) 1, E) :=
    ⟨fun y ↦ (radialExt ψ y, (1 - ‖y.1‖) • y.1, 1 - ‖y.1‖),
      (continuous_radialExt hd ψ).prodMk
        (((continuous_const.sub (continuous_norm.comp continuous_subtype_val)).smul
          continuous_subtype_val).prodMk
          (continuous_const.sub (continuous_norm.comp continuous_subtype_val)))⟩
  let emb : Q → E := fun q ↦
    if hq : q ∈ X₀ then (emb₀ ⟨q, hq⟩, 0, 0)
    else cellEmb (Classical.choose ((hcov q).resolve_left hq))
  have hemb_cell (y : closedBall (0 : Ed) 1) : emb (φ y) = cellEmb y := by
    rcases (mem_closedBall_zero_iff.1 y.2).lt_or_eq with hy | hy
    · have hnot : φ y ∉ X₀ := hopen_disj y hy; dsimp only [emb]; split_ifs
      set y' := Classical.choose ((hcov (φ y)).resolve_left hnot)
      have hy' : φ y' = φ y := Classical.choose_spec ((hcov (φ y)).resolve_left hnot)
      have hlt' : ‖y'.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 y'.2) fun heq ↦
        hnot (hy' ▸ hfront y' (mem_sphere_zero_iff_norm.2 heq))
      rw [hinj y' y hlt' hy hy']
    · have hs : y.1 ∈ sphere (0 : Ed) 1 := mem_sphere_zero_iff_norm.2 hy
      have hx : φ y ∈ X₀ := hfront y hs
      change (if hq : φ y ∈ X₀ then (emb₀ ⟨φ y, hq⟩, (0 : Ed), (0 : ℝ)) else _) =
        (radialExt ψ y, (1 - ‖y.1‖) • y.1, 1 - ‖y.1‖)
      split_ifs; rw [radialExt_of_mem_sphere ψ y hs, hy, sub_self, zero_smul]; rfl
  have hemb_cont : Continuous emb := by
    have hcl_φ : IsClosed (range φ) := (isCompact_range φ.continuous).isClosed
    have huniv : X₀ ∪ range φ = univ :=
      eq_univ_of_forall fun q ↦ (hcov q).imp_right fun ⟨y, hy⟩ ↦ ⟨y, hy⟩
    rw [← continuousOn_univ, ← huniv]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hX₀ hcl_φ
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (hemb₀.continuous.prodMk (continuous_const.prodMk continuous_const) :
        Continuous (fun q : X₀ ↦ (emb₀ q, (0 : Ed), (0 : ℝ)))).congr fun q ↦ ?_
      dsimp only [Set.domRestrict_apply, emb]; split_ifs with hq
      exacts [rfl, absurd q.2 hq]
    · let φ_surj : C(closedBall (0 : Ed) 1, range φ) :=
        ⟨fun y ↦ ⟨φ y, mem_range_self y⟩, φ.continuous.subtype_mk _⟩
      have hquot : IsQuotientMap φ_surj := φ_surj.continuous.isClosedMap.isQuotientMap
        φ_surj.continuous fun ⟨_, y, hy⟩ ↦ ⟨y, Subtype.ext hy⟩
      rw [continuousOn_iff_continuous_domRestrict, hquot.continuous_iff]
      exact cellEmb.continuous.congr fun y ↦ (hemb_cell y).symm
  have hemb_inj : Function.Injective emb := by
    intro q₁ q₂ h; by_cases h₁ : q₁ ∈ X₀ <;> by_cases h₂ : q₂ ∈ X₀
    · simp only [emb, h₁, h₂, ↓reduceDIte] at h
      exact congrArg Subtype.val (hemb₀.injective (Prod.mk.inj h).1)
    · obtain ⟨y₂, rfl⟩ := (hcov q₂).resolve_left h₂
      have hy₂ : ‖y₂.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 y₂.2) fun heq ↦
        h₂ (hfront y₂ (mem_sphere_zero_iff_norm.2 heq))
      rw [hemb_cell y₂] at h; simp only [emb, h₁, ↓reduceDIte, cellEmb, ContinuousMap.coe_mk] at h
      linarith [(Prod.mk.inj (Prod.mk.inj h).2).2]
    · obtain ⟨y₁, rfl⟩ := (hcov q₁).resolve_left h₁
      have hy₁ : ‖y₁.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 y₁.2) fun heq ↦
        h₁ (hfront y₁ (mem_sphere_zero_iff_norm.2 heq))
      rw [hemb_cell y₁] at h; simp only [emb, h₂, ↓reduceDIte, cellEmb, ContinuousMap.coe_mk] at h
      linarith [(Prod.mk.inj (Prod.mk.inj h).2).2]
    · obtain ⟨y₁, rfl⟩ := (hcov q₁).resolve_left h₁
      obtain ⟨y₂, rfl⟩ := (hcov q₂).resolve_left h₂
      have hy₁ : ‖y₁.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 y₁.2) fun heq ↦
        h₁ (hfront y₁ (mem_sphere_zero_iff_norm.2 heq))
      have hy₂ : ‖y₂.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 y₂.2) fun heq ↦
        h₂ (hfront y₂ (mem_sphere_zero_iff_norm.2 heq))
      rw [hemb_cell y₁, hemb_cell y₂] at h; simp only [cellEmb, ContinuousMap.coe_mk] at h
      have ht : 1 - ‖y₁.1‖ = 1 - ‖y₂.1‖ := (Prod.mk.inj (Prod.mk.inj h).2).2
      have hv : (1 - ‖y₁.1‖) • y₁.1 = (1 - ‖y₂.1‖) • y₂.1 := (Prod.mk.inj (Prod.mk.inj h).2).1
      rw [ht] at hv
      exact congrArg φ (Subtype.ext (smul_right_injective Ed (by linarith) hv))
  have : NeZero d := ⟨hd.ne'⟩
  have hne_sph : (sphere (0 : Ed) 1).Nonempty :=
    ⟨EuclideanSpace.single 0 1, by rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
  obtain ⟨Cψ, hCψ⟩ :=
    (isCompact_iff_isCompact_univ.1 (isCompact_sphere 0 1)).exists_bound_of_continuousOn
      ψ.continuous.continuousOn
  let Mψ : ℝ := 1 + 3 * max 0 Cψ; have hMψ_pos : 0 < Mψ := by positivity
  have huTilde_cont : Continuous (coneUTilde Mψ ψ) := continuous_coneUTilde hd hMψ_pos.le ψ
  have huTilde_eq_ψ {z : E} (hv : z.2.1 ≠ 0) (ht0 : 0 ≤ z.2.2) (ht_lt : z.2.2 ≤ 3 * ‖z.2.1‖)
      (hu_le : ‖z.1 - (1 - z.2.2) • ψ ⟨‖z.2.1‖⁻¹ • z.2.1, norm_inv_smul_mem_sphere hv⟩‖ ≤
        ‖z.2.1‖) :
      coneUTilde Mψ ψ z = ψ ⟨‖z.2.1‖⁻¹ • z.2.1, norm_inv_smul_mem_sphere hv⟩ := by
    set w := ψ ⟨‖z.2.1‖⁻¹ • z.2.1, norm_inv_smul_mem_sphere hv⟩
    have hw_norm : ‖w‖ ≤ max 0 Cψ := (hCψ _ (mem_univ _)).trans (le_max_right 0 Cψ)
    have hdiff : ‖w - z.1‖ ≤ Mψ * ‖z.2.1‖ := by
      have heq : w - z.1 = -(z.1 - (1 - z.2.2) • w) + z.2.2 • w := by rw [sub_smul, one_smul]; abel
      calc ‖w - z.1‖ = ‖-(z.1 - (1 - z.2.2) • w) + z.2.2 • w‖ := congrArg norm heq
        _ ≤ ‖-(z.1 - (1 - z.2.2) • w)‖ + ‖z.2.2 • w‖ := norm_add_le _ _
        _ = ‖z.1 - (1 - z.2.2) • w‖ + z.2.2 * ‖w‖ := by
          rw [norm_neg, norm_smul, Real.norm_of_nonneg ht0]
        _ ≤ ‖z.2.1‖ + (3 * ‖z.2.1‖) * max 0 Cψ := by gcongr
        _ = Mψ * ‖z.2.1‖ := by dsimp only [Mψ]; ring
    dsimp only [coneUTilde]; split_ifs with h0
    exacts [absurd h0 hv, by rw [clampBall_eq_self hdiff, add_sub_cancel]]
  let O : Set E :=
    {z : E | (z.2.1 ≠ 0 ∨ z.2.2 < 1 / 2 ∨ 9 / 10 < z.2.2) ∧
      (0 < coneTau ψ z ∨ coneUTilde Mψ ψ z ∈ O₀) ∧ (z.2.2 < 1 / 4 ∨ 1 / 8 < coneTau ψ z)}
  have hO_open : IsOpen O := by
    have cv : Continuous (fun z : E ↦ z.2.1) := continuous_fst.comp continuous_snd
    have ct : Continuous (fun z : E ↦ z.2.2) := continuous_snd.comp continuous_snd
    have cτ : Continuous (coneTau ψ) := continuous_coneTau hd ψ
    exact ((isOpen_compl_singleton.preimage cv).union
      ((isOpen_lt ct continuous_const).union (isOpen_lt continuous_const ct))).inter
      (((isOpen_lt continuous_const cτ).union (hO₀.preimage huTilde_cont)).inter
      ((isOpen_lt ct continuous_const).union (isOpen_lt continuous_const cτ)))
  have hsub : range emb ⊆ O := by
    rintro _ ⟨q, rfl⟩; by_cases hq : q ∈ X₀
    · exact ⟨Or.inr (Or.inl (by simp [emb, hq])),
        Or.inr (by simpa [coneUTilde, emb, hq] using hsub₀ ⟨⟨q, hq⟩, rfl⟩),
        Or.inl (by simp [emb, hq])⟩
    · obtain ⟨y, rfl⟩ := (hcov q).resolve_left hq
      have hy_lt : ‖y.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 y.2) fun heq ↦
        hq (hfront y (mem_sphere_zero_iff_norm.2 heq))
      rw [hemb_cell y]; have hτ_eq : coneTau ψ (cellEmb y) = 1 - ‖y.1‖ := coneTau_on_cell ψ y
      refine ⟨?_, Or.inl (hτ_eq ▸ sub_pos.2 hy_lt), ?_⟩
      · change (1 - ‖y.1‖) • y.1 ≠ 0 ∨ 1 - ‖y.1‖ < 1 / 2 ∨ 9 / 10 < 1 - ‖y.1‖
        by_cases hy0 : y.1 = 0
        · right; right; simp [hy0]; norm_num
        · by_cases ht : 1 - ‖y.1‖ < 1 / 2
          exacts [Or.inr (Or.inl ht), Or.inl (smul_ne_zero (by linarith) hy0)]
      · by_cases ht : 1 - ‖y.1‖ < 1 / 4
        exacts [Or.inl ht, Or.inr (by rw [hτ_eq]; linarith)]
  let retFun : O → Q := fun z ↦
    if hτ : 0 < coneTau ψ z.1 then φ (coneBallCoord ψ z.1)
    else (ret₀ ⟨coneUTilde Mψ ψ z.1, z.2.2.1.resolve_left hτ⟩ : Q)
  have hcoord_contAt (z₀ : O) (hτ₀ : 0 < coneTau ψ z₀.1) :
      ContinuousAt (fun z : O ↦ coneBallCoord ψ z.1) z₀ := by
    have cτ : Continuous (fun z : O ↦ coneTau ψ z.1) :=
      (continuous_coneTau hd ψ).comp continuous_subtype_val
    have cv : Continuous (fun z : O ↦ z.1.2.1) :=
      (continuous_fst.comp continuous_snd).comp continuous_subtype_val
    have clam : Continuous (fun z : O ↦ min 1 (max 0 (4 * (coneTau ψ z.1 - 1 / 2)))) :=
      continuous_const.min (continuous_const.max (continuous_const.mul (cτ.sub continuous_const)))
    have hy₂_cont : ContinuousAt
        (fun z : O ↦ clampBall (1 - coneTau ψ z.1) ((coneTau ψ z.1)⁻¹ • z.1.2.1)) z₀ :=
      continuousAt_clampBall_comp (continuous_const.sub cτ).continuousAt
        ((cτ.continuousAt.inv₀ hτ₀.ne').smul cv.continuousAt)
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    by_cases hv₀ : z₀.1.2.1 = 0
    · have ht_gt : 9 / 10 < z₀.1.2.2 := by
        rcases z₀.2.1 with hne | hlt | hgt
        · exact absurd hv₀ hne
        · exfalso; obtain ⟨hv, -⟩ := conePos_bounds ψ hτ₀ hlt; exact hv hv₀
        · exact hgt
      have hg0 : coneG ψ z₀.1 = 0 := by simp [coneG, hv₀]
      have hτ_gt : 3 / 4 < coneTau ψ z₀.1 := by
        dsimp only [coneTau]
        rw [hg0, mul_zero, zero_add, max_eq_right (by linarith : (0 : ℝ) ≤ z₀.1.2.2),
          max_eq_right (by linarith : (0 : ℝ) ≤ 2 * z₀.1.2.2 - 1)]
        have hmin : 3 / 4 < min z₀.1.2.2 (3 * z₀.1.2.2 * (2 * z₀.1.2.2 - 1)) :=
          lt_min (by linarith) (by nlinarith)
        exact lt_min (by norm_num) (hmin.trans_le (le_max_right _ _))
      have hev : (fun z : O ↦ (coneBallCoord ψ z.1 : Ed)) =ᶠ[𝓝 z₀]
          (fun z : O ↦ clampBall (1 - coneTau ψ z.1) ((coneTau ψ z.1)⁻¹ • z.1.2.1)) := by
        filter_upwards [(isOpen_lt continuous_const cτ).mem_nhds hτ_gt] with z hz
        have hlam1 : min 1 (max 0 (4 * (coneTau ψ z.1 - 1 / 2))) = 1 :=
          min_eq_left (le_trans (by linarith [show 3 / 4 < coneTau ψ z.1 from hz])
            (le_max_right _ _))
        dsimp only [coneBallCoord]; rw [hlam1, sub_self, zero_smul, zero_add, one_smul]
      exact hy₂_cont.congr hev.symm
    · have hy₁_cont : ContinuousAt
          (fun z : O ↦ (1 - coneTau ψ z.1) • (‖z.1.2.1‖⁻¹ • z.1.2.1)) z₀ :=
        (continuous_const.sub cτ).continuousAt.smul
          (((continuous_norm.comp cv).continuousAt.inv₀ (norm_ne_zero_iff.2 hv₀)).smul
            cv.continuousAt)
      have hev : (fun z : O ↦ (coneBallCoord ψ z.1 : Ed)) =ᶠ[𝓝 z₀]
          (fun z : O ↦ let lam := min 1 (max 0 (4 * (coneTau ψ z.1 - 1 / 2)))
            (1 - lam) • ((1 - coneTau ψ z.1) • (‖z.1.2.1‖⁻¹ • z.1.2.1)) +
              lam • clampBall (1 - coneTau ψ z.1) ((coneTau ψ z.1)⁻¹ • z.1.2.1)) := by
        filter_upwards [(isOpen_compl_singleton.preimage cv).mem_nhds hv₀] with z hz
        have hz' : z.1.2.1 ≠ 0 := hz; dsimp only [coneBallCoord]; split_ifs with h0
        exacts [absurd h0 hz', rfl]
      exact (((continuous_const.sub clam).continuousAt.smul hy₁_cont).add
        (clam.continuousAt.smul hy₂_cont)).congr hev.symm
  have hret_cont : Continuous retFun := by
    rw [continuous_iff_continuousAt]; intro z₀
    have cτ : Continuous (fun z : O ↦ coneTau ψ z.1) :=
      (continuous_coneTau hd ψ).comp continuous_subtype_val
    by_cases hτ₀ : 0 < coneTau ψ z₀.1
    · have hev : retFun =ᶠ[𝓝 z₀] fun z : O ↦ φ (coneBallCoord ψ z.1) := by
        filter_upwards [(isOpen_lt continuous_const cτ).mem_nhds hτ₀] with z hz
        have hz' : 0 < coneTau ψ z.1 := hz; dsimp only [retFun]; split_ifs; rfl
      exact (φ.continuous.continuousAt.comp (hcoord_contAt z₀ hτ₀)).congr hev.symm
    · have hτ_zero : coneTau ψ z₀.1 = 0 := le_antisymm (not_lt.1 hτ₀) (coneTau_nonneg ψ z₀.1)
      have hu₀ : coneUTilde Mψ ψ z₀.1 ∈ O₀ := z₀.2.2.1.resolve_left hτ₀
      have ht₀_lt : z₀.1.2.2 < 1 / 4 := z₀.2.2.2.resolve_right (by rw [hτ_zero]; norm_num)
      by_contra hnot_cont
      rw [ContinuousAt, Filter.not_tendsto_iff_exists_frequently_notMem] at hnot_cont
      obtain ⟨V, hV_nhds, hfreq⟩ := hnot_cont
      have hex_seq : ∀ n : ℕ, ∃ z : O, dist z z₀ < 1 / ((n : ℝ) + 1) ∧ retFun z ∉ V := fun n ↦
        (hfreq.and_eventually (Metric.ball_mem_nhds z₀ (ε := 1 / ((n : ℝ) + 1))
          (by positivity))).exists.imp fun z ⟨hz1, hz2⟩ ↦ ⟨hz2, hz1⟩
      choose seq hseq_dist hseq_notV using hex_seq
      have hseq_tend : Filter.Tendsto seq Filter.atTop (𝓝 z₀) :=
        tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
          (fun n ↦ (hseq_dist n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
      have hval₀ : retFun z₀ = (ret₀ ⟨coneUTilde Mψ ψ z₀.1, hu₀⟩ : Q) := by
        dsimp only [retFun]; split_ifs; rfl
      rw [hval₀] at hV_nhds; set q₀ : Q := (ret₀ ⟨coneUTilde Mψ ψ z₀.1, hu₀⟩ : Q)
      by_cases hfreq_pos : ∃ᶠ n in Filter.atTop, 0 < coneTau ψ (seq n).1
      · obtain ⟨sub, hsub_mono, hsub_pos⟩ := Filter.extraction_of_frequently_atTop hfreq_pos
        obtain ⟨y_lim, -, φ_sub, hφ_mono, hy_tend⟩ :=
          isCompact_iff_isSeqCompact.1 (isCompact_iff_isCompact_univ.1 (isCompact_closedBall 0 1))
            (fun k ↦ mem_univ (coneBallCoord ψ (seq (sub k)).1))
        let idx : ℕ → ℕ := sub ∘ φ_sub
        have hidx_tend : Filter.Tendsto (fun k ↦ seq (idx k)) Filter.atTop (𝓝 z₀) :=
          (hseq_tend.comp hsub_mono.tendsto_atTop).comp hφ_mono.tendsto_atTop
        have hy_tend' : Filter.Tendsto (fun k ↦ coneBallCoord ψ (seq (idx k)).1) Filter.atTop
            (𝓝 y_lim) := hy_tend
        have hτ_tend0 : Filter.Tendsto (fun k ↦ coneTau ψ (seq (idx k)).1) Filter.atTop (𝓝 0) := by
          rw [← hτ_zero]; exact (cτ.continuousAt (x := z₀)).tendsto.comp hidx_tend
        have ht_ev : ∀ᶠ k in Filter.atTop, (seq (idx k)).1.2.2 < 1 / 2 :=
          hidx_tend.eventually ((isOpen_lt ((continuous_snd.comp continuous_snd).comp
            continuous_subtype_val) continuous_const).mem_nhds (ht₀_lt.trans (by norm_num)))
        have hτ_ev : ∀ᶠ k in Filter.atTop, coneTau ψ (seq (idx k)).1 < 1 / 2 :=
          hτ_tend0.eventually
            ((isOpen_lt continuous_id (continuous_const (y := (1 / 2 : ℝ)))).mem_nhds (by norm_num))
        let unitSeq : ℕ → sphere (0 : Ed) 1 := fun k ↦
          if hv : (seq (idx k)).1.2.1 = 0 then ⟨hne_sph.some, hne_sph.some_mem⟩
          else ⟨‖(seq (idx k)).1.2.1‖⁻¹ • (seq (idx k)).1.2.1, norm_inv_smul_mem_sphere hv⟩
        have hev_coord : (fun k ↦ (coneBallCoord ψ (seq (idx k)).1 : Ed)) =ᶠ[Filter.atTop]
            (fun k ↦ (1 - coneTau ψ (seq (idx k)).1) • (unitSeq k : Ed)) := by
          filter_upwards [ht_ev, hτ_ev] with k htk hτk
          obtain ⟨hvk, -⟩ := conePos_bounds ψ (hsub_pos (φ_sub k)) htk
          have hlam0 : min 1 (max 0 (4 * (coneTau ψ (seq (idx k)).1 - 1 / 2))) = 0 := by
            rw [max_eq_left (by linarith), min_eq_right zero_le_one]
          dsimp only [coneBallCoord, unitSeq]; rw [hlam0, sub_zero, one_smul, zero_smul, add_zero]
          split_ifs with h0; exacts [absurd h0 hvk, rfl]
        have hy_tend_val : Filter.Tendsto (fun k ↦ (coneBallCoord ψ (seq (idx k)).1 : Ed))
            Filter.atTop (𝓝 y_lim.1) :=
          continuous_subtype_val.continuousAt.tendsto.comp hy_tend'
        have h1mτ_tend : Filter.Tendsto (fun k ↦ (1 - coneTau ψ (seq (idx k)).1)⁻¹)
            Filter.atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds.sub hτ_tend0).inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
        have hunit_val_tend : Filter.Tendsto (fun k ↦ (unitSeq k : Ed))
            Filter.atTop (𝓝 y_lim.1) := by
          have hprod := h1mτ_tend.smul hy_tend_val; rw [one_smul] at hprod; refine hprod.congr' ?_
          filter_upwards [hev_coord, hτ_ev] with k heqk hτk; rw [heqk, inv_smul_smul₀ (by linarith)]
        have hy_lim_sph : y_lim.1 ∈ sphere (0 : Ed) 1 := isClosed_sphere.mem_of_tendsto
          hunit_val_tend (Filter.Eventually.of_forall fun k ↦ (unitSeq k).2)
        have hunit_tend : Filter.Tendsto unitSeq Filter.atTop (𝓝 ⟨y_lim.1, hy_lim_sph⟩) :=
          Topology.IsInducing.subtypeVal.tendsto_nhds_iff.2 hunit_val_tend
        have huTilde_ev : (fun k ↦ coneUTilde Mψ ψ (seq (idx k)).1) =ᶠ[Filter.atTop]
            (fun k ↦ ψ (unitSeq k)) := by
          filter_upwards [ht_ev] with k htk
          have hpos_k : 0 < coneTau ψ (seq (idx k)).1 := hsub_pos (φ_sub k)
          obtain ⟨hvk, ht0k, ht3k, huk⟩ := conePos_bounds ψ hpos_k htk
          rw [huTilde_eq_ψ hvk ht0k ht3k huk]; dsimp only [unitSeq]; split_ifs with h0
          exacts [absurd h0 hvk, rfl]
        have hu_lim1 := (ψ.continuous.continuousAt.tendsto.comp hunit_tend).congr' huTilde_ev.symm
        have hu_lim2 := huTilde_cont.continuousAt.tendsto.comp
          (continuous_subtype_val.continuousAt.tendsto.comp hidx_tend)
        have hq₀_eq : q₀ = φ y_lim := by
          dsimp only [q₀]
          have hsub_eq : (⟨coneUTilde Mψ ψ z₀.1, hu₀⟩ : O₀) =
              ⟨emb₀ ⟨φ y_lim, hfront y_lim hy_lim_sph⟩, hsub₀ ⟨_, rfl⟩⟩ :=
            Subtype.ext (tendsto_nhds_unique hu_lim2 hu_lim1)
          rw [hsub_eq]; exact congrArg Subtype.val (hret₀ ⟨φ y_lim, hfront y_lim hy_lim_sph⟩)
        have hret_tend : Filter.Tendsto (fun k ↦ retFun (seq (idx k))) Filter.atTop (𝓝 q₀) := by
          rw [hq₀_eq]; refine (φ.continuous.continuousAt.tendsto.comp hy_tend').congr fun k ↦ ?_
          have hpos_k : 0 < coneTau ψ (seq (idx k)).1 := hsub_pos (φ_sub k)
          dsimp only [retFun]; split_ifs; rfl
        obtain ⟨k, hkV⟩ := (hret_tend.eventually hV_nhds).exists; exact hseq_notV (idx k) hkV
      · rw [Filter.not_frequently] at hfreq_pos
        have hu_tend := huTilde_cont.continuousAt.tendsto.comp
          (continuous_subtype_val.continuousAt.tendsto.comp hseq_tend)
        have hu_in_O₀ : ∀ᶠ n in Filter.atTop, coneUTilde Mψ ψ (seq n).1 ∈ O₀ :=
          hu_tend.eventually (hO₀.mem_nhds hu₀)
        let toO₀ : ℕ → O₀ := fun n ↦
          if hn : coneUTilde Mψ ψ (seq n).1 ∈ O₀ then ⟨coneUTilde Mψ ψ (seq n).1, hn⟩
          else ⟨coneUTilde Mψ ψ z₀.1, hu₀⟩
        have htoO₀_tend : Filter.Tendsto toO₀ Filter.atTop (𝓝 ⟨coneUTilde Mψ ψ z₀.1, hu₀⟩) := by
          rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]; refine hu_tend.congr' ?_
          filter_upwards [hu_in_O₀] with n hn
          dsimp only [Function.comp_apply, toO₀]; split_ifs; rfl
        have hret_tend : Filter.Tendsto (fun n ↦ retFun (seq n)) Filter.atTop (𝓝 q₀) := by
          refine (continuous_subtype_val.continuousAt.tendsto.comp
            (ret₀.continuous.continuousAt.tendsto.comp htoO₀_tend)).congr' ?_
          filter_upwards [hfreq_pos, hu_in_O₀] with n _ _
          dsimp only [Function.comp_apply, retFun, toO₀]; split_ifs; rfl
        obtain ⟨n, hnV⟩ := (hret_tend.eventually hV_nhds).exists; exact hseq_notV n hnV
  refine hasEuclideanNeighborhoodRetract_of_normedSpace emb O ⟨retFun, hret_cont⟩
    (hemb_cont.isClosedEmbedding hemb_inj) hO_open hsub fun q ↦ ?_
  change retFun ⟨emb q, hsub ⟨q, rfl⟩⟩ = q
  by_cases hq : q ∈ X₀
  · have hτ0 : ¬ 0 < coneTau ψ (emb q) := by
      have : coneTau ψ (emb q) = 0 := by simp [emb, hq, coneTau, coneG]
      linarith
    dsimp only [retFun]; split_ifs
    have hu_eq : (⟨coneUTilde Mψ ψ (emb q), (hsub ⟨q, rfl⟩).2.1.resolve_left hτ0⟩ : O₀) =
        ⟨emb₀ ⟨q, hq⟩, hsub₀ ⟨⟨q, hq⟩, rfl⟩⟩ := by ext; simp [coneUTilde, emb, hq]
    rw [hu_eq]; exact congrArg Subtype.val (hret₀ ⟨q, hq⟩)
  · obtain ⟨y, rfl⟩ := (hcov q).resolve_left hq
    have hy_lt : ‖y.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 y.2) fun heq ↦
      hq (hfront y (mem_sphere_zero_iff_norm.2 heq))
    have hτ_pos : 0 < coneTau ψ (emb (φ y)) := by
      rw [hemb_cell y]; change 0 < coneTau ψ (radialExt ψ y, (1 - ‖y.1‖) • y.1, 1 - ‖y.1‖)
      rw [coneTau_on_cell ψ y]; linarith
    dsimp only [retFun]; split_ifs; rw [hemb_cell y]
    change φ (coneBallCoord ψ (radialExt ψ y, (1 - ‖y.1‖) • y.1, 1 - ‖y.1‖)) = φ y
    rw [coneBallCoord_on_cell ψ y hy_lt]

/-- Attaching a closed cell `(Fin d → ℝ)` (`closedBall 0 1`) of arbitrary dimension `d : ℕ` to a
closed ENR subspace `X₀` of a compact Hausdorff space `Q` preserves
`HasEuclideanNeighborhoodRetract`. -/
private lemma hasEuclideanNeighborhoodRetract_of_attach_cubeCell
    {Q : Type*} [TopologicalSpace Q] [CompactSpace Q] [T2Space Q]
    (X₀ : Set Q) (hX₀ : IsClosed X₀) (hENR₀ : HasEuclideanNeighborhoodRetract X₀)
    {d : ℕ} (φ : C(closedBall (0 : Fin d → ℝ) 1, Q))
    (hfront : ∀ y : closedBall (0 : Fin d → ℝ) 1, y.1 ∈ sphere (0 : Fin d → ℝ) 1 → φ y ∈ X₀)
    (hopen_disj : ∀ y : closedBall (0 : Fin d → ℝ) 1, ‖y.1‖ < 1 → φ y ∉ X₀)
    (hinj : ∀ y₁ y₂ : closedBall (0 : Fin d → ℝ) 1,
      ‖y₁.1‖ < 1 → ‖y₂.1‖ < 1 → φ y₁ = φ y₂ → y₁ = y₂)
    (hcov : ∀ q : Q, q ∈ X₀ ∨ ∃ y : closedBall (0 : Fin d → ℝ) 1, φ y = q) :
    HasEuclideanNeighborhoodRetract Q := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · let y₀ : closedBall (0 : Fin 0 → ℝ) 1 := ⟨0, by simp⟩
    have hy₀_lt : ‖y₀.1‖ < 1 := by
      have : y₀.1 = 0 := rfl; rw [this, norm_zero]; exact zero_lt_one
    refine hasEuclideanNeighborhoodRetract_of_attach_zero X₀ hX₀ hENR₀ (φ y₀)
      (hopen_disj y₀ hy₀_lt) fun q ↦ (hcov q).imp_right fun ⟨y, hy⟩ ↦ ?_
    rw [← hy]; congr 1; apply Subtype.ext; ext i; exact i.elim0
  · let L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
      (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearEquiv
    let H : EuclideanSpace ℝ (Fin d) ≃ₜ (Fin d → ℝ) := L.unitBallHomeomorph
    let toCube : C(closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, closedBall (0 : Fin d → ℝ) 1) :=
      ⟨fun y ↦ ⟨H y.1, mem_closedBall_zero_iff.2
        (L.norm_unitBallHomeomorph_le_one_iff.2 (mem_closedBall_zero_iff.1 y.2))⟩,
        (H.continuous.comp continuous_subtype_val).subtype_mk _⟩
    refine hasEuclideanNeighborhoodRetract_of_attach_pos X₀ hX₀ hENR₀ hd (φ.comp toCube)
      (fun y hy ↦ hfront (toCube y) (mem_sphere_zero_iff_norm.2
        (L.norm_unitBallHomeomorph_eq_one_iff.2 (mem_sphere_zero_iff_norm.1 hy))))
      (fun y hy ↦ hopen_disj (toCube y) (L.norm_unitBallHomeomorph_lt_one_iff.2 hy))
      (fun y₁ y₂ h₁ h₂ heq ↦ Subtype.ext (H.injective (congrArg Subtype.val
        (hinj (toCube y₁) (toCube y₂) (L.norm_unitBallHomeomorph_lt_one_iff.2 h₁)
          (L.norm_unitBallHomeomorph_lt_one_iff.2 h₂) heq))))
      (fun q ↦ (hcov q).imp_right fun ⟨z, hz⟩ ↦
        ⟨⟨H.symm z.1, mem_closedBall_zero_iff.2
          (L.norm_unitBallHomeomorph_symm_le_one_iff.2 (mem_closedBall_zero_iff.1 z.2))⟩, by
          have harg : toCube ⟨H.symm z.1, mem_closedBall_zero_iff.2
              (L.norm_unitBallHomeomorph_symm_le_one_iff.2 (mem_closedBall_zero_iff.1 z.2))⟩ = z :=
            Subtype.ext (H.apply_symm_apply z.1)
          simpa [ContinuousMap.comp_apply, harg] using hz⟩)

/-! ### 2. Finite Hausdorff CW Complexes are ENRs -/

/-- Subcomplex induction by single cell attachments: in a relative CW complex `(C, D)` over a
compact base `D` in a Hausdorff space, if `D` is an ENR then every relatively finite subcomplex
`E : RelCWComplex.Subcomplex C` is an ENR. -/
private lemma hasEuclideanNeighborhoodRetract_of_finite_subcomplex
    {X : Type*} [TopologicalSpace X] [T2Space X] {C D : Set X} [Topology.RelCWComplex C D]
    (hD_cpt : IsCompact D) (hD_ENR : HasEuclideanNeighborhoodRetract D) :
    ∀ n : ℕ, ∀ (E : Topology.RelCWComplex.Subcomplex C),
      _root_.Finite (Σ k, E.I k) → Nat.card (Σ k, E.I k) = n →
      HasEuclideanNeighborhoodRetract (E : Set X)
  | 0, E, hfin, hcard => by
      have : _root_.Finite (Σ k, E.I k) := hfin
      have hempty : IsEmpty (Σ k, E.I k) := Nat.card_eq_zero.1 hcard |>.resolve_right
        (not_infinite_iff_finite.2 hfin)
      have hbot_eq : E = (⊥ : Topology.RelCWComplex.Subcomplex C) := by
        refine Topology.RelCWComplex.Subcomplex.ext_I fun k ↦ ?_; ext i
        simpa using fun hi ↦ hempty.false ⟨k, ⟨i, hi⟩⟩
      exact hasEuclideanNeighborhoodRetract_of_homeomorph
        (Homeomorph.setCongr (by rw [hbot_eq, Topology.RelCWComplex.Subcomplex.coe_bot])).symm
        hD_ENR
  | n + 1, E, hfin, hcard => by
      classical
      have : _root_.Finite (Σ k, E.I k) := hfin
      have : Fintype (Σ k, E.I k) := Fintype.ofFinite _
      have hne_univ : (Finset.univ : Finset (Σ k, E.I k)).Nonempty :=
        Finset.univ_nonempty_iff.2 (Nat.card_pos_iff.1 (by omega)).1
      obtain ⟨⟨d, ⟨c, hcE⟩⟩, -, hp_max⟩ :=
        Finset.exists_max_image Finset.univ Sigma.fst hne_univ
      let J₀ : ∀ k, Set (Topology.RelCWComplex.cell C k) := fun k ↦
        if hk : k = d then E.I k \ {hk ▸ c} else E.I k
      have hJ₀_sub (k : ℕ) : J₀ k ⊆ E.I k := by
        dsimp only [J₀]; split_ifs; exacts [sdiff_subset, Subset.rfl]
      have hJ₀_eq_of_lt {k : ℕ} (hk : k < d) : J₀ k = E.I k := by
        dsimp only [J₀]; split_ifs with heq; exacts [absurd heq hk.ne, rfl]
      have hJ₀_closed : Topology.RelCWComplex.IsCellularClosed C J₀ := by
        rw [Topology.RelCWComplex.isCellularClosed_def]; intro k j hj
        have hjE : j ∈ E.I k := hJ₀_sub k hj
        have hk_le : k ≤ d := hp_max ⟨k, ⟨j, hjE⟩⟩ (Finset.mem_univ _)
        intro x hx
        rcases (Topology.RelCWComplex.isCellularClosed_def.1 E.isCellularClosed_I) k j hjE hx with
          hxD | hxopen
        · exact Or.inl hxD
        · simp only [mem_iUnion, Subtype.exists] at hxopen
          obtain ⟨m, hmk, q, hqE, hxq⟩ := hxopen
          right; simp only [mem_iUnion, Subtype.exists]
          exact ⟨m, hmk, q, by rw [hJ₀_eq_of_lt (lt_of_lt_of_le hmk hk_le)]; exact hqE, hxq⟩
      let E₀ : Topology.RelCWComplex.Subcomplex C :=
        Topology.RelCWComplex.Subcomplex.ofIsCellularClosed hJ₀_closed
      have hE₀_le : E₀ ≤ E := Topology.RelCWComplex.Subcomplex.le_iff_I_subset.2 hJ₀_sub
      have hfin_E : Topology.RelCWComplex.Finite (E : Set X) := (E.finite_iff).2 hfin
      have hfin₀ : _root_.Finite (Σ k, E₀.I k) :=
        (E₀.finite_iff).1 (Topology.RelCWComplex.Subcomplex.finite_of_le hE₀_le)
      have : _root_.Finite (Σ k, E₀.I k) := hfin₀
      have : Fintype (Σ k, E₀.I k) := Fintype.ofFinite _
      have heOpt_mem {p : Σ k, E.I k} (hp : p ≠ ⟨d, ⟨c, hcE⟩⟩) : p.2.1 ∈ E₀.I p.1 := by
        change p.2.1 ∈ J₀ p.1; dsimp only [J₀]; split_ifs with hk
        · subst hk; refine ⟨p.2.2, fun hmem ↦ hp ?_⟩
          rcases p with ⟨_, ⟨_, _⟩⟩
          rw [mem_singleton_iff] at hmem; dsimp only at hmem; subst hmem; rfl
        · exact p.2.2
      let eOptFun : Option (Σ k, E₀.I k) → Σ k, E.I k := fun o ↦ match o with
        | none => ⟨d, ⟨c, hcE⟩⟩ | some p => ⟨p.1, ⟨p.2.1, hJ₀_sub p.1 p.2.2⟩⟩
      have heOpt_bij : Function.Bijective eOptFun := by
        refine ⟨?_, fun p ↦ if hp : p = ⟨d, ⟨c, hcE⟩⟩ then ⟨none, hp.symm⟩
          else ⟨some ⟨p.1, ⟨p.2.1, heOpt_mem hp⟩⟩, rfl⟩⟩
        rintro (_ | ⟨k₁, ⟨c₁, hc₁⟩⟩) (_ | ⟨k₂, ⟨c₂, hc₂⟩⟩) h
        · rfl
        · exfalso; obtain ⟨hk, hp⟩ := Sigma.mk.inj_iff.1 h.symm; dsimp only at hk hp; subst hk
          have hval := congrArg Subtype.val (eq_of_heq hp)
          have hc₂' : c₂ ∈ E.I k₂ \ {c} := by simpa [J₀] using (show c₂ ∈ J₀ k₂ from hc₂)
          exact hc₂'.2 (mem_singleton_iff.2 hval)
        · exfalso; obtain ⟨hk, hp⟩ := Sigma.mk.inj_iff.1 h; dsimp only at hk hp; subst hk
          have hval := congrArg Subtype.val (eq_of_heq hp)
          have hc₁' : c₁ ∈ E.I k₁ \ {c} := by simpa [J₀] using (show c₁ ∈ J₀ k₁ from hc₁)
          exact hc₁'.2 (mem_singleton_iff.2 hval)
        · obtain ⟨hk, hp⟩ := Sigma.mk.inj_iff.1 h; dsimp only at hk hp; subst hk
          have hval := congrArg Subtype.val (eq_of_heq hp); subst hval; rfl
      have hcard₀ : Nat.card (Σ k, E₀.I k) = n := by
        have hc_eq := Fintype.card_congr (Equiv.ofBijective eOptFun heOpt_bij)
        rw [Fintype.card_option, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard]
          at hc_eq
        omega
      have hENR_E₀ := hasEuclideanNeighborhoodRetract_of_finite_subcomplex hD_cpt hD_ENR n E₀ hfin₀
        hcard₀
      have hE_cpt : IsCompact (E : Set X) :=
        @Topology.RelCWComplex.isCompact_of_finite X _ (E : Set X) D inferInstance hfin_E hD_cpt
      have : CompactSpace (E : Set X) := isCompact_iff_compactSpace.1 hE_cpt
      let X₀ : Set (E : Set X) := (↑) ⁻¹' (E₀ : Set X)
      let homeoX₀ : X₀ ≃ₜ (E₀ : Set X) :=
        { toFun := fun q ↦ ⟨q.1.1, q.2⟩, invFun := fun z ↦ ⟨⟨z.1, hE₀_le z.2⟩, z.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
          continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
          continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
      let φ : C(closedBall (0 : Fin d → ℝ) 1, (E : Set X)) :=
        ⟨fun y ↦ ⟨Topology.RelCWComplex.map d c y.1,
          E.closedCell_subset_of_mem hcE ⟨y.1, y.2, rfl⟩⟩,
          (TauCeti.continuous_map_closedBall (C := C) c).subtype_mk _⟩
      refine hasEuclideanNeighborhoodRetract_of_attach_cubeCell X₀
        (E₀.closed.preimage continuous_subtype_val)
        (hasEuclideanNeighborhoodRetract_of_homeomorph homeoX₀.symm hENR_E₀) φ
        (fun y hy ↦ ?_) (fun y hy ↦ ?_) (fun y₁ y₂ h₁ h₂ heq ↦ ?_) (fun q ↦ ?_)
      · rcases (Topology.RelCWComplex.isCellularClosed_def.1 E.isCellularClosed_I) d c hcE
            ⟨y.1, hy, rfl⟩ with hxD | hxopen
        · exact E₀.base_subset hxD
        · simp only [mem_iUnion, Subtype.exists] at hxopen
          obtain ⟨m, hmd, j, hjE, hxj⟩ := hxopen
          exact E₀.openCell_subset_of_mem (by change j ∈ J₀ m; rwa [hJ₀_eq_of_lt hmd]) hxj
      · intro hmem
        have hc_not : c ∉ E₀.I d := by change c ∉ J₀ d; simp [J₀]
        exact (E₀.disjoint_openCell_subcomplex_of_notMem hc_not).notMem_of_mem_left
          ⟨y.1, mem_ball_zero_iff.2 hy, rfl⟩ hmem
      · exact Subtype.ext ((TauCeti.map_eq_map_iff (C := C) h₁ h₂).1 (congrArg Subtype.val heq)).2
      · have hqE : q.1 ∈ D ∪ ⋃ (m : ℕ) (j : E.I m),
            Topology.RelCWComplex.openCell (C := C) m j.1 := by rw [E.union]; exact q.2
        rcases hqE with hqD | hqopen
        · exact Or.inl (E₀.base_subset hqD)
        · simp only [mem_iUnion] at hqopen; obtain ⟨m, j, hqj⟩ := hqopen
          by_cases hmj : (⟨m, j⟩ : Σ k, E.I k) = ⟨d, ⟨c, hcE⟩⟩
          · obtain ⟨rfl, hj_eq⟩ := Sigma.mk.inj_iff.1 hmj
            have hj_val : j.1 = c := congrArg Subtype.val (eq_of_heq hj_eq)
            rw [hj_val] at hqj; obtain ⟨y, hy_ball, hy_eq⟩ := hqj
            exact Or.inr ⟨⟨y, ball_subset_closedBall hy_ball⟩, Subtype.ext hy_eq⟩
          · left; refine E₀.openCell_subset_of_mem (by
              change j.1 ∈ J₀ m; dsimp only [J₀]; split_ifs with hmd
              · subst hmd
                exact ⟨j.2, fun hmem ↦ hmj (by rw [mem_singleton_iff] at hmem; subst hmem; rfl)⟩
              · exact j.2) hqj

/-- Every finite CW complex in a Hausdorff ambient space is a Euclidean neighborhood retract
(`HasEuclideanNeighborhoodRetract`, Hatcher, *Algebraic Topology*, Theorem A.7). -/
theorem hasEuclideanNeighborhoodRetract_of_finite_cwComplex
    {X : Type*} [TopologicalSpace X] [T2Space X] (C : Set X) [Topology.CWComplex C]
    [Topology.CWComplex.Finite C] :
    HasEuclideanNeighborhoodRetract C := by
  have hENR_empty := hasEuclideanNeighborhoodRetract_of_isEmpty (∅ : Set X)
  have : _root_.Finite (Σ k, Topology.RelCWComplex.cell C k) :=
    Topology.RelCWComplex.finite_cells_of_finite (C := C)
  have hfin_sigma : _root_.Finite (Σ k, (⊤ : Topology.RelCWComplex.Subcomplex C).I k) :=
    Finite.of_surjective
      (fun p : Σ k, Topology.RelCWComplex.cell C k ↦
        (⟨p.1, ⟨p.2, by simp⟩⟩ : Σ k, (⊤ : Topology.RelCWComplex.Subcomplex C).I k))
      fun ⟨k, ⟨c, _⟩⟩ ↦ ⟨⟨k, c⟩, rfl⟩
  exact hasEuclideanNeighborhoodRetract_of_homeomorph
    (Homeomorph.setCongr Topology.RelCWComplex.Subcomplex.coe_top)
    (hasEuclideanNeighborhoodRetract_of_finite_subcomplex (C := C) (D := ∅) isCompact_empty
      hENR_empty (Nat.card (Σ k, (⊤ : Topology.RelCWComplex.Subcomplex C).I k)) ⊤ hfin_sigma rfl)

/-! ### 3. Domain-Authentic Non-Vacuity Witness on `S¹` -/

/-- The unit circle `S¹ ⊆ EuclideanSpace ℝ (Fin 2)` equipped with `TauCeti.sphereCWComplex`
satisfies `HasEuclideanNeighborhoodRetract` with nontrivial carrier. -/
theorem hasEuclideanNeighborhoodRetract_unitCircle :
    Nontrivial (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      HasEuclideanNeighborhoodRetract (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have h2 : Fintype.card (Fin 2) = 1 + 1 := rfl
  let _ : Topology.CWComplex (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    TauCeti.sphereCWComplex h2
  have : Topology.CWComplex.Finite (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    TauCeti.finite_sphereCWComplex h2
  refine ⟨?_, hasEuclideanNeighborhoodRetract_of_finite_cwComplex _⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨⟨e₀, by simpa using he₀⟩, ⟨-e₀, by simpa using he₀⟩, fun h ↦ ?_⟩
  have hval := congrArg (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
    (p.1 : Fin 2 → ℝ) 0) h
  simp [e₀] at hval; norm_num at hval

end Papers.arxiv_2406_02526
