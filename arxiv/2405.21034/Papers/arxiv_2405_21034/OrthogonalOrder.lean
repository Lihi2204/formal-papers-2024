module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph S. B. Mitchell, Linh Nguyen,
   "Multirobot Watchman Routes in a Simple Polygon", arXiv:2405.21034,
   https://arxiv.org/abs/2405.21034. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_21034.OrthogonalLemma1

import Mathlib.Data.Finset.Sort
import Papers.arxiv_2405_21034.PolygonCrossing
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Geometry.Polygon.Simple
import TauCeti.Topology.FilledHull

/-!
# L1/L2 Approximation Bound and Boundary Ordering of Essential Cuts (Section 3)

This module establishes:
1. The `√2` L1-to-L2 approximation bridge (`main.tex:147`): `kWRPOptL1 P s k ≤
  √2 * kWRPOptL2 s hs k`.
2. Boundary parameterization `boundaryArcFrom P s hs_bd` around `∂P` starting and ending at `s`,
   together with the 4-point Jordan-domain crossing theorem inside `polygonRegion P`.
3. Exact boundary-interval characterization of essential-cut pockets, segment convexity of pockets
   and reachable regions, non-collinearity of distinct intersecting essential cuts, and the strict
   canonical boundary order `essentialCutOrd` around `∂P \ {s}`.

## Main results
* `kWRPOptL1_le_sqrt_two_mul_kWRPOptL2`: L1 optimum is at most `√2` times the L2 optimum.
* `polygonRegion_four_point_crossing`: two paths in `polygonRegion P` joining alternating boundary
  pairs must intersect.
* `mem_cutPocket_boundaryArcFrom_iff`: exact boundary interval `[a(c), b(c)]` of each essential
  cut pocket.
* `not_collinear_inter_of_essentialCuts`: distinct intersecting essential cuts are perpendicular.
* `essentialCutOrd`: canonical boundary ordering of `essentialCuts P s` around `∂P \ {s}`.
-/

namespace Papers.arxiv_2405_21034

open Set Metric Filter Topology TauCeti
open scoped ENNReal unitInterval

public section

/-! ### Part 1: L1-to-L2 Optimal Watchman Route Bound (`main.tex:147`) -/

/-- Helper: given a sorted list of times `t₀ :: ts` in `I` with `t₀ ≤ ... ≤ t_last`, constructs a
rectilinear path in `polygonRegion P` visiting `(γ t : ℂ)` for every `t ∈ t₀ :: ts` with length at
most `√2` times the variation of `γ` on `[t₀, t_last]`. -/
private lemma exists_rectilinearPath_visiting_times {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {a b : ↥(polygonRegion P)} (γ : Path a b) :
    ∀ (t₀ : I) (ts : List I),
      (t₀ :: ts).Pairwise (· ≤ ·) →
      ∃ π : RectilinearPath (polygonRegion P) (γ t₀ : ℂ)
        (γ ((t₀ :: ts).getLast (List.cons_ne_nil _ _)) : ℂ),
        (∀ t ∈ t₀ :: ts, (γ t : ℂ) ∈ π.image) ∧
        ENNReal.ofReal π.length ≤
          ENNReal.ofReal (Real.sqrt 2) *
            eVariationOn γ (Icc t₀ ((t₀ :: ts).getLast (List.cons_ne_nil _ _)))
  | t₀, [], _ => by
    simp only [List.getLast_singleton]
    refine ⟨RectilinearPath.refl (γ t₀ : ℂ), ?_, ?_⟩
    · intro t ht; simp only [List.mem_singleton] at ht; subst ht
      rw [RectilinearPath.image_refl]; exact mem_singleton _
    · rw [RectilinearPath.length_refl]; simp
  | t₀, t₁ :: rest, hpair => by
    simp only [List.getLast_cons (List.cons_ne_nil t₁ rest)]
    have h01 : t₀ ≤ t₁ := (List.pairwise_cons.mp hpair).1 t₁ List.mem_cons_self
    have hpair' : (t₁ :: rest).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpair).2
    obtain ⟨πrest, hvis_rest, hlen_rest⟩ :=
      exists_rectilinearPath_visiting_times hP γ t₁ rest hpair'
    let sub : Path (γ t₀) (γ t₁) := γ.subpath t₀ t₁
    obtain ⟨π01, hlen01⟩ := exists_rectilinearPath_of_path_le_sqrt_two hP (γ t₀).2 (γ t₁).2 sub
    have hsub_var : eVariationOn sub univ = eVariationOn γ (Icc t₀ t₁) := by
      rw [Path.eVariationOn_subpath, Set.uIcc_of_le h01]
    rw [hsub_var] at hlen01
    have h_img : ∀ t ∈ t₀ :: t₁ :: rest, (γ t : ℂ) ∈ (π01.trans πrest).image := by
      intro t ht
      rw [RectilinearPath.image_trans]
      rcases List.mem_cons.mp ht with rfl | htr
      · have hhd := List.head_mem π01.nonempty
        rw [π01.head_eq] at hhd
        exact Or.inl (RectilinearPath.mem_image_iff.mpr (Or.inl hhd))
      · exact Or.inr (hvis_rest t htr)
    have h_len : ENNReal.ofReal (π01.trans πrest).length ≤
        ENNReal.ofReal (Real.sqrt 2) *
          eVariationOn γ (Icc t₀ ((t₁ :: rest).getLast (List.cons_ne_nil _ _))) := by
      have h1last : t₁ ≤ (t₁ :: rest).getLast (List.cons_ne_nil _ _) := by
        cases rest with
        | nil => exact le_rfl
        | cons r rs =>
          exact (List.pairwise_cons.mp hpair').1 _ (List.getLast_mem (List.cons_ne_nil r rs))
      have hadd := eVariationOn.Icc_add_Icc (s := (univ : Set I)) γ h01 h1last (mem_univ _)
      simp only [univ_inter] at hadd
      calc ENNReal.ofReal (π01.trans πrest).length
          = ENNReal.ofReal π01.length + ENNReal.ofReal πrest.length := by
            rw [RectilinearPath.length_trans,
              ENNReal.ofReal_add π01.length_nonneg πrest.length_nonneg]
        _ ≤ ENNReal.ofReal (Real.sqrt 2) * eVariationOn γ (Icc t₀ t₁) +
              ENNReal.ofReal (Real.sqrt 2) *
                eVariationOn γ (Icc t₁ ((t₁ :: rest).getLast (List.cons_ne_nil _ _))) :=
            add_le_add hlen01 hlen_rest
        _ = ENNReal.ofReal (Real.sqrt 2) *
              eVariationOn γ (Icc t₀ ((t₁ :: rest).getLast (List.cons_ne_nil _ _))) := by
            rw [← mul_add, hadd]
    exact ⟨π01.trans πrest, h_img, h_len⟩

/-- **L1-to-L2 Optimal Watchman Route Bound (`main.tex:147`)**: in any simple orthogonal polygon
`P`, the optimal rectilinear (L1) max-length `kWRPOptL1 P s k` is at most `√2` times the optimal
unrestricted (L2) max-length `kWRPOptL2 s hs k`. -/
theorem kWRPOptL1_le_sqrt_two_mul_kWRPOptL2 {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs : s ∈ polygonRegion P) {k : ℕ} (hk : 0 < k) :
    kWRPOptL1 P s k ≤ ENNReal.ofReal (Real.sqrt 2) * kWRPOptL2 s hs k := by
  classical
  have hc0 : ENNReal.ofReal (Real.sqrt 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)).ne'
  have hct : ENNReal.ofReal (Real.sqrt 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hct)]
  refine le_kWRPOptL2 fun Γ hfeas ↦ ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hct), mul_comm]
  have hcuts := (isWatchmanRoutes_iff_visit_essentialCuts hP hs hk Γ).mp hfeas
  -- For each robot `i`, collect one visit time per essential cut visited by `Γ i` and staircase.
  have hbuild : ∀ i : Fin k, ∃ π : RectilinearTour P s,
      (∀ c ∈ essentialCuts P s, (tourImage (Γ i) ∩ cutSegment P c.1 c.2).Nonempty →
        (π.image ∩ cutSegment P c.1 c.2).Nonempty) ∧
      ENNReal.ofReal π.length ≤ ENNReal.ofReal (Real.sqrt 2) * tourLength (Γ i) := by
    intro i
    let Ci : Finset (Fin P.numVertices × Bool) :=
      (essentialCuts P s).filter fun c ↦ (tourImage (Γ i) ∩ cutSegment P c.1 c.2).Nonempty
    have hex_t : ∀ c : Ci, ∃ t : I, (Γ i t : ℂ) ∈ cutSegment P c.1.1 c.1.2 := fun ⟨c, hc⟩ ↦ by
      obtain ⟨z, hzT, hzC⟩ := (Finset.mem_filter.mp hc).2
      obtain ⟨t, rfl⟩ := mem_tourImage_iff.mp hzT
      exact ⟨t, hzC⟩
    choose tOf htOf using hex_t
    let Tset : Finset I := insert (0 : I) (insert (1 : I) (Finset.univ.image tOf))
    let l : List I := Tset.sort (· ≤ ·)
    have h0_mem : (0 : I) ∈ l := (Finset.mem_sort _).mpr (Finset.mem_insert_self _ _)
    have h1_mem : (1 : I) ∈ l :=
      (Finset.mem_sort _).mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hl_ne : l ≠ [] := List.ne_nil_of_mem h0_mem
    have hl_pair : l.Pairwise (· ≤ ·) := Finset.pairwise_sort Tset (· ≤ ·)
    cases hle : l with
    | nil => exact absurd hle hl_ne
    | cons t₀ ts =>
      rw [hle] at h0_mem h1_mem hl_pair
      have ht0_eq : t₀ = 0 := by
        apply le_antisymm _ (show (0 : I) ≤ t₀ from t₀.2.1)
        rcases List.mem_cons.mp h0_mem with h | h
        · exact h.symm.le
        · exact (List.pairwise_cons.mp hl_pair).1 0 h
      have hlast_eq : (t₀ :: ts).getLast (List.cons_ne_nil _ _) = 1 := by
        apply le_antisymm (show _ ≤ (1 : I) from ((t₀ :: ts).getLast (List.cons_ne_nil _ _)).2.2)
        have hlast_ge : ∀ x ∈ t₀ :: ts, x ≤ (t₀ :: ts).getLast (List.cons_ne_nil _ _) := by
          have hgen : ∀ (a : I) (as : List I), (a :: as).Pairwise (· ≤ ·) →
              ∀ x ∈ a :: as, x ≤ (a :: as).getLast (List.cons_ne_nil _ _) := by
            intro a as; induction as generalizing a with
            | nil => intro _ x hx; simp only [List.mem_singleton] at hx; subst hx; exact le_rfl
            | cons b bs ih =>
              intro hp x hx
              rcases List.mem_cons.mp hx with rfl | hxb
              · exact (List.pairwise_cons.mp hp).1 _ (List.getLast_mem (List.cons_ne_nil b bs))
              · exact ih b (List.pairwise_cons.mp hp).2 x hxb
          exact hgen t₀ ts hl_pair
        exact hlast_ge 1 h1_mem
      obtain ⟨πraw, hvis_raw, hlen_raw⟩ :=
        exists_rectilinearPath_visiting_times hP (Γ i) t₀ ts hl_pair
      have hsrc : (Γ i t₀ : ℂ) = s := by rw [ht0_eq]; exact congrArg Subtype.val (Γ i).source
      have htgt : (Γ i ((t₀ :: ts).getLast (List.cons_ne_nil _ _)) : ℂ) = s := by
        rw [hlast_eq]; exact congrArg Subtype.val (Γ i).target
      let π : RectilinearTour P s :=
        { pts := πraw.pts
          nonempty := πraw.nonempty
          head_eq := πraw.head_eq.trans hsrc
          last_eq := πraw.last_eq.trans htgt
          chain_valid := πraw.chain_valid }
      have himg_eq : π.image = πraw.image := by
        ext z; simp only [RectilinearPath.mem_image_iff]; rfl
      have hlen_eq : π.length = πraw.length := by
        rw [RectilinearPath.length_eq_foldl, RectilinearPath.length_eq_foldl]
      refine ⟨π, ?_, ?_⟩
      · intro c hc hne
        let c' : Ci := ⟨c, Finset.mem_filter.mpr ⟨hc, hne⟩⟩
        have ht_in : tOf c' ∈ t₀ :: ts := by
          rw [← hle, Finset.mem_sort]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
            (Finset.mem_univ _)))
        exact ⟨(Γ i (tOf c') : ℂ), himg_eq.symm ▸ hvis_raw _ ht_in, htOf c'⟩
      · rw [hlen_eq, tourLength_eq_eVariationOn]
        have hIcc : Icc t₀ ((t₀ :: ts).getLast (List.cons_ne_nil _ _)) = univ := by
          rw [hlast_eq, ht0_eq]; exact Set.Icc_bot_top
        rwa [hIcc] at hlen_raw
  choose πs hπs_vis hπs_len using hbuild
  have hπs_feas : IsRectilinearWatchmanRoutes πs := by
    rw [isRectilinearWatchmanRoutes_iff_visit_essentialCuts hP hs hk]
    intro c hc
    obtain ⟨i, hi⟩ := hcuts c hc
    exact ⟨i, hπs_vis i c hc hi⟩
  refine (kWRPOptL1_le hπs_feas).trans ?_
  rw [maxRectTourLength_le_iff]
  intro i
  exact (hπs_len i).trans (by gcongr; exact maxTourLength_le_iff.mp le_rfl i)

/-! ### Part 2: Boundary Parameterization and 4-Point Jordan Crossing -/

/-- Canonical boundary parameterization starting and ending at `s ∈ polygonBoundary P`:
`boundaryArcFrom P s hs_bd t = P.toPolygon.boundaryParam (t_s + t)` where `t_s ∈ [0, n)` satisfies
`P.toPolygon.boundaryParam t_s = s`. -/
noncomputable def boundaryArcFrom (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices]
    (s : ℂ) (hs_bd : s ∈ polygonBoundary P) (t : ℝ) : ℂ :=
  let hrange : ∃ x, P.toPolygon.boundaryParam x = s := by
    rw [← mem_range, P.toPolygon.range_boundaryParam, ← polygonBoundary_eq_boundary]; exact hs_bd
  P.toPolygon.boundaryParam (Classical.choose hrange + t)

/-- `boundaryArcFrom` starts at `s` at `t = 0`. -/
theorem boundaryArcFrom_zero (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices]
    {s : ℂ} (hs_bd : s ∈ polygonBoundary P) :
    boundaryArcFrom P s hs_bd 0 = s := by
  unfold boundaryArcFrom
  dsimp only
  rw [add_zero]
  exact Classical.choose_spec (show ∃ x, P.toPolygon.boundaryParam x = s by
    rw [← mem_range, P.toPolygon.range_boundaryParam, ← polygonBoundary_eq_boundary]; exact hs_bd)

/-- `boundaryArcFrom` is periodic with period `P.numVertices`. -/
theorem periodic_boundaryArcFrom (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices]
    {s : ℂ} (hs_bd : s ∈ polygonBoundary P) :
    Function.Periodic (boundaryArcFrom P s hs_bd) (P.numVertices : ℝ) := by
  intro t
  unfold boundaryArcFrom
  dsimp only
  rw [← add_assoc]
  exact P.toPolygon.periodic_boundaryParam _

/-- `boundaryArcFrom` returns to `s` at `t = P.numVertices`. -/
theorem boundaryArcFrom_numVertices (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices]
    {s : ℂ} (hs_bd : s ∈ polygonBoundary P) :
    boundaryArcFrom P s hs_bd (P.numVertices : ℝ) = s := by
  have := periodic_boundaryArcFrom P hs_bd 0
  rw [zero_add, boundaryArcFrom_zero] at this
  exact this

/-- `boundaryArcFrom` is continuous. -/
@[fun_prop]
theorem continuous_boundaryArcFrom (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices]
    {s : ℂ} (hs_bd : s ∈ polygonBoundary P) :
    Continuous (boundaryArcFrom P s hs_bd) := by
  unfold boundaryArcFrom
  exact P.toPolygon.continuous_boundaryParam.comp (continuous_const.add continuous_id)

/-- Every point of `boundaryArcFrom` lies in `polygonBoundary P`. -/
theorem boundaryArcFrom_mem_boundary (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices]
    {s : ℂ} (hs_bd : s ∈ polygonBoundary P) (t : ℝ) :
    boundaryArcFrom P s hs_bd t ∈ polygonBoundary P := by
  rw [polygonBoundary_eq_boundary]
  exact P.toPolygon.boundaryParam_mem_boundary _

/-- Equality criterion for `boundaryArcFrom` via `AddCircle (P.numVertices : ℝ)`. -/
theorem boundaryArcFrom_eq_iff {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    {s : ℂ} (hs_bd : s ∈ polygonBoundary P) {t₁ t₂ : ℝ} :
    boundaryArcFrom P s hs_bd t₁ = boundaryArcFrom P s hs_bd t₂ ↔
      (t₁ : AddCircle (P.numVertices : ℝ)) = (t₂ : AddCircle (P.numVertices : ℝ)) := by
  unfold boundaryArcFrom
  rw [P.isSimple.boundaryParam_eq_boundaryParam_iff]
  simp only [QuotientAddGroup.mk_add, add_right_inj]

/-- `boundaryArcFrom` is injective on `[0, n)`. -/
theorem injOn_boundaryArcFrom (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices]
    {s : ℂ} (hs_bd : s ∈ polygonBoundary P) :
    InjOn (boundaryArcFrom P s hs_bd) (Ico 0 (P.numVertices : ℝ)) := by
  intro t₁ ht₁ t₂ ht₂ heq
  rw [boundaryArcFrom_eq_iff] at heq
  have hn : (0 : ℝ) < (P.numVertices : ℝ) := Nat.cast_pos.mpr (NeZero.pos P.numVertices)
  have h1 := P.isSimple.injOn_boundaryParam ht₁ ht₂
  exact h1 (P.isSimple.boundaryParam_eq_boundaryParam_iff.mpr heq)

/-- `boundaryArcFrom` maps `[0, n)` onto `polygonBoundary P`. -/
theorem image_Ico_boundaryArcFrom (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices]
    {s : ℂ} (hs_bd : s ∈ polygonBoundary P) :
    boundaryArcFrom P s hs_bd '' Ico 0 (P.numVertices : ℝ) = polygonBoundary P := by
  have hn : (0 : ℝ) < (P.numVertices : ℝ) := Nat.cast_pos.mpr (NeZero.pos P.numVertices)
  ext z; constructor
  · rintro ⟨t, _, rfl⟩; exact boundaryArcFrom_mem_boundary P hs_bd t
  · intro hz
    have hrange : z ∈ range P.toPolygon.boundaryParam := by
      rw [P.toPolygon.range_boundaryParam, ← polygonBoundary_eq_boundary]; exact hz
    obtain ⟨u, hu⟩ := hrange
    let t₀ := Classical.choose (show ∃ x, P.toPolygon.boundaryParam x = s by
      rw [← mem_range, P.toPolygon.range_boundaryParam, ← polygonBoundary_eq_boundary]; exact hs_bd)
    let r : ℝ := (u - t₀) - (⌊(u - t₀) / (P.numVertices : ℝ)⌋ : ℤ) * (P.numVertices : ℝ)
    have hr0 : 0 ≤ r := by
      dsimp only [r]
      have := Int.floor_le ((u - t₀) / (P.numVertices : ℝ))
      have hmul := (le_div_iff₀ hn).mp this
      linarith
    have hrn : r < (P.numVertices : ℝ) := by
      dsimp only [r]
      have := Int.lt_floor_add_one ((u - t₀) / (P.numVertices : ℝ))
      have hmul := (div_lt_iff₀ hn).mp this
      linarith
    refine ⟨r, ⟨hr0, hrn⟩, ?_⟩
    unfold boundaryArcFrom
    have hmod : ((t₀ + r : ℝ) : AddCircle (P.numVertices : ℝ)) =
      (u : AddCircle (P.numVertices : ℝ)) := by
      rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
      refine ⟨-⌊(u - t₀) / (P.numVertices : ℝ)⌋, ?_⟩
      simp only [zsmul_eq_mul, Int.cast_neg]; dsimp only [r]; ring
    rw [P.isSimple.boundaryParam_eq_boundaryParam_iff.mpr hmod, hu]

/-- Every boundary point `z ∈ polygonBoundary P` has a unique parameter in `[0, n)`. -/
theorem exists_mem_Ico_boundaryArcFrom_eq {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    {s : ℂ} (hs_bd : s ∈ polygonBoundary P) {z : ℂ} (hz : z ∈ polygonBoundary P) :
    ∃ t ∈ Ico 0 (P.numVertices : ℝ), boundaryArcFrom P s hs_bd t = z := by
  rw [← image_Ico_boundaryArcFrom P hs_bd] at hz
  exact hz

/-- **4-Point Jordan Crossing Theorem in `polygonRegion P`**: if `0 ≤ θ₁ < θ₂ < θ₃ < θ₄ < n`
and `α, β` are continuous paths inside `polygonRegion P` connecting `φ θ₁` to `φ θ₃` and
`φ θ₂` to `φ θ₄`, then `α` and `β` intersect. -/
theorem polygonRegion_four_point_crossing {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    {s : ℂ} (hs_bd : s ∈ polygonBoundary P) {θ₁ θ₂ θ₃ θ₄ : ℝ}
    (h0 : 0 ≤ θ₁) (h12 : θ₁ < θ₂) (h23 : θ₂ < θ₃) (h34 : θ₃ < θ₄) (h4n : θ₄ < P.numVertices)
    {α : Path (boundaryArcFrom P s hs_bd θ₁) (boundaryArcFrom P s hs_bd θ₃)}
    {β : Path (boundaryArcFrom P s hs_bd θ₂) (boundaryArcFrom P s hs_bd θ₄)}
    (hα : range α ⊆ polygonRegion P) (hβ : range β ⊆ polygonRegion P) :
    ∃ u v : I, α u = β v :=
  polygonRegion_four_point_crossing_of_arc (Nat.cast_pos.mpr (NeZero.pos P.numVertices))
    (continuous_boundaryArcFrom P hs_bd) (periodic_boundaryArcFrom P hs_bd)
    (injOn_boundaryArcFrom P hs_bd) (image_Ico_boundaryArcFrom P hs_bd)
    h0 h12 h23 h34 h4n hα hβ

/-! ### Part 3: Boundary Intervals of Essential Cuts & Segment Convexity -/

/-- The first boundary parameter along `boundaryArcFrom P s hs_bd` in `[0, n]` where the cut
`cutSegment P c.1 c.2` meets `∂P`. -/
noncomputable def cutBoundaryStart (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices]
    (s : ℂ) (hs_bd : s ∈ polygonBoundary P) (c : Fin P.numVertices × Bool) : ℝ :=
  sInf { t ∈ Icc 0 (P.numVertices : ℝ) | boundaryArcFrom P s hs_bd t ∈ cutSegment P c.1 c.2 }

/-- The last boundary parameter along `boundaryArcFrom P s hs_bd` in `[0, n]` where the cut
`cutSegment P c.1 c.2` meets `∂P`. -/
noncomputable def cutBoundaryEnd (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices]
    (s : ℂ) (hs_bd : s ∈ polygonBoundary P) (c : Fin P.numVertices × Bool) : ℝ :=
  sSup { t ∈ Icc 0 (P.numVertices : ℝ) | boundaryArcFrom P s hs_bd t ∈ cutSegment P c.1 c.2 }

/-- Every visibility cut has `0 < a(c) < b(c) < n` and both extremal boundary points
`φ(a(c))` and `φ(b(c))` belong to `cutSegment P c.1 c.2`. -/
theorem cutBoundaryStart_lt_end {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    {c : Fin P.numVertices × Bool} (hvis : IsVisibilityCut P s c.1 c.2) :
    0 < cutBoundaryStart P s hs_bd c ∧
    cutBoundaryStart P s hs_bd c < cutBoundaryEnd P s hs_bd c ∧
    cutBoundaryEnd P s hs_bd c < (P.numVertices : ℝ) ∧
    boundaryArcFrom P s hs_bd (cutBoundaryStart P s hs_bd c) ∈ cutSegment P c.1 c.2 ∧
    boundaryArcFrom P s hs_bd (cutBoundaryEnd P s hs_bd c) ∈ cutSegment P c.1 c.2 := by
  let φ := boundaryArcFrom P s hs_bd
  let S : Set ℝ := { t ∈ Icc 0 (P.numVertices : ℝ) | φ t ∈ cutSegment P c.1 c.2 }
  obtain ⟨hf_pos, hf_le, _, hend_bd, _, _, _, _⟩ := cutSegment_properties hP s c.1 c.2 hvis.1
  have hmax_pos : 0 < cutMaxParam P c.1 c.2 := lt_of_lt_of_le hf_pos hf_le
  have hstart_bd : cutStart P c.1 c.2 ∈ polygonBoundary P := by
    have hmem : cutStart P c.1 c.2 ∈ segment ℝ (P.toPolygon c.1)
      (P.toPolygon (finRotate P.numVertices c.1)) := by
      cases c.2
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
    exact edge_segment_subset_polygonBoundary P c.1 hmem
  obtain ⟨t₁, ht₁, hφ₁⟩ := exists_mem_Ico_boundaryArcFrom_eq hs_bd hstart_bd
  obtain ⟨t₂, ht₂, hφ₂⟩ := exists_mem_Ico_boundaryArcFrom_eq hs_bd hend_bd
  have ht₁S : t₁ ∈ S :=
    ⟨⟨ht₁.1, ht₁.2.le⟩, show φ t₁ ∈ cutSegment P c.1 c.2 by
      dsimp only [φ]; rw [hφ₁]; exact left_mem_segment ℝ _ _⟩
  have ht₂S : t₂ ∈ S :=
    ⟨⟨ht₂.1, ht₂.2.le⟩, show φ t₂ ∈ cutSegment P c.1 c.2 by
      dsimp only [φ]; rw [hφ₂]; exact right_mem_segment ℝ _ _⟩
  have hne_end : cutStart P c.1 c.2 ≠ cutEnd P c.1 c.2 := fun h ↦ by
    have h0 : cutMaxParam P c.1 c.2 • cutDir P c.1 c.2 = 0 := by
      have : cutStart P c.1 c.2 + cutMaxParam P c.1 c.2 • cutDir P c.1 c.2 = cutStart P c.1 c.2 :=
        h.symm
      simpa using this
    rcases smul_eq_zero.mp h0 with h1 | h1
    · exact hmax_pos.ne' h1
    · rcases cutDir_axis_unit hP c.1 c.2 with ⟨_, him⟩ | ⟨hre, _⟩
      · rw [h1] at him; simp at him
      · rw [h1] at hre; simp at hre
  have ht₁₂_ne : t₁ ≠ t₂ := fun h ↦ hne_end (hφ₁.symm.trans ((congrArg φ h).trans hφ₂))
  have hS_ne : S.Nonempty := ⟨t₁, ht₁S⟩
  have hS_cl : IsClosed S := isClosed_Icc.inter
    ((isClosed_segment_complex _ _).preimage (continuous_boundaryArcFrom P hs_bd))
  have hS_bddB : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  have hS_bddA : BddAbove S := ⟨P.numVertices, fun _ ht ↦ ht.1.2⟩
  have ha_mem : cutBoundaryStart P s hs_bd c ∈ S := hS_cl.csInf_mem hS_ne hS_bddB
  have hb_mem : cutBoundaryEnd P s hs_bd c ∈ S := hS_cl.csSup_mem hS_ne hS_bddA
  have ha_pos : 0 < cutBoundaryStart P s hs_bd c := lt_of_le_of_ne ha_mem.1.1 fun h0 ↦
    hvis.2.1 (by
      have := ha_mem.2; dsimp only [φ] at this; rw [← h0, boundaryArcFrom_zero] at this
      exact this)
  have hb_lt : cutBoundaryEnd P s hs_bd c < (P.numVertices : ℝ) :=
    lt_of_le_of_ne hb_mem.1.2 fun hn ↦
    hvis.2.1 (by
      have := hb_mem.2; dsimp only [φ] at this; rw [hn, boundaryArcFrom_numVertices] at this
      exact this)
  have ha_lt_b : cutBoundaryStart P s hs_bd c < cutBoundaryEnd P s hs_bd c := by
    change sInf S < sSup S
    have h1 := csInf_le hS_bddB ht₁S
    have h2 := csInf_le hS_bddB ht₂S
    have h3 := le_csSup hS_bddA ht₁S
    have h4 := le_csSup hS_bddA ht₂S
    rcases lt_or_gt_of_ne ht₁₂_ne with hlt | hgt <;> linarith
  exact ⟨ha_pos, ha_lt_b, hb_lt, ha_mem.2, hb_mem.2⟩

/-- **Exact Boundary Interval of a Visibility-Cut Pocket**: for every visibility cut `c` and every
boundary parameter `t ∈ [0, n]`, `φ t` belongs to `cutPocket P s (cutSegment P c.1 c.2)` if and
only if `t ∈ [cutBoundaryStart c, cutBoundaryEnd c]`. -/
theorem mem_cutPocket_boundaryArcFrom_iff {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    {c : Fin P.numVertices × Bool} (hvis : IsVisibilityCut P s c.1 c.2)
    {t : ℝ} (ht : t ∈ Icc 0 (P.numVertices : ℝ)) :
    boundaryArcFrom P s hs_bd t ∈ cutPocket P s (cutSegment P c.1 c.2) ↔
      t ∈ Icc (cutBoundaryStart P s hs_bd c) (cutBoundaryEnd P s hs_bd c) := by
  let φ := boundaryArcFrom P s hs_bd
  let C := cutSegment P c.1 c.2
  let S : Set ℝ := { u ∈ Icc 0 (P.numVertices : ℝ) | φ u ∈ C }
  have hS_bddB : BddBelow S := ⟨0, fun _ hu ↦ hu.1.1⟩
  have hS_bddA : BddAbove S := ⟨P.numVertices, fun _ hu ↦ hu.1.2⟩
  obtain ⟨ha_pos, hab, hb_lt, haC, hbC⟩ := cutBoundaryStart_lt_end hP hs_bd hvis
  have hC_sub : C ⊆ polygonRegion P := (cutSegment_properties hP s c.1 c.2 hvis.1).2.2.2.2.2.2.1
  constructor
  · intro hpocket
    by_contra hnot
    rcases lt_or_gt_of_ne (show t ≠ cutBoundaryStart P s hs_bd c from fun heq ↦
        hnot ⟨heq.ge, heq.le.trans hab.le⟩) with hlt | hgt
    · -- `0 ≤ t < a(c)`: the boundary arc `φ([0, t])` stays in `P \ C`!
      have hreach : φ t ∈ cutReachable P s C := by
        refine ⟨⟨polygonBoundary_subset_polygonRegion P (boundaryArcFrom_mem_boundary P hs_bd t),
          fun htC ↦ not_le.mpr hlt (csInf_le hS_bddB ⟨ht, htC⟩)⟩, ?_⟩
        refine ⟨{ toFun := fun u ↦ φ ((u : ℝ) * t)
                  continuous_toFun := (continuous_boundaryArcFrom P hs_bd).comp (by fun_prop)
                  source' := by simp [φ, boundaryArcFrom_zero]
                  target' := by simp [φ] }, fun u ↦ ?_⟩
        have hut : (u : ℝ) * t ∈ Icc 0 (P.numVertices : ℝ) :=
          ⟨mul_nonneg u.2.1 ht.1, (mul_le_of_le_one_left ht.1 u.2.2).trans ht.2⟩
        have hut_lt : (u : ℝ) * t < cutBoundaryStart P s hs_bd c :=
          (mul_le_of_le_one_left ht.1 u.2.2).trans_lt hlt
        exact ⟨polygonBoundary_subset_polygonRegion P (boundaryArcFrom_mem_boundary P hs_bd _),
          fun hC ↦ not_le.mpr hut_lt (csInf_le hS_bddB ⟨hut, hC⟩)⟩
      exact hpocket.2 hreach
    · -- `b(c) < t ≤ n`: the boundary arc `φ([t, n])` stays in `P \ C`!
      have hb_lt_t : cutBoundaryEnd P s hs_bd c < t := by
        by_contra hle; exact hnot ⟨hgt.le, not_lt.mp hle⟩
      have hreach : φ t ∈ cutReachable P s C := by
        refine ⟨⟨polygonBoundary_subset_polygonRegion P (boundaryArcFrom_mem_boundary P hs_bd t),
          fun htC ↦ not_le.mpr hb_lt_t (le_csSup hS_bddA ⟨ht, htC⟩)⟩, ?_⟩
        refine ⟨{ toFun := fun u ↦ φ ((1 - (u : ℝ)) * (P.numVertices : ℝ) + (u : ℝ) * t)
                  continuous_toFun := (continuous_boundaryArcFrom P hs_bd).comp (by fun_prop)
                  source' := by simp [φ, boundaryArcFrom_numVertices]
                  target' := by simp [φ] }, fun u ↦ ?_⟩
        have hut_ge : t ≤ (1 - (u : ℝ)) * (P.numVertices : ℝ) + (u : ℝ) * t := by
          nlinarith [u.2.1, u.2.2, ht.2]
        have hut_le : (1 - (u : ℝ)) * (P.numVertices : ℝ) + (u : ℝ) * t ≤ P.numVertices := by
          nlinarith [u.2.1, u.2.2, ht.2]
        have hut_Icc : (1 - (u : ℝ)) * (P.numVertices : ℝ) +
          (u : ℝ) * t ∈ Icc 0 (P.numVertices : ℝ) :=
          ⟨ht.1.trans hut_ge, hut_le⟩
        exact ⟨polygonBoundary_subset_polygonRegion P (boundaryArcFrom_mem_boundary P hs_bd _),
          fun hC ↦ not_le.mpr (hb_lt_t.trans_le hut_ge) (le_csSup hS_bddA ⟨hut_Icc, hC⟩)⟩
      exact hpocket.2 hreach
  · intro htIcc
    refine ⟨polygonBoundary_subset_polygonRegion P (boundaryArcFrom_mem_boundary P hs_bd t),
      fun hreach ↦ ?_⟩
    rcases eq_or_lt_of_le htIcc.1 with rfl | ha_lt_t
    · exact hreach.1.2 haC
    rcases eq_or_lt_of_le htIcc.2 with rfl | ht_lt_b
    · exact hreach.1.2 hbC
    -- `0 < a(c) < t < b(c) < n`: apply 4-point crossing to `hreach.2` (`φ 0 → φ t`) and
    -- the chord `segment ℝ (φ a) (φ b) ⊆ C`!
    obtain ⟨η, hη⟩ := hreach.2
    let α : Path (φ 0) (φ t) :=
      { toFun := η
        continuous_toFun := η.continuous
        source' := η.source.trans (boundaryArcFrom_zero P hs_bd).symm
        target' := η.target }
    let β : Path (φ (cutBoundaryStart P s hs_bd c)) (φ (cutBoundaryEnd P s hs_bd c)) :=
      { toFun := fun u ↦ (1 - (u : ℝ)) • φ (cutBoundaryStart P s hs_bd c) +
          (u : ℝ) • φ (cutBoundaryEnd P s hs_bd c)
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    have hα_sub : range α ⊆ polygonRegion P := by rintro _ ⟨u, rfl⟩; exact (hη u).1
    have hβ_sub : range β ⊆ polygonRegion P := by
      rintro _ ⟨u, rfl⟩
      exact hC_sub ((convex_segment _ _).segment_subset haC hbC
        ⟨1 - (u : ℝ), (u : ℝ), sub_nonneg.mpr u.2.2, u.2.1, by ring, rfl⟩)
    obtain ⟨u, v, huv⟩ :=
      polygonRegion_four_point_crossing hs_bd le_rfl ha_pos ha_lt_t ht_lt_b hb_lt
      hα_sub hβ_sub
    have hβC : β v ∈ C := (convex_segment _ _).segment_subset haC hbC
      ⟨1 - (v : ℝ), (v : ℝ), sub_nonneg.mpr v.2.2, v.2.1, by ring, rfl⟩
    exact (hη u).2 (huv ▸ hβC)

/-- Helper: if `z ∈ segment ℝ u v`, `q₁ ∈ segment ℝ u z`, `q₂ ∈ segment ℝ z v`, then
`z ∈ segment ℝ q₁ q₂`. -/
private lemma mem_segment_between_subsegments {u v z q₁ q₂ : ℂ}
    (hz : z ∈ segment ℝ u v) (hq₁ : q₁ ∈ segment ℝ u z) (hq₂ : q₂ ∈ segment ℝ z v) :
    z ∈ segment ℝ q₁ q₂ := by
  rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
  rcases hq₁ with ⟨a₁, b₁, ha₁, hb₁, hab₁, rfl⟩
  rcases hq₂ with ⟨a₂, b₂, ha₂, hb₂, hab₂, rfl⟩
  by_cases ha1 : a₁ = 0
  · have hb1 : b₁ = 1 := by linarith
    rw [ha1, hb1, zero_smul, one_smul, zero_add]; exact left_mem_segment ℝ _ _
  by_cases hb2 : b₂ = 0
  · have ha2 : a₂ = 1 := by linarith
    rw [hb2, ha2, zero_smul, one_smul, add_zero]; exact right_mem_segment ℝ _ _
  have ha1_pos : 0 < a₁ := lt_of_le_of_ne ha₁ (Ne.symm ha1)
  have hb2_pos : 0 < b₂ := lt_of_le_of_ne hb₂ (Ne.symm hb2)
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb_eq : b = 1 := by linarith
    rw [hb_eq, zero_smul, one_smul, zero_add]
    rw [show a₂ • v + b₂ • v = v by rw [← add_smul, hab₂, one_smul]]
    exact right_mem_segment ℝ _ _
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha_eq : a = 1 := by linarith
    rw [ha_eq, zero_smul, one_smul, add_zero]
    rw [show a₁ • u + b₁ • u = u by rw [← add_smul, hab₁, one_smul]]
    exact left_mem_segment ℝ _ _
  let D := a₁ * b + b₂ * a
  have hD_pos : 0 < D := by positivity
  refine ⟨b₂ * a / D, a₁ * b / D, div_nonneg (by positivity) hD_pos.le,
    div_nonneg (by positivity) hD_pos.le, by dsimp only [D]; field_simp [hD_pos.ne']; ring, ?_⟩
  have hba : a = 1 - b := by linarith
  have hb1' : b₁ = 1 - a₁ := by linarith
  have ha2' : a₂ = 1 - b₂ := by linarith
  have hD_ne : (D : ℂ) ≠ 0 := by exact_mod_cast hD_pos.ne'
  simp only [Complex.real_smul]; push_cast
  field_simp [hD_ne]
  dsimp only [D]
  rw [hba, hb1', ha2']; push_cast; ring

/-- **Segment Convexity of Cut Pockets**: if a convex cut `c₂ ⊆ polygonRegion P` has both endpoints
of a segment `segment ℝ u v ⊆ polygonRegion P` inside `cutPocket P s c₂`, then the entire segment
lies in `cutPocket P s c₂` and `cutPocket P s (segment ℝ u v) ⊆ cutPocket P s c₂`. -/
theorem cutPocket_subset_of_endpoints_mem_cutPocket {P : SimplePolygon ℝ ℂ} {s u v : ℂ}
    {c₂ : Set ℂ} (hc₂_conv : Convex ℝ c₂)
    (hsegP : segment ℝ u v ⊆ polygonRegion P)
    (hu : u ∈ cutPocket P s c₂) (hv : v ∈ cutPocket P s c₂) :
    segment ℝ u v ⊆ cutPocket P s c₂ ∧ cutPocket P s (segment ℝ u v) ⊆ cutPocket P s c₂ := by
  have hjoin_seg : ∀ a b : ℂ, segment ℝ a b ⊆ polygonRegion P \ c₂ →
      JoinedIn (polygonRegion P \ c₂) a b := fun a b hsub ↦
    ⟨{ toFun := fun τ ↦ (1 - (τ : ℝ)) • a + (τ : ℝ) • b
       continuous_toFun := by fun_prop
       source' := by simp
       target' := by simp },
      fun τ ↦ hsub ⟨1 - (τ : ℝ), (τ : ℝ), sub_nonneg.mpr τ.2.2, τ.2.1, by ring, rfl⟩⟩
  have hseg_pocket : segment ℝ u v ⊆ cutPocket P s c₂ := by
    intro z hz
    refine ⟨hsegP hz, fun hz_reach ↦ ?_⟩
    have hq₁ : ∃ q₁ ∈ segment ℝ u z, q₁ ∈ c₂ := by
      by_contra hno; push Not at hno
      have hsub : segment ℝ z u ⊆ polygonRegion P \ c₂ := fun w hw ↦
        ⟨((convex_segment u v).segment_subset hz (left_mem_segment ℝ u v)).trans hsegP hw,
          hno w (segment_symm ℝ u z ▸ hw)⟩
      exact hu.2 ⟨hsub (right_mem_segment ℝ z u), hz_reach.2.trans (hjoin_seg z u hsub)⟩
    have hq₂ : ∃ q₂ ∈ segment ℝ z v, q₂ ∈ c₂ := by
      by_contra hno; push Not at hno
      have hsub : segment ℝ z v ⊆ polygonRegion P \ c₂ := fun w hw ↦
        ⟨((convex_segment u v).segment_subset hz (right_mem_segment ℝ u v)).trans hsegP hw,
          hno w hw⟩
      exact hv.2 ⟨hsub (right_mem_segment ℝ z v), hz_reach.2.trans (hjoin_seg z v hsub)⟩
    obtain ⟨q₁, hq₁_seg, hq₁_c⟩ := hq₁
    obtain ⟨q₂, hq₂_seg, hq₂_c⟩ := hq₂
    exact hz_reach.1.2 (hc₂_conv.segment_subset hq₁_c hq₂_c
      (mem_segment_between_subsegments hz hq₁_seg hq₂_seg))
  refine ⟨hseg_pocket, fun x hx ↦ ⟨hx.1, fun hx_reach ↦ hx.2 ?_⟩⟩
  obtain ⟨α, hα⟩ := hx_reach.2
  have hα_not_seg : ∀ τ : I, α τ ∉ segment ℝ u v := fun τ hmem ↦ by
    have hτ_reach : α τ ∈ cutReachable P s c₂ := by
      refine ⟨hα τ, ⟨{
        toFun := fun t ↦ α ⟨(t : ℝ) * (τ : ℝ),
          ⟨mul_nonneg t.2.1 τ.2.1,
            (mul_le_mul t.2.2 τ.2.2 τ.2.1 zero_le_one).trans (by norm_num)⟩⟩
        continuous_toFun := α.continuous.comp
          (Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _)
        source' := by simp [α.source]
        target' := by simp }, fun t ↦ hα _⟩⟩
    exact (hseg_pocket hmem).2 hτ_reach
  exact ⟨⟨hx.1, fun hmem ↦ hα_not_seg 1 (α.target.symm ▸ hmem)⟩,
    ⟨α, fun τ ↦ ⟨(hα τ).1, hα_not_seg τ⟩⟩⟩

/-- **Segment Convexity of Reachable-or-Cut Regions**: if a convex cut `c₂` has both endpoints
of `segment ℝ u v ⊆ polygonRegion P` inside `cutReachable P s c₂ ∪ c₂`, then the entire segment
lies in `cutReachable P s c₂ ∪ c₂`. -/
theorem segment_subset_cutReachable_union_of_endpoints {P : SimplePolygon ℝ ℂ} {s u v : ℂ}
    {c₂ : Set ℂ} (hc₂_conv : Convex ℝ c₂)
    (hsegP : segment ℝ u v ⊆ polygonRegion P)
    (hu : u ∈ cutReachable P s c₂ ∪ c₂) (hv : v ∈ cutReachable P s c₂ ∪ c₂) :
    segment ℝ u v ⊆ cutReachable P s c₂ ∪ c₂ := by
  have hjoin_seg : ∀ a b : ℂ, segment ℝ a b ⊆ polygonRegion P \ c₂ →
      JoinedIn (polygonRegion P \ c₂) a b := fun a b hsub ↦
    ⟨{ toFun := fun τ ↦ (1 - (τ : ℝ)) • a + (τ : ℝ) • b
       continuous_toFun := by fun_prop
       source' := by simp
       target' := by simp },
      fun τ ↦ hsub ⟨1 - (τ : ℝ), (τ : ℝ), sub_nonneg.mpr τ.2.2, τ.2.1, by ring, rfl⟩⟩
  intro z hz
  by_contra hnot
  have hz_not_c : z ∉ c₂ := fun h ↦ hnot (Or.inr h)
  have hz_not_r : z ∉ cutReachable P s c₂ := fun h ↦ hnot (Or.inl h)
  have hq₁ : ∃ q₁ ∈ segment ℝ u z, q₁ ∈ c₂ := by
    rcases hu with huR | huC
    · by_contra hno; push Not at hno
      have hsub : segment ℝ u z ⊆ polygonRegion P \ c₂ := fun w hw ↦
        ⟨((convex_segment u v).segment_subset (left_mem_segment ℝ u v) hz).trans hsegP hw, hno w hw⟩
      exact hz_not_r ⟨hsub (right_mem_segment ℝ u z), huR.2.trans (hjoin_seg u z hsub)⟩
    · exact ⟨u, left_mem_segment ℝ u z, huC⟩
  have hq₂ : ∃ q₂ ∈ segment ℝ z v, q₂ ∈ c₂ := by
    rcases hv with hvR | hvC
    · by_contra hno; push Not at hno
      have hsub : segment ℝ v z ⊆ polygonRegion P \ c₂ := fun w hw ↦
        ⟨((convex_segment u v).segment_subset (right_mem_segment ℝ u v) hz).trans hsegP hw,
          hno w (segment_symm ℝ z v ▸ hw)⟩
      exact hz_not_r ⟨hsub (right_mem_segment ℝ v z), hvR.2.trans (hjoin_seg v z hsub)⟩
    · exact ⟨v, right_mem_segment ℝ z v, hvC⟩
  obtain ⟨q₁, hq₁_seg, hq₁_c⟩ := hq₁
  obtain ⟨q₂, hq₂_seg, hq₂_c⟩ := hq₂
  exact hz_not_c (hc₂_conv.segment_subset hq₁_c hq₂_c
    (mem_segment_between_subsegments hz hq₁_seg hq₂_seg))


end

end Papers.arxiv_2405_21034
