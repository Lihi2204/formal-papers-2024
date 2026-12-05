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

public import Papers.arxiv_2405_21034.Defs
public import Papers.arxiv_2405_21034.OrthogonalDP
public import Papers.arxiv_2405_21034.OrthogonalCuts
public import Papers.arxiv_2405_21034.OrthogonalCutSep
public import Papers.arxiv_2405_21034.OrthogonalCorollary1
public import Papers.arxiv_2405_21034.OrthogonalLemma2
public import Papers.arxiv_2405_21034.HananGrid
import Papers.arxiv_2405_21034.HananSnap
import Papers.arxiv_2405_21034.OrthogonalOrder
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 Algorithms & Theorem 1: Exact DP, FPTAS, and L2 $(\sqrt{2} + \varepsilon)$ Approximation

This module completes Section 3 of Mitchell and Nguyen (arXiv:2405.21034, `main.tex:102-151`):

- **Exact Pseudopolynomial DP (`toHananCutInstance`, `exact_dp_orthogonal_kWRP`,
  `main.tex:102-128`)**: for integer-vertex simple orthogonal polygons with integer anchor
  $s \in \partial P$, instantiates `HananCutInstance` on the Hanan grid inside `polygonRegion P`,
  proves exactness of `dpTable k L` against `kWRPOptL1 P s k`, and establishes the
  $O(n^{2k+3} L^k)$ and $O(n^{3k+3} D^k)$ transition bounds (with APSP solved by
  `Cslib.Query.floydWarshall` in `OrthogonalDP`).
- **Real-Vertex Bucketed FPTAS (`realFptasDPTable`, `anchored_kWRP_fptas_L1`,
  `main.tex:129-146`)**: for arbitrary simple orthogonal polygons, rounds geodesic hops into
  $M = \lceil n k / \varepsilon \rceil$ uniform buckets of width $\Delta = L / M$ and proves
  a $(1 + \varepsilon)$-approximation in at most $k n^{2k+3} (M + 1)^k$ DP transitions.
- **Theorem 1 & Remark (`anchored_kWRP_fptas_L1_and_approx_L2`, `main.tex:147-151`)**:
  combines the L1 FPTAS with `kWRPOptL1_le_sqrt_two_mul_kWRPOptL2` to obtain a polynomial-time
  $(\sqrt{2} + \varepsilon)$-approximation for the unrestricted L2 anchored $k$-WRP.
-/

open Set Metric Filter Topology TauCeti
open scoped ENNReal

namespace Papers.arxiv_2405_21034

open HananCutInstance (fptasBuckets div_le_fptasBuckets)

public section

/-! ### Part 1: Exact Pseudopolynomial DP Bridge for Integer Polygons (`main.tex:102-128`) -/

/-- The finite set of Hanan grid points lying inside `polygonRegion P`. -/
noncomputable def hananGridInPolygon (P : SimplePolygon ℝ ℂ) (s : ℂ) : Finset ℂ := by
  classical
  exact (hananGridPoints P s).filter fun z ↦ z ∈ polygonRegion P

private lemma mem_hananGridInPolygon {P : SimplePolygon ℝ ℂ} {s z : ℂ}
    (hz : z ∈ hananGridInPolygon P s) : z ∈ hananGridPoints P s ∧ z ∈ polygonRegion P := by
  classical
  exact Finset.mem_filter.mp hz

private lemma hananGridInPolygon_card_le_sq {P : SimplePolygon ℝ ℂ}
    (hP : IsOrthogonalPolygon P) (s : ℂ) :
    (hananGridInPolygon P s).card ≤ P.numVertices ^ 2 := by
  classical
  exact (Finset.card_filter_le _ _).trans (hananGridPoints_card_le_sq hP s)

private lemma start_mem_hananGridInPolygon {P : SimplePolygon ℝ ℂ} {s : ℂ}
    (hs : s ∈ polygonRegion P) : s ∈ hananGridInPolygon P s := by
  classical
  exact Finset.mem_filter.mpr ⟨start_mem_hananGridPoints P s, hs⟩

/-- When `P` has integer vertices and `s` has integer coordinates, the L1 geodesic distance between
any two points of `hananGridInPolygon P s` is a natural number. -/
private lemma exists_nat_l1GeodesicEDist {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) (hInt : HasIntegerVertices P)
    {s : ℂ} (hs_re : ∃ a : ℤ, s.re = a) (hs_im : ∃ b : ℤ, s.im = b)
    {a b : ℂ} (ha : a ∈ hananGridInPolygon P s) (hb : b ∈ hananGridInPolygon P s) :
    ∃ d : ℕ, l1GeodesicEDist P a b = ENNReal.ofReal (d : ℝ) := by
  classical
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  obtain ⟨π, hlen, _, hptsG⟩ := exists_exact_hananGrid_shortest_path hP s ha'.2 hb'.2 ha'.1 hb'.1
  have hstep_nat : ∀ z₁ z₂ : ℂ, z₁ ∈ hananGridPoints P s → z₂ ∈ hananGridPoints P s →
      ∃ m : ℕ, l1Dist z₁ z₂ = (m : ℝ) := by
    intro z₁ z₂ hz₁ hz₂
    obtain ⟨⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩⟩ := hananGridPoints_integerCoords hInt hs_re hs_im hz₁
    obtain ⟨⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩⟩ := hananGridPoints_integerCoords hInt hs_re hs_im hz₂
    refine ⟨(x₁ - x₂).natAbs + (y₁ - y₂).natAbs, ?_⟩
    rw [l1Dist_eq, hx₁, hx₂, hy₁, hy₂, Nat.cast_add]
    have hre : |((x₁ : ℝ) - (x₂ : ℝ))| = ((x₁ - x₂).natAbs : ℝ) := by
      rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs]; simp
    have him : |((y₁ : ℝ) - (y₂ : ℝ))| = ((y₁ - y₂).natAbs : ℝ) := by
      rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs]; simp
    rw [hre, him]
  have hfold_nat : ∀ l : List ℂ, (∀ z ∈ l, z ∈ hananGridPoints P s) →
      ∃ d : ℕ, (l.zip l.tail).foldl (fun acc e ↦ acc + l1Dist e.1 e.2) 0 = (d : ℝ) := by
    intro l
    induction l with
    | nil => intro _; exact ⟨0, by simp⟩
    | cons x xs ih =>
      intro hl
      cases xs with
      | nil => exact ⟨0, by simp⟩
      | cons y ys =>
        obtain ⟨m, hm⟩ := hstep_nat x y (hl x List.mem_cons_self)
          (hl y (List.mem_cons_of_mem _ List.mem_cons_self))
        obtain ⟨d, hd⟩ := ih (fun z hz ↦ hl z (List.mem_cons_of_mem _ hz))
        simp only [List.tail_cons] at hd
        refine ⟨m + d, ?_⟩
        simp only [List.tail_cons, List.zip_cons_cons, List.foldl_cons, zero_add]
        have hshift : ∀ (es : List (ℂ × ℂ)) (init : ℝ),
            es.foldl (fun acc e ↦ acc + l1Dist e.1 e.2) init =
              init + es.foldl (fun acc e ↦ acc + l1Dist e.1 e.2) 0 := by
          intro es
          induction es with
          | nil => intro init; simp
          | cons e es ihe =>
            intro init
            simp only [List.foldl_cons, zero_add]
            rw [ihe, ihe (l1Dist e.1 e.2), add_assoc]
        rw [hshift, hm, hd, Nat.cast_add]
  obtain ⟨d, hd⟩ := hfold_nat π.pts hptsG
  refine ⟨d, ?_⟩
  rw [← hlen, RectilinearPath.length_eq_foldl, hd]

/-- Canonical enumeration of `hananGridInPolygon P s`. -/
noncomputable def hananGridEquiv (P : SimplePolygon ℝ ℂ) (s : ℂ) :
    Fin (hananGridInPolygon P s).card ≃ { z : ℂ // z ∈ hananGridInPolygon P s } :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (hananGridInPolygon P s))).symm

/-- Construct the concrete `HananCutInstance` for an integer-vertex simple orthogonal polygon `P`
with integer boundary anchor `s ∈ ∂P` (`main.tex:102-128`). -/
noncomputable def toHananCutInstance {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) (hInt : HasIntegerVertices P)
    {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    (hs_re : ∃ a : ℤ, s.re = a) (hs_im : ∃ b : ℤ, s.im = b) : HananCutInstance := by
  classical
  let e := hananGridEquiv P s
  let hs := polygonBoundary_subset_polygonRegion P hs_bd
  let distFn : Fin (hananGridInPolygon P s).card → Fin (hananGridInPolygon P s).card → ℕ :=
    fun u v ↦ Classical.choose (exists_nat_l1GeodesicEDist hP hInt hs_re hs_im (e u).2 (e v).2)
  have hdist_spec : ∀ u v, l1GeodesicEDist P (e u).1 (e v).1 = ENNReal.ofReal (distFn u v : ℝ) :=
    fun u v ↦ Classical.choose_spec (exists_nat_l1GeodesicEDist hP hInt hs_re hs_im (e u).2 (e v).2)
  let projFn : Fin (hananGridInPolygon P s).card → Fin (essentialCuts P s).card →
      Fin (hananGridInPolygon P s).card := fun u j ↦
    let huP : (e u).1 ∈ polygonRegion P := (Finset.mem_filter.mp (e u).2).2
    let huG : (e u).1 ∈ hananGridPoints P s := (Finset.mem_filter.mp (e u).2).1
    e.symm ⟨cutProj hP hs_bd (e u).1 huP j, Finset.mem_filter.mpr
      ⟨cutProj_mem_hananGridPoints hP hs_bd huP huG j, cutProj_mem_polygonRegion hP hs_bd huP j⟩⟩
  exact
    { numPts := (hananGridInPolygon P s).card
      numCuts := (essentialCuts P s).card
      sIdx := e.symm ⟨s, start_mem_hananGridInPolygon hs⟩
      cutPts := fun j ↦ Finset.univ.filter fun u ↦
        (e u).1 ∈ cutSegment P (essentialCutOrd P hP hs_bd j).1.1
          (essentialCutOrd P hP hs_bd j).1.2
      dist := distFn
      proj := projFn
      dist_self := fun u ↦ by
        have h := hdist_spec u u
        rw [l1GeodesicEDist_self] at h
        have h0 : (distFn u u : ℝ) ≤ 0 := ENNReal.ofReal_eq_zero.mp h.symm
        exact_mod_cast le_antisymm h0 (Nat.cast_nonneg _)
      dist_symm := fun u v ↦ by
        have h1 := hdist_spec u v
        have h2 := hdist_spec v u
        rw [l1GeodesicEDist_comm, h2] at h1
        have hEq : (distFn v u : ℝ) = (distFn u v : ℝ) :=
          (ENNReal.ofReal_eq_ofReal_iff (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp h1
        exact_mod_cast hEq.symm
      dist_triangle := fun u v w ↦ by
        have htri := l1GeodesicEDist_triangle P (e u).1 (e v).1 (e w).1
        rw [hdist_spec u w, hdist_spec u v, hdist_spec v w,
          ← ENNReal.ofReal_add (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at htri
        have hle := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (Nat.cast_nonneg _)
          (Nat.cast_nonneg _))).mp htri
        exact_mod_cast hle
      proj_mem := fun u j ↦ by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [projFn]
        rw [e.apply_symm_apply]
        exact cutProj_mem_cutSegment hP hs_bd (Finset.mem_filter.mp (e u).2).2 j
      dist_proj_add := fun u j p hp ↦ by
        have hp_cut := (Finset.mem_filter.mp hp).2
        have huP : (e u).1 ∈ polygonRegion P := (Finset.mem_filter.mp (e u).2).2
        have hadd := cutProj_geodesic_add hP hs_bd huP j hp_cut
        have hpeq : (e (projFn u j)).1 = cutProj hP hs_bd (e u).1 huP j := by
          dsimp only [projFn]; rw [e.apply_symm_apply]
        rw [← hpeq, hdist_spec u p, hdist_spec u (projFn u j), hdist_spec (projFn u j) p,
          ← ENNReal.ofReal_add (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at hadd
        have hEq := (ENNReal.ofReal_eq_ofReal_iff (Nat.cast_nonneg _)
          (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).mp hadd
        exact_mod_cast hEq }

/-- Helper equating `toHananCutInstance`'s greedy tour length to `l1GeodesicChainEDist`. -/
private lemma toHananCutInstance_greedyTourLen_eq {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) (hInt : HasIntegerVertices P)
    {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    (hs_re : ∃ a : ℤ, s.re = a) (hs_im : ∃ b : ℤ, s.im = b)
    (cs : List (Fin (essentialCuts P s).card)) :
    let I := toHananCutInstance hP hInt hs_bd hs_re hs_im
    ENNReal.ofReal (I.greedyTourLen cs : ℝ) =
      l1GeodesicChainEDist P s
        (greedyCutChain hP hs_bd s (polygonBoundary_subset_polygonRegion P hs_bd) cs) := by
  classical
  intro I
  let e := hananGridEquiv P s
  have hdist : ∀ u v : Fin I.numPts,
      ENNReal.ofReal (I.dist u v : ℝ) = l1GeodesicEDist P (e u).1 (e v).1 := fun u v ↦
    (Classical.choose_spec (exists_nat_l1GeodesicEDist hP hInt hs_re hs_im (e u).2 (e v).2)).symm
  have hsIdx_eq : (e I.sIdx).1 = s := by
    change (e (e.symm ⟨s, _⟩)).1 = s
    rw [e.apply_symm_apply]
  have hproj_eq : ∀ (u : Fin I.numPts) (hu : (e u).1 ∈ polygonRegion P)
      (j : Fin (essentialCuts P s).card),
      (e (I.proj u j)).1 = cutProj hP hs_bd (e u).1 hu j := fun u hu j ↦ by
    change (e (e.symm ⟨cutProj hP hs_bd (e u).1 _ j, _⟩)).1 = _
    rw [e.apply_symm_apply]
  have hwalk : ∀ (l : List (Fin (essentialCuts P s).card)) (u : Fin I.numPts)
      (hu : (e u).1 ∈ polygonRegion P),
      ENNReal.ofReal ((I.greedyWalk u l).2 : ℝ) + l1GeodesicEDist P (e (I.greedyWalk u l).1).1 s =
        l1GeodesicOpenChainEDist P (e u).1 (greedyCutChain hP hs_bd (e u).1 hu l) s := by
    intro l
    induction l with
    | nil =>
      intro u hu
      have hwn : I.greedyWalk u ([] : List (Fin (essentialCuts P s).card)) = (u, 0) :=
        I.greedyWalk_nil u
      rw [hwn, greedyCutChain_nil, l1GeodesicOpenChainEDist_nil]
      simp
    | cons j rest ih =>
      intro u hu
      have hwc : I.greedyWalk u (j :: rest) =
          let p' := I.proj u j
          let res := I.greedyWalk p' rest
          (res.1, I.dist u p' + res.2) := I.greedyWalk_cons u j rest
      have hpP : (e (I.proj u j)).1 ∈ polygonRegion P :=
        (mem_hananGridInPolygon (e (I.proj u j)).2).2
      have hih := ih (I.proj u j) hpP
      have hpeq := hproj_eq u hu j
      have hchain_eq : greedyCutChain hP hs_bd (e (I.proj u j)).1 hpP rest =
          greedyCutChain hP hs_bd (cutProj hP hs_bd (e u).1 hu j)
            (cutProj_mem_polygonRegion hP hs_bd hu j) rest := by
        congr 1
      rw [hchain_eq, hpeq] at hih
      calc ENNReal.ofReal ((I.greedyWalk u (j :: rest)).2 : ℝ) +
              l1GeodesicEDist P (e (I.greedyWalk u (j :: rest)).1).1 s
          = ENNReal.ofReal ((I.dist u (I.proj u j) +
                (I.greedyWalk (I.proj u j) rest).2 : ℕ) : ℝ) +
              l1GeodesicEDist P (e (I.greedyWalk (I.proj u j) rest).1).1 s :=
            congrArg (fun res ↦
              ENNReal.ofReal (res.2 : ℝ) + l1GeodesicEDist P (e res.1).1 s) hwc
        _ = ENNReal.ofReal (I.dist u (I.proj u j) : ℝ) +
              (ENNReal.ofReal ((I.greedyWalk (I.proj u j) rest).2 : ℝ) +
                l1GeodesicEDist P (e (I.greedyWalk (I.proj u j) rest).1).1 s) := by
            rw [Nat.cast_add, ENNReal.ofReal_add (Nat.cast_nonneg _) (Nat.cast_nonneg _),
              add_assoc]
        _ = l1GeodesicEDist P (e u).1 (cutProj hP hs_bd (e u).1 hu j) +
              l1GeodesicOpenChainEDist P (cutProj hP hs_bd (e u).1 hu j)
                (greedyCutChain hP hs_bd (cutProj hP hs_bd (e u).1 hu j)
                  (cutProj_mem_polygonRegion hP hs_bd hu j) rest) s := by
            rw [hdist u (I.proj u j), hproj_eq u hu j, hih]
        _ = l1GeodesicOpenChainEDist P (e u).1
              (greedyCutChain hP hs_bd (e u).1 hu (j :: rest)) s := by
            rw [greedyCutChain_cons, l1GeodesicOpenChainEDist_cons]
  cases cs with
  | nil =>
    have ht0 : I.greedyTourLen ([] : List (Fin (essentialCuts P s).card)) = 0 := I.greedyTourLen_nil
    rw [ht0, greedyCutChain_nil, l1GeodesicChainEDist_nil]
    simp
  | cons j rest =>
    have htc : I.greedyTourLen (j :: rest) =
        (I.greedyWalk I.sIdx (j :: rest)).2 + I.dist (I.greedyWalk I.sIdx (j :: rest)).1 I.sIdx :=
      I.greedyTourLen_eq_add_return (j :: rest)
    have hsP : (e I.sIdx).1 ∈ polygonRegion P := (mem_hananGridInPolygon (e I.sIdx).2).2
    have hw := hwalk (j :: rest) I.sIdx hsP
    have hchain_eq : greedyCutChain hP hs_bd (e I.sIdx).1 hsP (j :: rest) =
        greedyCutChain hP hs_bd s (polygonBoundary_subset_polygonRegion P hs_bd) (j :: rest) := by
      congr 1
    calc ENNReal.ofReal (I.greedyTourLen (j :: rest) : ℝ)
        = ENNReal.ofReal (((I.greedyWalk I.sIdx (j :: rest)).2 +
            I.dist (I.greedyWalk I.sIdx (j :: rest)).1 I.sIdx : ℕ) : ℝ) :=
          congrArg (fun m : ℕ ↦ ENNReal.ofReal (m : ℝ)) htc
      _ = ENNReal.ofReal ((I.greedyWalk I.sIdx (j :: rest)).2 : ℝ) +
            l1GeodesicEDist P (e (I.greedyWalk I.sIdx (j :: rest)).1).1 s := by
          rw [Nat.cast_add, ENNReal.ofReal_add (Nat.cast_nonneg _) (Nat.cast_nonneg _),
            hdist _ I.sIdx, hsIdx_eq]
      _ = l1GeodesicOpenChainEDist P (e I.sIdx).1
            (greedyCutChain hP hs_bd (e I.sIdx).1 hsP (j :: rest)) s := hw
      _ = l1GeodesicChainEDist P s
            (greedyCutChain hP hs_bd s
              (polygonBoundary_subset_polygonRegion P hs_bd) (j :: rest)) := by
          rw [hchain_eq, hsIdx_eq, greedyCutChain_cons, l1GeodesicOpenChainEDist_cons,
            l1GeodesicChainEDist_cons]

/-- `toHananCutInstance` has exact `optMaxLen` equal to `kWRPOptL1 P s k` and `singleOptLen` equal
to `singleOrthOptL1 P s`. -/
theorem toHananCutInstance_optMaxLen {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) (hInt : HasIntegerVertices P)
    {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    (hs_re : ∃ a : ℤ, s.re = a) (hs_im : ∃ b : ℤ, s.im = b)
    {k : ℕ} (hk : 0 < k) :
    let I := toHananCutInstance hP hInt hs_bd hs_re hs_im
    ENNReal.ofReal (I.optMaxLen k hk : ℝ) = kWRPOptL1 P s k ∧
    ENNReal.ofReal (I.singleOptLen : ℝ) = singleOrthOptL1 P s := by
  classical
  intro I
  have hassign_eq : ∀ {r : ℕ} (assign : Fin (essentialCuts P s).card → Fin r),
      ENNReal.ofReal (I.assignMaxLen assign : ℝ) = greedyAssignMaxEDist hP hs_bd assign := by
    intro r assign
    have hasg : I.assignMaxLen assign =
        Finset.univ.sup fun i : Fin r ↦
          I.greedyTourLen ((List.finRange (essentialCuts P s).card).filter fun x ↦ assign x == i) :=
      I.assignMaxLen_eq_sup_greedyTourLen assign
    rw [hasg]
    have hmono : Monotone (fun x : ℕ ↦ ENNReal.ofReal (x : ℝ)) := fun a b hab ↦
      ENNReal.ofReal_le_ofReal (Nat.cast_le.mpr hab)
    let fTour : Fin r → ℕ := fun i ↦
      I.greedyTourLen ((List.finRange (essentialCuts P s).card).filter fun x ↦ assign x == i)
    have hsup : ENNReal.ofReal ((Finset.univ.sup fTour : ℕ) : ℝ) =
        Finset.univ.sup fun i : Fin r ↦ ENNReal.ofReal (fTour i : ℝ) := by
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp
      · have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
        apply le_antisymm
        · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Fin r)))
            Finset.univ_nonempty fTour
          rw [hi]
          exact Finset.le_sup
            (f := fun j : Fin r ↦ ENNReal.ofReal (fTour j : ℝ)) (Finset.mem_univ i)
        · refine Finset.sup_le fun i _ ↦ hmono (Finset.le_sup (f := fTour) (Finset.mem_univ i))
    change ENNReal.ofReal ((Finset.univ.sup fTour : ℕ) : ℝ) = _
    rw [hsup]
    apply le_antisymm
    · refine Finset.sup_le fun i _ ↦ ?_
      have hle := greedyAssignTourEDist_le_max hP hs_bd assign i
      rw [greedyAssignTourEDist_eq, assignedCutList_eq_filter] at hle
      exact (toHananCutInstance_greedyTourLen_eq hP hInt hs_bd hs_re hs_im _).trans_le hle
    · rw [greedyAssignMaxEDist_le_iff]
      intro i
      rw [greedyAssignTourEDist_eq, assignedCutList_eq_filter]
      exact (toHananCutInstance_greedyTourLen_eq hP hInt hs_bd hs_re hs_im _).symm.trans_le
        (Finset.le_sup (f := fun j : Fin r ↦ ENNReal.ofReal (fTour j : ℝ)) (Finset.mem_univ i))
  constructor
  · have : Nonempty (Fin (essentialCuts P s).card → Fin k) := ⟨fun _ ↦ ⟨0, hk⟩⟩
    rw [kWRPOptL1_eq_inf_assign hP hs_bd hk]
    apply le_antisymm
    · refine Finset.le_inf' Finset.univ_nonempty _ fun assign _ ↦ ?_
      rw [← hassign_eq assign]
      exact ENNReal.ofReal_le_ofReal (Nat.cast_le.mpr (I.optMaxLen_le hk assign))
    · obtain ⟨assign, hopt⟩ := I.exists_opt_assignment hk
      rw [← hopt, hassign_eq assign]
      exact Finset.inf'_le _ (Finset.mem_univ assign)
  · have : Nonempty (Fin (essentialCuts P s).card → Fin 1) := ⟨fun _ ↦ 0⟩
    rw [singleOrthOptL1_eq, kWRPOptL1_eq_inf_assign hP hs_bd zero_lt_one]
    have huniq : ∀ assign : Fin (essentialCuts P s).card → Fin 1, assign = fun _ ↦ 0 :=
      fun assign ↦ funext fun j ↦ Subsingleton.elim (assign j) 0
    have hinf_eq : Finset.univ.inf' Finset.univ_nonempty
        (fun assign : Fin (essentialCuts P s).card → Fin 1 ↦ greedyAssignMaxEDist hP hs_bd assign) =
        greedyAssignMaxEDist hP hs_bd (fun _ ↦ (0 : Fin 1)) := by
      apply le_antisymm
      · exact Finset.inf'_le _ (Finset.mem_univ _)
      · refine Finset.le_inf' _ _ fun assign _ ↦ by rw [huniq assign]
    rw [hinf_eq, ← hassign_eq (fun _ ↦ (0 : Fin 1)), I.singleOptLen_eq_assignMaxLen_one]
    rfl

/-- **Exact Pseudopolynomial DP Theorem (`main.tex:102-128`)**:
For any integer-vertex simple orthogonal polygon `P` with integer boundary anchor `s ∈ ∂P`,
`k > 0`, and integer maximum edge length `D` (`maxEdgeLength P ≤ D`), let
`I := toHananCutInstance hP hInt hs_bd hs_re hs_im` and `L := I.singleOptLen`. Then:
1. `I.dpTable k L` computes the exact optimal L1 value `kWRPOptL1 P s k` (`exactDP_optimal`);
2. The DP transition count satisfies `I.dpTransitionOps k L ≤ k * n^(2k+3) * (L + 1)^k`
   and `I.dpTransitionOps k L ≤ k * n^(3k+3) * (D + 1)^k` (`main.tex:127`). -/
theorem exact_dp_orthogonal_kWRP {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) (hInt : HasIntegerVertices P)
    {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    (hs_re : ∃ a : ℤ, s.re = a) (hs_im : ∃ b : ℤ, s.im = b)
    {k D : ℕ} (hk : 0 < k) (hD : maxEdgeLength P ≤ (D : ℝ)) :
    let I := toHananCutInstance hP hInt hs_bd hs_re hs_im
    let L := I.singleOptLen
    ((∃ cfg : I.DPConfig k L, I.dpTable k L I.numCuts le_rfl cfg = true ∧
        ENNReal.ofReal (I.dpConfigCost cfg : ℝ) = kWRPOptL1 P s k) ∧
     (∀ cfg : I.DPConfig k L, I.dpTable k L I.numCuts le_rfl cfg = true →
        kWRPOptL1 P s k ≤ ENNReal.ofReal (I.dpConfigCost cfg : ℝ))) ∧
    I.dpTransitionOps k L ≤ k * P.numVertices ^ (2 * k + 3) * (L + 1) ^ k ∧
    I.dpTransitionOps k L ≤ k * P.numVertices ^ (3 * k + 3) * (D + 1) ^ k := by
  intro I L
  have hopt := toHananCutInstance_optMaxLen hP hInt hs_bd hs_re hs_im hk
  have hexact := I.exactDP_optimal hk (I.optMaxLen_le_singleOptLen hk)
  have hm : I.numCuts ≤ P.numVertices :=
    Nat.le_of_succ_le (essentialCuts_card_add_one_le hP
      (polygonBoundary_subset_polygonRegion P hs_bd))
  have hV : I.numPts ≤ P.numVertices ^ 2 := hananGridInPolygon_card_le_sq hP s
  have hL_le_nD : L ≤ P.numVertices * D := by
    have h1 : ENNReal.ofReal (L : ℝ) ≤ ENNReal.ofReal ((P.numVertices : ℝ) * (D : ℝ)) := by
      rw [hopt.2]
      refine (singleOrthOptL1_le_mul_maxEdgeLength hP hs_bd).trans ?_
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _))
    have h2 : (L : ℝ) ≤ (P.numVertices : ℝ) * (D : ℝ) :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).mp h1
    exact_mod_cast h2
  refine ⟨⟨?_, ?_⟩, I.dpTransitionOps_le_bound hm hV,
    I.dpTransitionOps_le_edgeBound (NeZero.pos P.numVertices) hm hV hL_le_nD⟩
  · obtain ⟨cfg, htrue, hcost⟩ := hexact.1
    exact ⟨cfg, htrue, by rw [hcost, hopt.1]⟩
  · intro cfg htrue
    rw [← hopt.1]
    exact ENNReal.ofReal_le_ofReal (Nat.cast_le.mpr (hexact.2 cfg htrue))

/-! ### Part 2: Real-Vertex Bucketed FPTAS and Theorem 1 (`main.tex:129-151`) -/

/-- Uniform bucket width `Δ = L / ⌈n k / ε⌉` for real-valued single-watchman optimum `L`. -/
noncomputable def realFptasStep (L : ℝ) (n k : ℕ) (ε : ℝ) : ℝ :=
  L / (fptasBuckets n k ε : ℝ)

/-- Rounded-down integer hop weight `⌊|L1_P(u, v)| / Δ⌋` between two points in `polygonRegion P`. -/
noncomputable def realRoundedHop (P : SimplePolygon ℝ ℂ) (L : ℝ) (n k : ℕ) (ε : ℝ)
    (u v : ℂ) : ℕ :=
  Nat.floor ((l1GeodesicEDist P u v).toReal / realFptasStep L n k ε)

/-- Rounded-down open walk length in bucket units along an ordered cut list `cs`. -/
noncomputable def realRoundedWalkLen {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    (L : ℝ) (n k : ℕ) (ε : ℝ) (u : ℂ) (hu : u ∈ polygonRegion P) :
    List (Fin (essentialCuts P s).card) → ℕ
  | [] => 0
  | j :: rest =>
    let p' := cutProj hP hs_bd u hu j
    realRoundedHop P L n k ε u p' +
      realRoundedWalkLen hP hs_bd L n k ε p' (cutProj_mem_polygonRegion hP hs_bd hu j) rest

/-- Final endpoint of a greedy cut walk starting from `u ∈ polygonRegion P`. -/
noncomputable def greedyWalkEnd {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    (u : ℂ) (hu : u ∈ polygonRegion P) : List (Fin (essentialCuts P s).card) → ℂ
  | [] => u
  | j :: rest =>
    greedyWalkEnd hP hs_bd (cutProj hP hs_bd u hu j) (cutProj_mem_polygonRegion hP hs_bd hu j) rest

private lemma greedyWalkEnd_mem_polygonRegion {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    (u : ℂ) (hu : u ∈ polygonRegion P) (cs : List (Fin (essentialCuts P s).card)) :
    greedyWalkEnd hP hs_bd u hu cs ∈ polygonRegion P := by
  induction cs generalizing u with
  | nil => exact hu
  | cons j rest ih => exact ih _ _

private lemma greedyWalkEnd_mem_hananGrid {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    (u : ℂ) (hu : u ∈ polygonRegion P) (huG : u ∈ hananGridPoints P s)
    (cs : List (Fin (essentialCuts P s).card)) :
    greedyWalkEnd hP hs_bd u hu cs ∈ hananGridPoints P s := by
  induction cs generalizing u with
  | nil => exact huG
  | cons j rest ih =>
    exact ih _ (cutProj_mem_polygonRegion hP hs_bd hu j)
      (cutProj_mem_hananGridPoints hP hs_bd hu huG j)

/-- Rounded-down closed-tour length in bucket units for an ordered cut list `cs`. -/
noncomputable def realRoundedTourBuckets {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    (L : ℝ) (n k : ℕ) (ε : ℝ) (cs : List (Fin (essentialCuts P s).card)) : ℕ :=
  let hs := polygonBoundary_subset_polygonRegion P hs_bd
  realRoundedWalkLen hP hs_bd L n k ε s hs cs +
    realRoundedHop P L n k ε (greedyWalkEnd hP hs_bd s hs cs) s

/-- Maximum rounded-down closed-tour bucket count across all `k` watchmen under `assign`. -/
noncomputable def realAssignMaxRounded {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    (L : ℝ) (n k : ℕ) (ε : ℝ) (assign : Fin (essentialCuts P s).card → Fin k) : ℕ :=
  Finset.univ.sup fun i : Fin k ↦
    realRoundedTourBuckets hP hs_bd L n k ε (assignedCutList assign i)

/-- DP configuration for the real-vertex bucketed FPTAS (`Fin k → Fin V × Fin (M + 1)`). -/
abbrev RealFptasConfig (P : SimplePolygon ℝ ℂ) (s : ℂ) (k : ℕ) (ε : ℝ) : Type :=
  Fin k → Fin (hananGridInPolygon P s).card × Fin (fptasBuckets P.numVertices k ε + 1)

/-- Prefix assigned cut list for the first `j` essential cuts. -/
def assignedCutListPrefix {m k j : ℕ} (hj : j ≤ m) (assign : Fin j → Fin k) (i : Fin k) :
    List (Fin m) :=
  ((List.finRange j).filter fun r ↦ assign r == i).map fun r ↦ ⟨r.1, Nat.lt_of_lt_of_le r.2 hj⟩

private lemma assignedCutListPrefix_succ {m k j : ℕ} (hj : j + 1 ≤ m)
    (assign : Fin (j + 1) → Fin k) (i : Fin k) :
    assignedCutListPrefix hj assign i =
      assignedCutListPrefix (Nat.le_of_succ_le hj) (fun x : Fin j ↦ assign x.castSucc) i ++
        if assign (Fin.last j) = i then [⟨j, hj⟩] else [] := by
  unfold assignedCutListPrefix
  rw [List.finRange_succ_last, List.filter_append, List.map_append]
  congr 1
  · rw [List.filter_map, List.map_map]
    congr 1
  · simp only [List.filter_cons, List.filter_nil, beq_iff_eq]
    split_ifs <;> simp

/-- Explicit bucketed dynamic programming table for arbitrary real-vertex simple orthogonal
polygons (`main.tex:135`). -/
noncomputable def realFptasDPTable {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    (L : ℝ) (k : ℕ) (ε : ℝ) :
    (j : ℕ) → j ≤ (essentialCuts P s).card → RealFptasConfig P s k ε → Bool
  | 0, _, cfg => by
    classical
    let e := hananGridEquiv P s
    let sIdx := e.symm ⟨s,
      start_mem_hananGridInPolygon (polygonBoundary_subset_polygonRegion P hs_bd)⟩
    exact decide (∀ i : Fin k, cfg i = (sIdx, ⟨0, Nat.zero_lt_succ _⟩))
  | j + 1, hj, cfg => by
    classical
    let e := hananGridEquiv P s
    let cutJ : Fin (essentialCuts P s).card := ⟨j, hj⟩
    exact (List.finRange k).any fun i ↦
      (List.finRange (hananGridInPolygon P s).card).any fun p' ↦
        let huP := (Finset.mem_filter.mp (e p').2).2
        let huG := (Finset.mem_filter.mp (e p').2).1
        let pPt := cutProj hP hs_bd (e p').1 huP cutJ
        let pIdx := e.symm ⟨pPt, Finset.mem_filter.mpr
          ⟨cutProj_mem_hananGridPoints hP hs_bd huP huG cutJ,
           cutProj_mem_polygonRegion hP hs_bd huP cutJ⟩⟩
        let d := realRoundedHop P L P.numVertices k ε (e p').1 pPt
        decide ((cfg i).1 = pIdx ∧ d ≤ (cfg i).2.1) &&
          realFptasDPTable hP hs_bd L k ε j (Nat.le_of_succ_le hj)
            (Function.update cfg i (p', ⟨(cfg i).2.1 - d, by omega⟩))

/-- Total transition-evaluation count of `realFptasDPTable` (`main.tex:145`). -/
noncomputable def realFptasTransitionOps (P : SimplePolygon ℝ ℂ) (s : ℂ) (k : ℕ) (ε : ℝ) : ℕ :=
  (essentialCuts P s).card *
    ((hananGridInPolygon P s).card ^ k * (fptasBuckets P.numVertices k ε + 1) ^ k) *
    (k * (hananGridInPolygon P s).card)

/-- `realFptasTransitionOps` satisfies the paper's $O(n^{2k+3}(nk/\varepsilon)^k)$ bound
(`main.tex:145`). -/
theorem realFptasTransitionOps_le_bound {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P) (k : ℕ) (ε : ℝ) :
    realFptasTransitionOps P s k ε ≤
      k * P.numVertices ^ (2 * k + 3) * (fptasBuckets P.numVertices k ε + 1) ^ k := by
  unfold realFptasTransitionOps
  have hm : (essentialCuts P s).card ≤ P.numVertices :=
    Nat.le_of_succ_le (essentialCuts_card_add_one_le hP
      (polygonBoundary_subset_polygonRegion P hs_bd))
  have hV : (hananGridInPolygon P s).card ≤ P.numVertices ^ 2 := hananGridInPolygon_card_le_sq hP s
  have hpow : (hananGridInPolygon P s).card ^ k ≤ (P.numVertices ^ 2) ^ k :=
    Nat.pow_le_pow_left hV k
  calc (essentialCuts P s).card *
        ((hananGridInPolygon P s).card ^ k * (fptasBuckets P.numVertices k ε + 1) ^ k) *
        (k * (hananGridInPolygon P s).card)
      ≤ P.numVertices *
          ((P.numVertices ^ 2) ^ k * (fptasBuckets P.numVertices k ε + 1) ^ k) *
          (k * P.numVertices ^ 2) := by gcongr
    _ = k * P.numVertices ^ (2 * k + 3) * (fptasBuckets P.numVertices k ε + 1) ^ k := by
        rw [← pow_mul]; ring

private lemma l1GeodesicEDist_lt_top_of_hanan {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s a b : ℂ}
    (ha : a ∈ polygonRegion P) (hb : b ∈ polygonRegion P)
    (haG : a ∈ hananGridPoints P s) (hbG : b ∈ hananGridPoints P s) :
    l1GeodesicEDist P a b < ⊤ := by
  obtain ⟨π, hlen, _, _⟩ := exists_exact_hananGrid_shortest_path hP s ha hb haG hbG
  rw [← hlen]
  exact ENNReal.ofReal_lt_top

private lemma realRoundedWalkLen_append_singleton {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    (L : ℝ) (n k : ℕ) (ε : ℝ) (u : ℂ) (hu : u ∈ polygonRegion P)
    (cs : List (Fin (essentialCuts P s).card)) (j : Fin (essentialCuts P s).card) :
    realRoundedWalkLen hP hs_bd L n k ε u hu (cs ++ [j]) =
      realRoundedWalkLen hP hs_bd L n k ε u hu cs +
        realRoundedHop P L n k ε (greedyWalkEnd hP hs_bd u hu cs)
          (cutProj hP hs_bd (greedyWalkEnd hP hs_bd u hu cs)
            (greedyWalkEnd_mem_polygonRegion hP hs_bd u hu cs) j) := by
  induction cs generalizing u with
  | nil => simp [realRoundedWalkLen, greedyWalkEnd]
  | cons c rest ih =>
    simp only [List.cons_append, realRoundedWalkLen, greedyWalkEnd]
    rw [ih _ _, add_assoc]

private lemma greedyWalkEnd_append_singleton {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    (u : ℂ) (hu : u ∈ polygonRegion P)
    (cs : List (Fin (essentialCuts P s).card)) (j : Fin (essentialCuts P s).card) :
    greedyWalkEnd hP hs_bd u hu (cs ++ [j]) =
      cutProj hP hs_bd (greedyWalkEnd hP hs_bd u hu cs)
        (greedyWalkEnd_mem_polygonRegion hP hs_bd u hu cs) j := by
  induction cs generalizing u with
  | nil => simp [greedyWalkEnd]
  | cons c rest ih =>
    simp only [List.cons_append, greedyWalkEnd]
    exact ih _ _

/-- Exact soundness and completeness of `realFptasDPTable`. -/
theorem realFptasDPTable_true_iff {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    (L : ℝ) (k : ℕ) (ε : ℝ) :
    ∀ (j : ℕ) (hj : j ≤ (essentialCuts P s).card) (cfg : RealFptasConfig P s k ε),
      realFptasDPTable hP hs_bd L k ε j hj cfg = true ↔
        ∃ assign : Fin j → Fin k,
          let hs := polygonBoundary_subset_polygonRegion P hs_bd
          let e := hananGridEquiv P s
          ∀ i : Fin k,
            (e (cfg i).1).1 = greedyWalkEnd hP hs_bd s hs (assignedCutListPrefix hj assign i) ∧
            (cfg i).2.1 =
              realRoundedWalkLen hP hs_bd L P.numVertices k ε s hs
                (assignedCutListPrefix hj assign i)
  | 0, hj, cfg => by
    classical
    simp only [realFptasDPTable, decide_eq_true_eq]
    let e := hananGridEquiv P s
    let hs := polygonBoundary_subset_polygonRegion P hs_bd
    constructor
    · intro h
      refine ⟨Fin.elim0, fun i ↦ ?_⟩
      have hi := h i
      have h1 : (cfg i).1 = e.symm ⟨s, start_mem_hananGridInPolygon hs⟩ := congrArg Prod.fst hi
      have h2 : (cfg i).2.1 = 0 := congrArg (fun x ↦ x.2.1) hi
      have hpre : assignedCutListPrefix hj (Fin.elim0 : Fin 0 → Fin k) i = [] := by
        simp [assignedCutListPrefix]
      rw [hpre]
      simp only [greedyWalkEnd, realRoundedWalkLen, h1, h2]
      exact ⟨by rw [e.apply_symm_apply], trivial⟩
    · rintro ⟨assign, h⟩ i
      have hi := h i
      have hpre : assignedCutListPrefix hj assign i = [] := by simp [assignedCutListPrefix]
      rw [hpre] at hi
      simp only [greedyWalkEnd, realRoundedWalkLen] at hi
      refine Prod.ext ?_ (Fin.ext hi.2)
      apply e.injective
      rw [e.apply_symm_apply]
      exact Subtype.ext hi.1
  | j + 1, hj, cfg => by
    classical
    let e := hananGridEquiv P s
    let hs := polygonBoundary_subset_polygonRegion P hs_bd
    simp only [realFptasDPTable, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨i, p', ⟨hp, hd⟩, hprev⟩
      rw [realFptasDPTable_true_iff hP hs_bd L k ε j (Nat.le_of_succ_le hj)] at hprev
      obtain ⟨assign', hassign'⟩ := hprev
      let assign : Fin (j + 1) → Fin k := Fin.snoc assign' i
      refine ⟨assign, fun r ↦ ?_⟩
      have hcuts := assignedCutListPrefix_succ hj assign r
      have hcast : (fun x : Fin j ↦ assign x.castSucc) = assign' := funext fun x ↦ by simp [assign]
      have hlast : assign (Fin.last j) = i := by simp [assign]
      rw [hcast, hlast] at hcuts
      by_cases hri : r = i
      · subst hri
        simp only [hcuts, ↓reduceIte]
        rw [greedyWalkEnd_append_singleton, realRoundedWalkLen_append_singleton]
        have hi' := hassign' r
        simp only [Function.update_self] at hi'
        have hpeq : (e (cfg r).1).1 = cutProj hP hs_bd (e p').1
            (Finset.mem_filter.mp (e p').2).2 ⟨j, hj⟩ := by
          rw [hp, e.apply_symm_apply]
        have hproj_rw : cutProj hP hs_bd
              (greedyWalkEnd hP hs_bd s hs (assignedCutListPrefix (Nat.le_of_succ_le hj) assign' r))
              (greedyWalkEnd_mem_polygonRegion hP hs_bd s hs _) ⟨j, hj⟩ =
            cutProj hP hs_bd (e p').1 (Finset.mem_filter.mp (e p').2).2 ⟨j, hj⟩ := by
          have : greedyWalkEnd hP hs_bd s hs (assignedCutListPrefix
            (Nat.le_of_succ_le hj) assign' r) =
              (e p').1 := hi'.1.symm
          congr 1
        refine ⟨hpeq.trans hproj_rw.symm, ?_⟩
        have hhop_eq :
            realRoundedHop P L P.numVertices k ε
              (greedyWalkEnd hP hs_bd s hs (assignedCutListPrefix (Nat.le_of_succ_le hj) assign' r))
              (cutProj hP hs_bd
                (greedyWalkEnd hP hs_bd s hs
                  (assignedCutListPrefix (Nat.le_of_succ_le hj) assign' r))
                (greedyWalkEnd_mem_polygonRegion hP hs_bd s hs _) ⟨j, hj⟩) =
            realRoundedHop P L P.numVertices k ε (e p').1
              (cutProj hP hs_bd (e p').1 (Finset.mem_filter.mp (e p').2).2 ⟨j, hj⟩) :=
          congrArg₂ (realRoundedHop P L P.numVertices k ε) hi'.1.symm hproj_rw
        dsimp only [e] at hhop_eq
        rw [← hi'.2, hhop_eq]
        omega
      · simp only [hcuts, Ne.symm hri, ↓reduceIte, List.append_nil]
        have hr' := hassign' r
        simp only [Function.update_of_ne hri] at hr'
        exact hr'
    · rintro ⟨assign, hassign⟩
      let i : Fin k := assign (Fin.last j)
      let assign' : Fin j → Fin k := fun x ↦ assign x.castSucc
      let prevPt := greedyWalkEnd hP hs_bd s hs
        (assignedCutListPrefix (Nat.le_of_succ_le hj) assign' i)
      have hprevP : prevPt ∈ polygonRegion P := greedyWalkEnd_mem_polygonRegion hP hs_bd s hs _
      have hprevG : prevPt ∈ hananGridPoints P s :=
        greedyWalkEnd_mem_hananGrid hP hs_bd s hs (start_mem_hananGridPoints P s) _
      let p' : Fin (hananGridInPolygon P s).card :=
        e.symm ⟨prevPt, Finset.mem_filter.mpr ⟨hprevG, hprevP⟩⟩
      have hp'_val : (e p').1 = prevPt := by dsimp only [p']; rw [e.apply_symm_apply]
      have hhi := hassign i
      have hcuts_i := assignedCutListPrefix_succ hj assign i
      have hcast : (fun x : Fin j ↦ assign x.castSucc) = assign' := rfl
      have hlast : assign (Fin.last j) = i := rfl
      simp only [hcuts_i, hcast, hlast, ↓reduceIte] at hhi
      rw [greedyWalkEnd_append_singleton, realRoundedWalkLen_append_singleton] at hhi
      have hproj_eq : cutProj hP hs_bd (e p').1 (Finset.mem_filter.mp (e p').2).2 ⟨j, hj⟩ =
          cutProj hP hs_bd prevPt hprevP ⟨j, hj⟩ := by
        congr 1
      have hd_eq : realRoundedHop P L P.numVertices k ε (e p').1
            (cutProj hP hs_bd (e p').1 (Finset.mem_filter.mp (e p').2).2 ⟨j, hj⟩) =
          realRoundedHop P L P.numVertices k ε prevPt
            (cutProj hP hs_bd prevPt hprevP ⟨j, hj⟩) := by
        rw [hproj_eq, hp'_val]
      have hle_d : realRoundedHop P L P.numVertices k ε (e p').1
            (cutProj hP hs_bd (e p').1 (Finset.mem_filter.mp (e p').2).2 ⟨j, hj⟩) ≤
              (cfg i).2.1 := by
        rw [hd_eq, hhi.2]; exact Nat.le_add_left _ _
      have hcfg_eq : (cfg i).1 = e.symm ⟨cutProj hP hs_bd (e p').1
            (Finset.mem_filter.mp (e p').2).2 ⟨j, hj⟩,
            Finset.mem_filter.mpr
              ⟨cutProj_mem_hananGridPoints hP hs_bd (Finset.mem_filter.mp (e p').2).2
                 (Finset.mem_filter.mp (e p').2).1 ⟨j, hj⟩,
               cutProj_mem_polygonRegion hP hs_bd
                 (Finset.mem_filter.mp (e p').2).2 ⟨j, hj⟩⟩⟩ := by
        apply e.injective
        rw [e.apply_symm_apply]
        exact Subtype.ext (hhi.1.trans hproj_eq.symm)
      refine ⟨i, p', ⟨hcfg_eq, hle_d⟩, ?_⟩
      rw [realFptasDPTable_true_iff hP hs_bd L k ε j (Nat.le_of_succ_le hj)]
      refine ⟨assign', fun r ↦ ?_⟩
      by_cases hri : r = i
      · subst hri
        simp only [Function.update_self]
        refine ⟨hp'_val, ?_⟩
        rw [hd_eq, hhi.2]
        exact Nat.add_sub_cancel _ _
      · simp only [Function.update_of_ne hri]
        have hr := hassign r
        have hcuts := assignedCutListPrefix_succ hj assign r
        have hne : assign (Fin.last j) ≠ r := Ne.symm hri
        simpa only [hcuts, hcast, hne, ↓reduceIte, List.append_nil] using hr

/-- Rounding bounds (`inq:definition` & `inq:rounding`) for any real-valued greedy cut chain. -/
private lemma realRoundedTour_bounds {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    {L : ℝ} {n k : ℕ} {ε : ℝ} (hstep : 0 < realFptasStep L n k ε)
    (cs : List (Fin (essentialCuts P s).card)) :
    let hs := polygonBoundary_subset_polygonRegion P hs_bd
    let exactLen := (l1GeodesicChainEDist P s (greedyCutChain hP hs_bd s hs cs)).toReal
    (realRoundedTourBuckets hP hs_bd L n k ε cs : ℝ) * realFptasStep L n k ε ≤ exactLen ∧
    exactLen - (realRoundedTourBuckets hP hs_bd L n k ε cs : ℝ) * realFptasStep L n k ε ≤
      ((cs.length + 1 : ℕ) : ℝ) * realFptasStep L n k ε := by
  intro hs exactLen
  have hhop_bounds : ∀ u v : ℂ,
      (realRoundedHop P L n k ε u v : ℝ) * realFptasStep L n k ε ≤ (l1GeodesicEDist P u v).toReal ∧
      (l1GeodesicEDist P u v).toReal - (realRoundedHop P L n k ε u v : ℝ) * realFptasStep L n k ε ≤
        realFptasStep L n k ε := fun u v ↦ by
    unfold realRoundedHop
    constructor
    · exact (le_div_iff₀ hstep).mp (Nat.floor_le (div_nonneg ENNReal.toReal_nonneg hstep.le))
    · have hlt : (l1GeodesicEDist P u v).toReal / realFptasStep L n k ε <
          (Nat.floor ((l1GeodesicEDist P u v).toReal / realFptasStep L n k ε) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hmul := (div_lt_iff₀ hstep).mp hlt
      linarith
  have hopen_bounds : ∀ (l : List (Fin (essentialCuts P s).card)) (u : ℂ) (hu : u ∈ polygonRegion P)
      (huG : u ∈ hananGridPoints P s),
      l1GeodesicOpenChainEDist P u (greedyCutChain hP hs_bd u hu l) s < ⊤ ∧
      ((realRoundedWalkLen hP hs_bd L n k ε u hu l +
        realRoundedHop P L n k ε (greedyWalkEnd hP hs_bd u hu l) s : ℕ) : ℝ) *
          realFptasStep L n k ε ≤
        (l1GeodesicOpenChainEDist P u (greedyCutChain hP hs_bd u hu l) s).toReal ∧
      (l1GeodesicOpenChainEDist P u (greedyCutChain hP hs_bd u hu l) s).toReal -
        ((realRoundedWalkLen hP hs_bd L n k ε u hu l +
          realRoundedHop P L n k ε (greedyWalkEnd hP hs_bd u hu l) s : ℕ) : ℝ) *
            realFptasStep L n k ε ≤
        ((l.length + 1 : ℕ) : ℝ) * realFptasStep L n k ε := by
    intro l
    induction l with
    | nil =>
      intro u hu huG
      rw [greedyCutChain_nil, l1GeodesicOpenChainEDist_nil]
      simp only [realRoundedWalkLen, greedyWalkEnd, zero_add, List.length_nil, Nat.cast_one,
        one_mul]
      exact ⟨l1GeodesicEDist_lt_top_of_hanan hP hu hs huG (start_mem_hananGridPoints P s),
        hhop_bounds u s⟩
    | cons j rest ih =>
      intro u hu huG
      let p' := cutProj hP hs_bd u hu j
      have hp'P := cutProj_mem_polygonRegion hP hs_bd hu j
      have hp'G := cutProj_mem_hananGridPoints hP hs_bd hu huG j
      obtain ⟨htop_rest, hlo_rest, hhi_rest⟩ := ih p' hp'P hp'G
      have htop_hd : l1GeodesicEDist P u p' < ⊤ :=
        l1GeodesicEDist_lt_top_of_hanan hP hu hp'P huG hp'G
      have htop_all : l1GeodesicEDist P u p' +
          l1GeodesicOpenChainEDist P p' (greedyCutChain hP hs_bd p' hp'P rest) s < ⊤ :=
        ENNReal.add_lt_top.mpr ⟨htop_hd, htop_rest⟩
      have htoReal_add :
          (l1GeodesicEDist P u p' +
            l1GeodesicOpenChainEDist P p' (greedyCutChain hP hs_bd p' hp'P rest) s).toReal =
          (l1GeodesicEDist P u p').toReal +
            (l1GeodesicOpenChainEDist P p' (greedyCutChain hP hs_bd p' hp'P rest) s).toReal :=
        ENNReal.toReal_add htop_hd.ne htop_rest.ne
      obtain ⟨hlo_hd, hhi_hd⟩ := hhop_bounds u p'
      rw [greedyCutChain_cons, l1GeodesicOpenChainEDist_cons]
      simp only [realRoundedWalkLen, greedyWalkEnd, List.length_cons]
      refine ⟨htop_all, ?_, ?_⟩
      · rw [htoReal_add]
        push_cast at hlo_rest ⊢
        linarith
      · rw [htoReal_add]
        push_cast at hhi_rest ⊢
        linarith
  cases cs with
  | nil =>
    dsimp only [exactLen, realRoundedTourBuckets]
    rw [greedyCutChain_nil, l1GeodesicChainEDist_nil]
    simp only [realRoundedWalkLen, greedyWalkEnd, zero_add, ENNReal.toReal_zero, List.length_nil,
      Nat.cast_one, one_mul, realRoundedHop, l1GeodesicEDist_self, zero_div, Nat.floor_zero,
      Nat.cast_zero, zero_mul, sub_zero]
    exact ⟨le_rfl, hstep.le⟩
  | cons j rest =>
    have ho := hopen_bounds (j :: rest) s hs (start_mem_hananGridPoints P s)
    have hchain_eq : l1GeodesicChainEDist P s (greedyCutChain hP hs_bd s hs (j :: rest)) =
        l1GeodesicOpenChainEDist P s (greedyCutChain hP hs_bd s hs (j :: rest)) s := by
      rw [greedyCutChain_cons, l1GeodesicChainEDist_cons, l1GeodesicOpenChainEDist_cons]
    dsimp only [exactLen, realRoundedTourBuckets]
    rw [hchain_eq]
    exact ⟨ho.2.1, ho.2.2⟩

/-- **L1 FPTAS for Anchored Orthogonal $k$-WRP (`main.tex:129-146`)**:
For every simple orthogonal polygon `P` (with arbitrary real vertex coordinates), boundary anchor
`s ∈ ∂P`, `k > 0`, and `ε > 0`, letting `L := (singleOrthOptL1 P s).toReal`:
1. There exist concrete Hanan-grid `k`-watchman routes `Γ : Fin k → RectilinearTour P s` with
   `IsRectilinearWatchmanRoutes Γ` and `maxRectTourLength Γ ≤ ENNReal.ofReal (1 + ε) * kWRPOptL1 P s
   k`;
2. `Γ` is witnessed by an accepting configuration `cfg` of `realFptasDPTable hP hs_bd L k ε`;
3. The bucketed DP transition count satisfies
   `realFptasTransitionOps P s k ε ≤
     k * P.numVertices ^ (2 * k + 3) * (fptasBuckets P.numVertices k ε + 1) ^ k`. -/
theorem anchored_kWRP_fptas_L1 {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    let L := (singleOrthOptL1 P s).toReal
    ∃ (Γ : Fin k → RectilinearTour P s) (cfg : RealFptasConfig P s k ε),
      IsRectilinearWatchmanRoutes Γ ∧
      (∀ i : Fin k, ∀ z ∈ (Γ i).pts, z ∈ hananGridPoints P s) ∧
      realFptasDPTable hP hs_bd L k ε (essentialCuts P s).card le_rfl cfg = true ∧
      maxRectTourLength Γ ≤ ENNReal.ofReal (1 + ε) * kWRPOptL1 P s k ∧
      realFptasTransitionOps P s k ε ≤
        k * P.numVertices ^ (2 * k + 3) * (fptasBuckets P.numVertices k ε + 1) ^ k := by
  classical
  intro L
  have hs := polygonBoundary_subset_polygonRegion P hs_bd
  have hIneq := singleOrthOptL1_div_k_le_kWRPOptL1_le hP hs_bd hk
  have hOPT_fin : kWRPOptL1 P s k < ⊤ := hIneq.2.1.trans_lt hIneq.2.2
  have hL_nonneg : 0 ≤ L := ENNReal.toReal_nonneg
  have : Nonempty (Fin (essentialCuts P s).card → Fin k) := ⟨fun _ ↦ ⟨0, hk⟩⟩
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  by_cases hL0 : L = 0
  · have hL_eq0 : singleOrthOptL1 P s = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hL0 |>.resolve_right hIneq.2.2.ne
    have hOPT_eq0 : kWRPOptL1 P s k = 0 := le_antisymm (hIneq.2.1.trans_eq hL_eq0) bot_le
    obtain ⟨assignOpt, _, hmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun a : Fin (essentialCuts P s).card → Fin k ↦ greedyAssignMaxEDist hP hs_bd a)
    obtain ⟨Γ, hfeas, hlen, hpts, _⟩ := exists_hananGrid_routes_of_assign hP hs_bd hk assignOpt
    have hmax_eq0 : maxRectTourLength Γ = 0 := by
      rw [← hOPT_eq0, kWRPOptL1_eq_inf_assign hP hs_bd hk, hmin]
      apply le_antisymm
      · rw [maxRectTourLength_le_iff]; intro i; rw [hlen i]
        exact greedyAssignTourEDist_le_max hP hs_bd assignOpt i
      · rw [greedyAssignMaxEDist_le_iff]; intro i; rw [← hlen i]
        exact maxRectTourLength_le_iff.mp le_rfl i
    have hstep0 : realFptasStep L P.numVertices k ε = 0 := by
      unfold realFptasStep; rw [hL0, zero_div]
    have hwalk0 : ∀ (u : ℂ) (hu : u ∈ polygonRegion P) (cs : List (Fin (essentialCuts P s).card)),
        realRoundedWalkLen hP hs_bd L P.numVertices k ε u hu cs = 0 := by
      intro u hu cs
      induction cs generalizing u with
      | nil => rfl
      | cons j rest ih =>
        simp only [realRoundedWalkLen, realRoundedHop, hstep0, div_zero, Nat.floor_zero, zero_add]
        exact ih _ _
    let e := hananGridEquiv P s
    let cfg : RealFptasConfig P s k ε := fun i ↦
      let endPt := greedyWalkEnd hP hs_bd s hs (assignedCutListPrefix le_rfl assignOpt i)
      (e.symm ⟨endPt, Finset.mem_filter.mpr
        ⟨greedyWalkEnd_mem_hananGrid hP hs_bd s hs (start_mem_hananGridPoints P s) _,
         greedyWalkEnd_mem_polygonRegion hP hs_bd s hs _⟩⟩,
       ⟨0, Nat.zero_lt_succ _⟩)
    have hcfg_true : realFptasDPTable hP hs_bd L k ε (essentialCuts P s).card le_rfl cfg =
      true := by
      rw [realFptasDPTable_true_iff]
      refine ⟨assignOpt, fun i ↦ ⟨?_, ?_⟩⟩
      · dsimp only [cfg]; rw [e.apply_symm_apply]
      · dsimp only [cfg]; rw [hwalk0]
    refine ⟨Γ, cfg, hfeas, hpts, hcfg_true, by rw [hmax_eq0]; exact bot_le,
      realFptasTransitionOps_le_bound hP hs_bd k ε⟩
  · have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL0)
    have hn_pos : 0 < P.numVertices := NeZero.pos P.numVertices
    have hm_le : (essentialCuts P s).card + 1 ≤ P.numVertices :=
      essentialCuts_card_add_one_le hP hs
    have hnk_pos : (0 : ℝ) < (P.numVertices * k : ℝ) := by positivity
    have hM_ge : (P.numVertices * k : ℝ) / ε ≤ (fptasBuckets P.numVertices k ε : ℝ) :=
      div_le_fptasBuckets P.numVertices k ε
    have hM_pos : (0 : ℝ) < (fptasBuckets P.numVertices k ε : ℝ) :=
      lt_of_lt_of_le (div_pos hnk_pos hε) hM_ge
    have hstep_pos : 0 < realFptasStep L P.numVertices k ε := div_pos hL_pos hM_pos
    have hstep_le : realFptasStep L P.numVertices k ε ≤ ε * L / (P.numVertices * k : ℝ) := by
      unfold realFptasStep
      rw [div_le_div_iff₀ hM_pos hnk_pos]
      have hmul : (P.numVertices * k : ℝ) ≤ (fptasBuckets P.numVertices k ε : ℝ) * ε :=
        (div_le_iff₀ hε).mp hM_ge
      nlinarith
    obtain ⟨assignOpt, _, hminOpt⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun a : Fin (essentialCuts P s).card → Fin k ↦ greedyAssignMaxEDist hP hs_bd a)
    have hOPT_eq : greedyAssignMaxEDist hP hs_bd assignOpt = kWRPOptL1 P s k := by
      rw [kWRPOptL1_eq_inf_assign hP hs_bd hk, hminOpt]
    obtain ⟨assign', _, hmin'⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun a : Fin (essentialCuts P s).card → Fin k ↦
        realAssignMaxRounded hP hs_bd L P.numVertices k ε a)
    have hopt' : ∀ assign : Fin (essentialCuts P s).card → Fin k,
        realAssignMaxRounded hP hs_bd L P.numVertices k ε assign' ≤
          realAssignMaxRounded hP hs_bd L P.numVertices k ε assign := fun assign ↦ by
      rw [← hmin']
      exact Finset.inf'_le _ (Finset.mem_univ assign)
    have hdef : (realAssignMaxRounded hP hs_bd L P.numVertices k ε assign' : ℝ) *
          realFptasStep L P.numVertices k ε ≤ (kWRPOptL1 P s k).toReal := by
      have h1 : (realAssignMaxRounded hP hs_bd L P.numVertices k ε assign' : ℝ) ≤
          (realAssignMaxRounded hP hs_bd L P.numVertices k ε assignOpt : ℝ) := by
        exact_mod_cast hopt' assignOpt
      have h2 : (realAssignMaxRounded hP hs_bd L P.numVertices k ε assignOpt : ℝ) *
            realFptasStep L P.numVertices k ε ≤ (kWRPOptL1 P s k).toReal := by
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Fin k)))
          Finset.univ_nonempty (fun r ↦
            realRoundedTourBuckets hP hs_bd L P.numVertices k ε (assignedCutList assignOpt r))
        change ((Finset.univ.sup _ : ℕ) : ℝ) * _ ≤ _
        rw [hi]
        have hrb := (realRoundedTour_bounds hP hs_bd hstep_pos (assignedCutList assignOpt i)).1
        have hle_opt : greedyAssignTourEDist hP hs_bd assignOpt i ≤ kWRPOptL1 P s k := by
          rw [← hOPT_eq]
          exact greedyAssignTourEDist_le_max hP hs_bd assignOpt i
        rw [greedyAssignTourEDist_eq] at hle_opt
        exact hrb.trans (ENNReal.toReal_mono hOPT_fin.ne hle_opt)
      exact (mul_le_mul_of_nonneg_right h1 hstep_pos.le).trans h2
    have hOPT_le_L : (kWRPOptL1 P s k).toReal ≤ L :=
      ENNReal.toReal_mono hIneq.2.2.ne hIneq.2.1
    have hL_le_kOPT : L ≤ (k : ℝ) * (kWRPOptL1 P s k).toReal := by
      have hdiv := hIneq.1
      have hmul : singleOrthOptL1 P s ≤ (k : ℝ≥0∞) * kWRPOptL1 P s k := by
        have hk0 : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
        have hkt : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
        rw [mul_comm]
        exact (ENNReal.div_le_iff hk0 hkt).mp hdiv
      have htr :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) hOPT_fin.ne) hmul
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at htr
    have hcap' : ∀ i : Fin k,
        realRoundedWalkLen hP hs_bd L P.numVertices k ε s hs (assignedCutList assign' i) ≤
          fptasBuckets P.numVertices k ε := by
      intro i
      have hle_max : realRoundedWalkLen hP hs_bd L P.numVertices k ε s hs
        (assignedCutList assign' i) ≤
          realAssignMaxRounded hP hs_bd L P.numVertices k ε assign' :=
        (Nat.le_add_right _ _).trans (Finset.le_sup
          (f := fun r ↦ realRoundedTourBuckets hP hs_bd L P.numVertices k ε
            (assignedCutList assign' r))
          (Finset.mem_univ i))
      have hreal : (realAssignMaxRounded hP hs_bd L P.numVertices k ε assign' : ℝ) *
            realFptasStep L P.numVertices k ε ≤ L := hdef.trans hOPT_le_L
      have hM_mul : (fptasBuckets P.numVertices k ε : ℝ) * realFptasStep L P.numVertices k ε =
        L := by
        unfold realFptasStep; exact mul_div_cancel₀ L hM_pos.ne'
      have hmax_le_M : realAssignMaxRounded hP hs_bd L P.numVertices k ε assign' ≤
          fptasBuckets P.numVertices k ε := by
        have : (realAssignMaxRounded hP hs_bd L P.numVertices k ε assign' : ℝ) ≤
            (fptasBuckets P.numVertices k ε : ℝ) := by nlinarith
        exact_mod_cast this
      exact hle_max.trans hmax_le_M
    obtain ⟨Γ, hfeas, hlen, hpts, _⟩ := exists_hananGrid_routes_of_assign hP hs_bd hk assign'
    let e := hananGridEquiv P s
    have hpre_eq : ∀ i : Fin k, assignedCutListPrefix le_rfl assign' i =
      assignedCutList assign' i := by
      intro i; unfold assignedCutListPrefix; rw [assignedCutList_eq_filter]; simp
    let cfg : RealFptasConfig P s k ε := fun i ↦
      let endPt := greedyWalkEnd hP hs_bd s hs (assignedCutListPrefix le_rfl assign' i)
      (e.symm ⟨endPt, Finset.mem_filter.mpr
        ⟨greedyWalkEnd_mem_hananGrid hP hs_bd s hs (start_mem_hananGridPoints P s) _,
         greedyWalkEnd_mem_polygonRegion hP hs_bd s hs _⟩⟩,
       ⟨realRoundedWalkLen hP hs_bd L P.numVertices k ε s hs
         (assignedCutListPrefix le_rfl assign' i),
        Nat.lt_succ_of_le (by rw [hpre_eq i]; exact hcap' i)⟩)
    have hcfg_true : realFptasDPTable hP hs_bd L k ε (essentialCuts P s).card le_rfl cfg =
      true := by
      rw [realFptasDPTable_true_iff]
      refine ⟨assign', fun i ↦ ⟨?_, rfl⟩⟩
      dsimp only [cfg]; rw [e.apply_symm_apply]
    have happrox : maxRectTourLength Γ ≤ ENNReal.ofReal (1 + ε) * kWRPOptL1 P s k := by
      rw [maxRectTourLength_le_iff]
      intro i
      have hlen_i_eq : (Γ i).length = (greedyAssignTourEDist hP hs_bd assign' i).toReal := by
        rw [← hlen i, ENNReal.toReal_ofReal (Γ i).length_nonneg]
      have hcs_len : (assignedCutList assign' i).length + 1 ≤ P.numVertices := by
        have h1 : (assignedCutList assign' i).length ≤ (essentialCuts P s).card := by
          rw [assignedCutList_eq_filter]
          exact (List.length_filter_le _ _).trans (by simp)
        omega
      have hround := (realRoundedTour_bounds hP hs_bd hstep_pos (assignedCutList assign' i)).2
      have hrb_le_max :
          (realRoundedTourBuckets hP hs_bd L P.numVertices k ε (assignedCutList assign' i) : ℝ) *
            realFptasStep L P.numVertices k ε ≤
          (realAssignMaxRounded hP hs_bd L P.numVertices k ε assign' : ℝ) *
            realFptasStep L P.numVertices k ε :=
        mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Finset.le_sup
            (f := fun r ↦
              realRoundedTourBuckets hP hs_bd L P.numVertices k ε (assignedCutList assign' r))
            (Finset.mem_univ i))) hstep_pos.le
      have herr :
          (((assignedCutList assign' i).length + 1 : ℕ) : ℝ) *
            realFptasStep L P.numVertices k ε ≤ ε * (kWRPOptL1 P s k).toReal := by
        have hn_posR : (0 : ℝ) < (P.numVertices : ℝ) := Nat.cast_pos.mpr hn_pos
        have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
        calc (((assignedCutList assign' i).length + 1 : ℕ) : ℝ) *
              realFptasStep L P.numVertices k ε
            ≤ (P.numVertices : ℝ) * realFptasStep L P.numVertices k ε :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcs_len) hstep_pos.le
          _ ≤ (P.numVertices : ℝ) * (ε * L / (P.numVertices * k : ℝ)) :=
              mul_le_mul_of_nonneg_left hstep_le hn_posR.le
          _ = ε * L / (k : ℝ) := by field_simp [hn_posR.ne', hk_posR.ne']
          _ ≤ ε * (kWRPOptL1 P s k).toReal := by
              rw [div_le_iff₀ hk_posR]
              have := mul_le_mul_of_nonneg_left hL_le_kOPT hε.le
              linarith
      have hreal_bound : (Γ i).length ≤ (1 + ε) * (kWRPOptL1 P s k).toReal := by
        rw [hlen_i_eq, greedyAssignTourEDist_eq]
        linarith
      calc ENNReal.ofReal (Γ i).length
          ≤ ENNReal.ofReal ((1 + ε) * (kWRPOptL1 P s k).toReal) :=
            ENNReal.ofReal_le_ofReal hreal_bound
        _ = ENNReal.ofReal (1 + ε) * ENNReal.ofReal (kWRPOptL1 P s k).toReal :=
            ENNReal.ofReal_mul (by linarith)
        _ = ENNReal.ofReal (1 + ε) * kWRPOptL1 P s k := by
            rw [ENNReal.ofReal_toReal hOPT_fin.ne]
    exact ⟨Γ, cfg, hfeas, hpts, hcfg_true, happrox, realFptasTransitionOps_le_bound hP hs_bd k ε⟩

/-- **Theorem 1 & Remark (`main.tex:147-151`)**:
For any fixed `k > 0`, any simple orthogonal polygon `P`, boundary anchor `s ∈ ∂P`, and `ε > 0`:
1. **(L1 FPTAS)**: the bucketed DP computes Hanan-grid watchman routes `Γ₁` satisfying
   `maxRectTourLength Γ₁ ≤ (1 + ε) * kWRPOptL1 P s k` in at most
   `k * n^(2k+3) * (⌈n k / ε⌉ + 1)^k` transitions;
2. **(L2 `(√2 + ε)`-approximation)**: running the L1 FPTAS at `ε / √2` yields unrestricted
   continuous watchman routes `Γ₂ : Fin k → AnchoredTour P s hs` satisfying
   `maxTourLength Γ₂ ≤ (√2 + ε) * kWRPOptL2 s hs k` in at most
   `k * n^(2k+3) * (⌈n k √2 / ε⌉ + 1)^k` transitions (polynomial in `n` and `1/ε` for fixed `k`). -/
theorem anchored_kWRP_fptas_L1_and_approx_L2 {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    let hs := polygonBoundary_subset_polygonRegion P hs_bd
    let L := (singleOrthOptL1 P s).toReal
    (∃ (Γ₁ : Fin k → RectilinearTour P s) (cfg₁ : RealFptasConfig P s k ε),
      IsRectilinearWatchmanRoutes Γ₁ ∧
      (∀ i : Fin k, ∀ z ∈ (Γ₁ i).pts, z ∈ hananGridPoints P s) ∧
      realFptasDPTable hP hs_bd L k ε (essentialCuts P s).card le_rfl cfg₁ = true ∧
      maxRectTourLength Γ₁ ≤ ENNReal.ofReal (1 + ε) * kWRPOptL1 P s k ∧
      realFptasTransitionOps P s k ε ≤
        k * P.numVertices ^ (2 * k + 3) * (fptasBuckets P.numVertices k ε + 1) ^ k) ∧
    (∃ (Γ₂ : Fin k → AnchoredTour P s hs) (cfg₂ : RealFptasConfig P s k (ε / Real.sqrt 2)),
      IsWatchmanRoutes Γ₂ ∧
      realFptasDPTable hP hs_bd L k (ε / Real.sqrt 2) (essentialCuts P s).card le_rfl cfg₂ = true ∧
      maxTourLength Γ₂ ≤ ENNReal.ofReal (Real.sqrt 2 + ε) * kWRPOptL2 s hs k ∧
      realFptasTransitionOps P s k (ε / Real.sqrt 2) ≤
        k * P.numVertices ^ (2 * k + 3) *
          (fptasBuckets P.numVertices k (ε / Real.sqrt 2) + 1) ^ k) := by
  intro hs L
  refine ⟨anchored_kWRP_fptas_L1 hP hs_bd hk hε, ?_⟩
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hε' : 0 < ε / Real.sqrt 2 := div_pos hε hsq2_pos
  obtain ⟨Γ₁, cfg₂, hfeas₁, _, hcfg₂, happrox₁, hops₂⟩ :=
    anchored_kWRP_fptas_L1 hP hs_bd hk hε'
  have hconv : ∀ i : Fin k, ∃ γ : AnchoredTour P s hs,
      tourImage γ = (Γ₁ i).image ∧ tourLength γ ≤ ENNReal.ofReal (Γ₁ i).length := fun i ↦ by
    obtain ⟨γ, hrng, hlen⟩ := rectilinearPath_to_path hs hs (Γ₁ i)
    refine ⟨γ, ?_, ?_⟩
    · ext z
      rw [mem_tourImage_iff, ← hrng]
      rfl
    · rw [tourLength_eq_eVariationOn]
      exact hlen
  choose Γ₂ himg₂ hlen₂ using hconv
  have hfeas₂ : IsWatchmanRoutes Γ₂ := by
    rw [isWatchmanRoutes_iff]
    rw [isRectilinearWatchmanRoutes_iff] at hfeas₁
    simpa only [himg₂] using hfeas₁
  have hmax₂ : maxTourLength Γ₂ ≤ maxRectTourLength Γ₁ := by
    rw [maxTourLength_le_iff]
    intro i
    exact (hlen₂ i).trans (maxRectTourLength_le_iff.mp le_rfl i)
  have hL1_L2 := kWRPOptL1_le_sqrt_two_mul_kWRPOptL2 hP hs hk
  have hprod : ENNReal.ofReal (1 + ε / Real.sqrt 2) * ENNReal.ofReal (Real.sqrt 2) =
      ENNReal.ofReal (Real.sqrt 2 + ε) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hsq2_pos.ne']
  have happrox₂ : maxTourLength Γ₂ ≤ ENNReal.ofReal (Real.sqrt 2 + ε) * kWRPOptL2 s hs k := by
    calc maxTourLength Γ₂
        ≤ maxRectTourLength Γ₁ := hmax₂
      _ ≤ ENNReal.ofReal (1 + ε / Real.sqrt 2) * kWRPOptL1 P s k := happrox₁
      _ ≤ ENNReal.ofReal (1 + ε / Real.sqrt 2) *
            (ENNReal.ofReal (Real.sqrt 2) * kWRPOptL2 s hs k) :=
          mul_le_mul_right hL1_L2 _
      _ = (ENNReal.ofReal (1 + ε / Real.sqrt 2) * ENNReal.ofReal (Real.sqrt 2)) *
            kWRPOptL2 s hs k := (mul_assoc _ _ _).symm
      _ = ENNReal.ofReal (Real.sqrt 2 + ε) * kWRPOptL2 s hs k := by rw [hprod]
  exact ⟨Γ₂, cfg₂, hfeas₂, hcfg₂, happrox₂, hops₂⟩

end

end Papers.arxiv_2405_21034
