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

public import Papers.arxiv_2405_21034.ConvexPerimeter
public import Papers.arxiv_2405_21034.QuotaReduction

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.MetricSpace.Arclength.Basic
import TauCeti.Topology.Path.Variation

/-!
# Quota Watchman Route Perimeter Bounds (Lemma 5) and Budget Watchman Subroutine (Lemma 4)

This module proves the two geometric engine theorems of Section 4 (`main.tex:167-186`):

1. **Lemma 5 (`lem:bounding_gamma_prime`, `main.tex:178-186`)**: for any simple `n`-gon `P`, anchor
   `s ∈ polygonRegion P`, and quota `A ≤ polygonArea P`, every shortest single quota watchman
   route `γ` inside `geodesicDisk s hs r` (`r ≥ r_min`) satisfies
   `r_min ≤ |γ| ≤ 9 * n * r_min`.
   The upper bound is proved unconditionally by combining Cauchy's support-function perimeter bound
   (`ConvexPerimeter.exists_convex_boundary_tour_le`) with zero-connector splicing across
   the triangulation tree `PolygonDecomp (polygonRegion P) (n - 2)`.

2. **Lemma 4 (`lem:budget_watchman`, `main.tex:167-170`)**: for any budget `B ≥ 0`, radius `r ≥ 0`,
   and `ε > 0`, there exists an anchored tour `γ'` of length `≤ (1 + ε) B` contained in
   `geodesicDisk s hs (r + ε * r)` that sees at least as much area as every `B`-length tour
   within `geodesicDisk s hs r`, proved unconditionally under standard Lean axioms via arclength
   reparameterization, periodic Arzelà–Ascoli compactness, and upper semicontinuity of
   `volume ∘ visibilityRegion`.

## Main results
* `exists_enclosing_tour_in_geodesicDisk`: constructs an anchored tour inside `geodesicDisk s hs r`
  of length `≤ 9 * P.numVertices * r` whose `filledHull` contains `geodesicDisk s hs r`.
* `bounding_gamma_prime`: **Lemma 5** (`r_min ≤ singleQuotaOptInDisk ≤ 9 * n * r_min`).
* `exists_budget_watchman_route`: **Lemma 4** (`lem:budget_watchman`, unconditional existence).
* `budgetWatchmanRoute`: canonical noncomputable choice realizing the Lemma 4 specification.
-/

namespace Papers.arxiv_2405_21034

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped ENNReal NNReal Real unitInterval

public section
/-! ### Part 2: Zero-Connector Splicing Across `PolygonDecomp` and Lemma 5 -/

/-- Splicing a closed loop `γ₂` anchored at `γ₁ t₀` into a closed loop `γ₁` preserves endpoints,
unions the ranges, and adds variations. -/
private lemma splice_closed_path {X : Type*} [PseudoEMetricSpace X] {p : X}
    (γ₁ : Path p p) (t0 : I) (γ₂ : Path (γ₁ t0) (γ₁ t0)) :
    ∃ γ : Path p p,
      range γ = range γ₁ ∪ range γ₂ ∧
      eVariationOn γ univ ≤ eVariationOn γ₁ univ + eVariationOn γ₂ univ := by
  let φ₁ : I → I := fun s ↦ ⟨(s : ℝ) * (t0 : ℝ),
    ⟨mul_nonneg s.2.1 t0.2.1,
      calc (s : ℝ) * (t0 : ℝ) ≤ 1 * 1 := mul_le_mul s.2.2 t0.2.2 t0.2.1 zero_le_one
        _ = 1 := one_mul 1⟩⟩
  let φ₂ : I → I := fun s ↦ ⟨(t0 : ℝ) + (s : ℝ) * (1 - (t0 : ℝ)),
    ⟨by nlinarith [s.2.1, t0.2.1, t0.2.2], by nlinarith [s.2.2, t0.2.1, t0.2.2]⟩⟩
  let α : Path p (γ₁ t0) :=
    { toFun := fun s ↦ γ₁ (φ₁ s)
      continuous_toFun := γ₁.continuous.comp ((by fun_prop : Continuous fun s : I ↦
        (s : ℝ) * (t0 : ℝ)).subtype_mk _)
      source' := by have : φ₁ 0 = 0 := Subtype.ext (by simp [φ₁]); rw [this, γ₁.source]
      target' := by have : φ₁ 1 = t0 := Subtype.ext (by simp [φ₁]); rw [this] }
  let β : Path (γ₁ t0) p :=
    { toFun := fun s ↦ γ₁ (φ₂ s)
      continuous_toFun := γ₁.continuous.comp ((by fun_prop : Continuous fun s : I ↦
        (t0 : ℝ) + (s : ℝ) * (1 - (t0 : ℝ))).subtype_mk _)
      source' := by have : φ₂ 0 = t0 := Subtype.ext (by simp [φ₂]); rw [this]
      target' := by have : φ₂ 1 = 1 := Subtype.ext (by simp [φ₂]); rw [this, γ₁.target] }
  let γ : Path p p := (α.trans γ₂).trans β
  refine ⟨γ, ?_, ?_⟩
  · have hrange_ab : range α ∪ range β = range γ₁ := by
      ext z; simp only [mem_union, mem_range]; constructor
      · rintro (⟨s, rfl⟩ | ⟨s, rfl⟩)
        · exact ⟨φ₁ s, rfl⟩
        · exact ⟨φ₂ s, rfl⟩
      · rintro ⟨t, rfl⟩
        by_cases hle : (t : ℝ) ≤ (t0 : ℝ)
        · left
          by_cases ht0 : (t0 : ℝ) = 0
          · refine ⟨0, ?_⟩
            have ht : t = 0 := Subtype.ext (le_antisymm (by simpa [ht0] using hle) t.2.1)
            have hφ : φ₁ 0 = t := Subtype.ext (by simp [φ₁, ht])
            exact congrArg γ₁ hφ
          · have ht0p : 0 < (t0 : ℝ) := lt_of_le_of_ne t0.2.1 (Ne.symm ht0)
            let s : I := ⟨(t : ℝ) / (t0 : ℝ), ⟨div_nonneg t.2.1 ht0p.le, (div_le_one ht0p).mpr hle⟩⟩
            refine ⟨s, ?_⟩
            have hs : φ₁ s = t := Subtype.ext (div_mul_cancel₀ _ ht0p.ne')
            change γ₁ (φ₁ s) = γ₁ t; rw [hs]
        · right
          have hgt : (t0 : ℝ) < (t : ℝ) := not_le.mp hle
          have h1t0 : 0 < 1 - (t0 : ℝ) := by linarith [t.2.2]
          let s : I := ⟨((t : ℝ) - (t0 : ℝ)) / (1 - (t0 : ℝ)),
            ⟨div_nonneg (by linarith) h1t0.le, (div_le_one h1t0).mpr (by linarith [t.2.2])⟩⟩
          refine ⟨s, ?_⟩
          have hs : φ₂ s = t := Subtype.ext (by
            change (t0 : ℝ) + ((t : ℝ) - (t0 : ℝ)) / (1 - (t0 : ℝ)) * (1 - (t0 : ℝ)) = (t : ℝ)
            rw [div_mul_cancel₀ _ h1t0.ne']; ring)
          change γ₁ (φ₂ s) = γ₁ t; rw [hs]
    rw [Path.trans_range, Path.trans_range, union_right_comm, hrange_ab]
  · have hφ₁_mono : Monotone φ₁ := fun a b hab ↦
      Subtype.mk_le_mk.mpr (by nlinarith [show (a : ℝ) ≤ (b : ℝ) from hab, t0.2.1])
    have hφ₂_mono : Monotone φ₂ := fun a b hab ↦
      Subtype.mk_le_mk.mpr (by nlinarith [show (a : ℝ) ≤ (b : ℝ) from hab, t0.2.2])
    have h1 : eVariationOn α univ ≤ eVariationOn γ₁ (Icc 0 t0) :=
      eVariationOn.comp_le_of_monotoneOn γ₁ φ₁ (hφ₁_mono.monotoneOn univ) fun s _ ↦
        ⟨(φ₁ s).2.1, Subtype.mk_le_mk.mpr (by nlinarith [s.2.2, t0.2.1])⟩
    have h2 : eVariationOn β univ ≤ eVariationOn γ₁ (Icc t0 1) :=
      eVariationOn.comp_le_of_monotoneOn γ₁ φ₂ (hφ₂_mono.monotoneOn univ) fun s _ ↦
        ⟨Subtype.mk_le_mk.mpr (by nlinarith [s.2.1, t0.2.2]), (φ₂ s).2.2⟩
    have hadd : eVariationOn γ₁ (Icc 0 t0) + eVariationOn γ₁ (Icc t0 1) = eVariationOn γ₁ univ := by
      have h0t : (0 : I) ≤ t0 := t0.2.1
      have ht1 : t0 ≤ (1 : I) := t0.2.2
      have h := eVariationOn.Icc_add_Icc (s := (univ : Set I)) γ₁ h0t ht1 (mem_univ t0)
      have hIcc : Icc (0 : I) 1 = univ := Set.Icc_bot_top
      simpa [hIcc] using h
    rw [Path.eVariationOn_trans, Path.eVariationOn_trans, add_right_comm]
    exact (add_le_add (add_le_add h1 h2) le_rfl).trans (by rw [hadd])

private lemma exists_enclosing_tour_decomp {R D : Set ℂ} {m : ℕ} (d : PolygonDecomp R m)
    (hch : d.ChordInLeaves) {s : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hDcomp : IsCompact D) (hDball : D ⊆ closedBall s r) (hDsub : D ⊆ R)
    (hDpc : IsPathConnected D) (hDleaves : d.ForallLeaves (fun T ↦ Convex ℝ (D ∩ T)))
    {p : ℂ} (hp : p ∈ D) :
    ∃ γ : Path (⟨p, hp⟩ : D) ⟨p, hp⟩,
      D ⊆ filledHull (range (fun t ↦ (γ t : ℂ))) ∧
      D ∩ frontier R ⊆ range (fun t ↦ (γ t : ℂ)) ∧
      (p ∈ frontier R → eVariationOn γ univ ≤ ENNReal.ofReal ((m : ℝ) * (2 * π * r))) ∧
      eVariationOn γ univ ≤ ENNReal.ofReal (2 * r + (m : ℝ) * (2 * π * r)) := by
  induction d generalizing D p with
  | leaf a b c hnc =>
    let T := convexHull ℝ ({a, b, c} : Set ℂ)
    have hDT : D ∩ T = D := inter_eq_left.mpr hDsub
    have hDconv : Convex ℝ D := hDT ▸ (PolygonDecomp.forallLeaves_leaf_iff.mp hDleaves)
    have hfr_sub : D ∩ frontier T ⊆ frontier D := fun z ⟨hzD, hzfr⟩ ↦
      ⟨subset_closure hzD, fun hzint ↦ hzfr.2 (interior_mono hDsub hzint)⟩
    obtain ⟨γ, hcov, hvar_fr, hvar_all⟩ := exists_convex_boundary_tour_le hDcomp hDconv hDball hr hp
    refine ⟨γ, subset_filledHull_of_frontier_subset hDcomp.isBounded hcov,
      fun z hz ↦ hcov (hfr_sub hz), ?_, ?_⟩
    · intro hpfr
      simpa only [Nat.cast_one, one_mul] using hvar_fr (hfr_sub ⟨hp, hpfr⟩)
    · simpa only [Nat.cast_one, one_mul] using hvar_all
  | @split R₁ R₂ m₁ m₂ u v d₁ d₂ hinter hfr₁ hfr₂ ih₁ ih₂ =>
    -- Helper proving the symmetric case where `p ∈ D ∩ R₁`.
    have hside : ∀ {A B : Set ℂ} {mA mB : ℕ} (dA : PolygonDecomp A mA) (dB : PolygonDecomp B mB)
        (hAB : A ∩ B = segment ℝ u v) (hfrA : segment ℝ u v ⊆ frontier A)
        (hfrB : segment ℝ u v ⊆ frontier B)
        (hchA : dA.ChordInLeaves) (hchB : dB.ChordInLeaves)
        (hcA : dA.SegInLeaf u v) (hcB : dB.SegInLeaf u v)
        (hDsubAB : D ⊆ A ∪ B)
        (hDA_leaves : dA.ForallLeaves (fun T ↦ Convex ℝ (D ∩ T)))
        (hDB_leaves : dB.ForallLeaves (fun T ↦ Convex ℝ (D ∩ T)))
        (hpA : p ∈ A)
        (ihA : ∀ {D' : Set ℂ}, dA.ChordInLeaves → IsCompact D' → D' ⊆ closedBall s r →
          D' ⊆ A → IsPathConnected D' → dA.ForallLeaves (fun T ↦ Convex ℝ (D' ∩ T)) →
          ∀ {p' : ℂ} (hp' : p' ∈ D'), ∃ γ : Path (⟨p', hp'⟩ : D') ⟨p', hp'⟩,
            D' ⊆ filledHull (range (fun t ↦ (γ t : ℂ))) ∧
            D' ∩ frontier A ⊆ range (fun t ↦ (γ t : ℂ)) ∧
            (p' ∈ frontier A → eVariationOn γ univ ≤ ENNReal.ofReal ((mA : ℝ) * (2 * π * r))) ∧
            eVariationOn γ univ ≤ ENNReal.ofReal (2 * r + (mA : ℝ) * (2 * π * r)))
        (ihB : ∀ {D' : Set ℂ}, dB.ChordInLeaves → IsCompact D' → D' ⊆ closedBall s r →
          D' ⊆ B → IsPathConnected D' → dB.ForallLeaves (fun T ↦ Convex ℝ (D' ∩ T)) →
          ∀ {p' : ℂ} (hp' : p' ∈ D'), ∃ γ : Path (⟨p', hp'⟩ : D') ⟨p', hp'⟩,
            D' ⊆ filledHull (range (fun t ↦ (γ t : ℂ))) ∧
            D' ∩ frontier B ⊆ range (fun t ↦ (γ t : ℂ)) ∧
            (p' ∈ frontier B → eVariationOn γ univ ≤ ENNReal.ofReal ((mB : ℝ) * (2 * π * r))) ∧
            eVariationOn γ univ ≤ ENNReal.ofReal (2 * r + (mB : ℝ) * (2 * π * r))),
        ∃ γ : Path (⟨p, hp⟩ : D) ⟨p, hp⟩,
          D ⊆ filledHull (range (fun t ↦ (γ t : ℂ))) ∧
          D ∩ frontier (A ∪ B) ⊆ range (fun t ↦ (γ t : ℂ)) ∧
          (p ∈ frontier (A ∪ B) →
            eVariationOn γ univ ≤ ENNReal.ofReal (((mA + mB : ℕ) : ℝ) * (2 * π * r))) ∧
          eVariationOn γ univ ≤ ENNReal.ofReal (2 * r + ((mA + mB : ℕ) : ℝ) * (2 * π * r)) := by
      intro A B mA mB dA dB hAB hfrA hfrB hchA hchB hcA hcB hDsubAB hDA_leaves hDB_leaves hpA
        ihA ihB
      have hDseg_conv : Convex ℝ (D ∩ segment ℝ u v) := by
        obtain ⟨T, _, hsub, hconvT⟩ := dA.exists_leaf_of_segInLeaf hDA_leaves hcA
        have heq : D ∩ segment ℝ u v = (D ∩ T) ∩ segment ℝ u v := by
          ext z; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hsub h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
        rw [heq]; exact hconvT.inter (convex_segment u v)
      have hDA_comp : IsCompact (D ∩ A) := hDcomp.inter_right dA.isClosed
      have hDA_pc : IsPathConnected (D ∩ A) :=
        isPathConnected_inter_of_split dA.isClosed dB.isClosed hAB hDsubAB hDpc hDseg_conv
          ⟨p, hp, hpA⟩
      have hfl_inter : ∀ {S : Set ℂ} {k : ℕ} (dS : PolygonDecomp S k),
          dS.ForallLeaves (fun T ↦ Convex ℝ (D ∩ T)) →
          dS.ForallLeaves (fun T ↦ Convex ℝ ((D ∩ S) ∩ T)) := by
        intro S k dS hfl
        suffices ∀ {S' : Set ℂ} {k' : ℕ} (dS' : PolygonDecomp S' k'), S' ⊆ S →
            dS'.ForallLeaves (fun T ↦ Convex ℝ (D ∩ T)) →
            dS'.ForallLeaves (fun T ↦ Convex ℝ ((D ∩ S) ∩ T)) from this dS Subset.rfl hfl
        intro S' k' dS' hsub hfl'
        induction dS' with
        | leaf a' b' c' _ =>
          rw [PolygonDecomp.forallLeaves_leaf_iff] at hfl' ⊢
          have heq : (D ∩ S) ∩ convexHull ℝ ({a', b', c'} : Set ℂ) =
              D ∩ convexHull ℝ ({a', b', c'} : Set ℂ) := by
            ext z; exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, hsub h3⟩, h3⟩⟩
          rw [heq]; exact hfl'
        | split _ _ _ _ _ _ _ ih1 ih2 =>
          rw [PolygonDecomp.forallLeaves_split_iff] at hfl' ⊢
          exact ⟨ih1 (subset_union_left.trans hsub) hfl'.1,
            ih2 (subset_union_right.trans hsub) hfl'.2⟩
      obtain ⟨γ₁, hfh₁, hcov₁, hvar₁_fr, hvar₁_all⟩ :=
        ihA hchA hDA_comp (inter_subset_left.trans hDball)
        inter_subset_right hDA_pc (hfl_inter dA hDA_leaves) ⟨hp, hpA⟩
      have hlift : ∀ {S : Set ℂ} (hSD : S ⊆ D) {a : ℂ} (ha : a ∈ S) (γS : Path (⟨a, ha⟩ : S) ⟨a,
        ha⟩),
          ∃ γ' : Path (⟨a, hSD ha⟩ : D) ⟨a, hSD ha⟩,
            range (fun t ↦ (γ' t : ℂ)) = range (fun t ↦ (γS t : ℂ)) ∧
            eVariationOn γ' univ = eVariationOn γS univ := fun {S} hSD {_} ha γS ↦
        ⟨{ toFun := fun t ↦ ⟨(γS t : ℂ), hSD (γS t).2⟩
           continuous_toFun := (continuous_subtype_val.comp γS.continuous).subtype_mk _
           source' := Subtype.ext (congrArg (Subtype.val : S → ℂ) γS.source)
           target' := Subtype.ext (congrArg (Subtype.val : S → ℂ) γS.target) },
          rfl, by
            rw [TauCeti.eVariationOn_subtypeVal_comp, TauCeti.eVariationOn_subtypeVal_comp]
            rfl⟩
      have hfr_monoA : p ∈ frontier (A ∪ B) → p ∈ frontier A := fun hpfr ↦
        ⟨subset_closure hpA, fun hpi ↦ hpfr.2 (interior_mono subset_union_left hpi)⟩
      by_cases hDB_ne : (D ∩ B).Nonempty
      · -- Both `D ∩ A` and `D ∩ B` are nonempty: find `q ∈ D ∩ segment ℝ u v`!
        obtain ⟨y, hyD, hyB⟩ := hDB_ne
        obtain ⟨α, hαD⟩ := hDpc.joinedIn p hp y hyD
        have hq_ex : ∃ q ∈ D ∩ segment ℝ u v, True := by
          let α' : Path (⟨p, Or.inl hpA⟩ : ↑(A ∪ B)) ⟨y, Or.inr hyB⟩ :=
            { toFun := fun t ↦ ⟨α t, hDsubAB (hαD t)⟩
              continuous_toFun := α.continuous.subtype_mk _
              source' := Subtype.ext α.source
              target' := Subtype.ext α.target }
          let SA : Set I := { t : I | (α' t : ℂ) ∈ A }
          let SB : Set I := { t : I | (α' t : ℂ) ∈ B }
          have hSA : IsClosed SA := dA.isClosed.preimage (continuous_subtype_val.comp α'.continuous)
          have hSB : IsClosed SB := dB.isClosed.preimage (continuous_subtype_val.comp α'.continuous)
          have h0A : (0 : I) ∈ SA := by change α 0 ∈ A; rw [α.source]; exact hpA
          have h1B : (1 : I) ∈ SB := by change α 1 ∈ B; rw [α.target]; exact hyB
          by_contra hnot
          have hsub : (univ : Set I) ⊆ SAᶜ ∪ SBᶜ := fun t _ ↦ by
            by_contra hnot'
            simp only [mem_union, mem_compl_iff, not_or, not_not] at hnot'
            exact hnot ⟨α t, ⟨hαD t, hAB ▸ ⟨hnot'.1, hnot'.2⟩⟩, trivial⟩
          have hne1 : ((univ : Set I) ∩ SAᶜ).Nonempty :=
            ⟨1, mem_univ 1, fun h1A ↦ hnot ⟨α 1, ⟨hαD 1, hAB ▸ ⟨h1A, h1B⟩⟩, trivial⟩⟩
          have hne2 : ((univ : Set I) ∩ SBᶜ).Nonempty :=
            ⟨0, mem_univ 0, fun h0B ↦ hnot ⟨α 0, ⟨hαD 0, hAB ▸ ⟨h0A, h0B⟩⟩, trivial⟩⟩
          obtain ⟨t, _, htA, htB⟩ := isConnected_univ.isPreconnected SAᶜ SBᶜ
            hSA.isOpen_compl hSB.isOpen_compl hsub hne1 hne2
          exact (α' t).2.elim htA htB
        obtain ⟨q, ⟨hqD, hqseg⟩, -⟩ := hq_ex
        have hqA : q ∈ A := (hAB ▸ hqseg).1
        have hqB : q ∈ B := (hAB ▸ hqseg).2
        have hDB_comp : IsCompact (D ∩ B) := hDcomp.inter_right dB.isClosed
        have hDB_pc : IsPathConnected (D ∩ B) :=
          isPathConnected_inter_of_split dB.isClosed dA.isClosed (by rw [inter_comm]; exact hAB)
            (by rw [union_comm]; exact hDsubAB) hDpc hDseg_conv ⟨q, hqD, hqB⟩
        obtain ⟨γ₂, hfh₂, hcov₂, hvar₂_fr, _⟩ := ihB hchB hDB_comp (inter_subset_left.trans hDball)
          inter_subset_right hDB_pc (hfl_inter dB hDB_leaves) ⟨hqD, hqB⟩
        -- Since `q ∈ segment ℝ u v ⊆ frontier A`, `q ∈ range γ₁`! Splice `γ₂` into `γ₁` at `q`!
        obtain ⟨γ₁', hr₁, hv₁⟩ := hlift inter_subset_left ⟨hp, hpA⟩ γ₁
        obtain ⟨γ₂', hr₂, hv₂⟩ := hlift inter_subset_left ⟨hqD, hqB⟩ γ₂
        have hq_in_γ₁ : q ∈ range (fun t ↦ (γ₁' t : ℂ)) := by
          rw [hr₁]; exact hcov₁ ⟨⟨hqD, hqA⟩, hfrA hqseg⟩
        obtain ⟨t0, ht0⟩ := hq_in_γ₁
        have hq_sub : γ₁' t0 = ⟨q, hqD⟩ := Subtype.ext ht0
        let γ₂'' : Path (γ₁' t0) (γ₁' t0) :=
          { toFun := γ₂'.toFun
            continuous_toFun := γ₂'.continuous
            source' := γ₂'.source.trans hq_sub.symm
            target' := γ₂'.target.trans hq_sub.symm }
        have hr₂'' : range (fun t ↦ (γ₂'' t : ℂ)) = range (fun t ↦ (γ₂' t : ℂ)) := rfl
        have hv₂'' : eVariationOn γ₂'' univ = eVariationOn γ₂' univ := rfl
        obtain ⟨γ, hrγ, hvγ⟩ := splice_closed_path γ₁' t0 γ₂''
        have hrange_val : range (fun t ↦ (γ t : ℂ)) =
            range (fun t ↦ (γ₁ t : ℂ)) ∪ range (fun t ↦ (γ₂ t : ℂ)) := by
          rw [show (fun t ↦ (γ t : ℂ)) = Subtype.val ∘ ⇑γ from rfl, range_comp, hrγ,
            image_union, ← range_comp, ← range_comp]
          change range (fun t ↦ (γ₁' t : ℂ)) ∪ range (fun t ↦ (γ₂'' t : ℂ)) = _
          rw [hr₁, hr₂'', hr₂]
        have hvar₂_b : eVariationOn γ₂ univ ≤ ENNReal.ofReal ((mB : ℝ) * (2 * π * r)) :=
          hvar₂_fr (hfrB hqseg)
        refine ⟨γ, ?_, ?_, ?_, ?_⟩
        · intro z hzD
          rw [hrange_val]
          rcases hDsubAB hzD with hzA | hzB
          · exact filledHull_mono subset_union_left (hfh₁ ⟨hzD, hzA⟩)
          · exact filledHull_mono subset_union_right (hfh₂ ⟨hzD, hzB⟩)
        · intro z ⟨hzD, hzfr⟩
          rw [hrange_val]
          rcases hDsubAB hzD with hzA | hzB
          · left; exact hcov₁ ⟨⟨hzD, hzA⟩, ⟨subset_closure hzA,
            fun h ↦ hzfr.2 (interior_mono subset_union_left h)⟩⟩
          · right; exact hcov₂ ⟨⟨hzD, hzB⟩, ⟨subset_closure hzB,
            fun h ↦ hzfr.2 (interior_mono subset_union_right h)⟩⟩
        · intro hpfr
          calc eVariationOn γ univ
              ≤ eVariationOn γ₁' univ + eVariationOn γ₂'' univ := hvγ
            _ = eVariationOn γ₁ univ + eVariationOn γ₂ univ := by rw [hv₁, hv₂'', hv₂]
            _ ≤ ENNReal.ofReal ((mA : ℝ) * (2 * π * r)) + ENNReal.ofReal ((mB : ℝ) * (2 * π * r)) :=
                add_le_add (hvar₁_fr (hfr_monoA hpfr)) hvar₂_b
            _ = ENNReal.ofReal (((mA + mB : ℕ) : ℝ) * (2 * π * r)) := by
                rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
                congr 1; push_cast; ring
        · calc eVariationOn γ univ
              ≤ eVariationOn γ₁' univ + eVariationOn γ₂'' univ := hvγ
            _ = eVariationOn γ₁ univ + eVariationOn γ₂ univ := by rw [hv₁, hv₂'', hv₂]
            _ ≤ ENNReal.ofReal (2 * r + (mA : ℝ) * (2 * π * r)) +
                ENNReal.ofReal ((mB : ℝ) * (2 * π * r)) :=
                add_le_add hvar₁_all hvar₂_b
            _ = ENNReal.ofReal (2 * r + ((mA + mB : ℕ) : ℝ) * (2 * π * r)) := by
                rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
                congr 1; push_cast; ring
      · -- `D ∩ B = ∅`, so `D ⊆ A` and lifting `γ₁` suffices!
        have hDA_eq : D ∩ A = D := inter_eq_left.mpr fun z hzD ↦
          (hDsubAB hzD).resolve_right fun hzB ↦ hDB_ne ⟨z, hzD, hzB⟩
        obtain ⟨γ₁', hr₁, hv₁⟩ := hlift inter_subset_left ⟨hp, hpA⟩ γ₁
        refine ⟨γ₁', ?_, ?_, ?_, ?_⟩
        · intro z hzD; rw [hr₁]; exact hfh₁ (hDA_eq.symm ▸ hzD)
        · intro z ⟨hzD, hzfr⟩; rw [hr₁]
          have hzA : z ∈ A := (hDA_eq.symm ▸ hzD).2
          exact hcov₁ ⟨⟨hzD, hzA⟩, ⟨subset_closure hzA,
            fun h ↦ hzfr.2 (interior_mono subset_union_left h)⟩⟩
        · intro hpfr
          rw [hv₁]
          refine (hvar₁_fr (hfr_monoA hpfr)).trans (ENNReal.ofReal_le_ofReal ?_)
          have h2pir : 0 ≤ 2 * π * r := by positivity
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) mB]
        · rw [hv₁]
          refine hvar₁_all.trans (ENNReal.ofReal_le_ofReal ?_)
          have h2pir : 0 ≤ 2 * π * r := by positivity
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) mB]
    obtain ⟨hc1, hc2, hch1, hch2⟩ := PolygonDecomp.chordInLeaves_split_iff.mp hch
    obtain ⟨hl1, hl2⟩ := PolygonDecomp.forallLeaves_split_iff.mp hDleaves
    rcases hDsub hp with hp₁ | hp₂
    · exact hside d₁ d₂ hinter hfr₁ hfr₂ hch1 hch2 hc1 hc2 hDsub hl1 hl2 hp₁ ih₁ ih₂
    · have hinter' : R₂ ∩ R₁ = segment ℝ u v := by rw [inter_comm]; exact hinter
      obtain ⟨γ, hfh, hcov, hvar_fr, hvar_all⟩ := hside d₂ d₁ hinter' hfr₂ hfr₁ hch2 hch1 hc2 hc1
        (by rwa [union_comm]) hl2 hl1 hp₂ ih₂ ih₁
      refine ⟨γ, hfh, by rwa [union_comm] at hcov, ?_, ?_⟩
      · rwa [union_comm, Nat.add_comm] at hvar_fr
      · rwa [Nat.add_comm] at hvar_all

/-- **Geodesic Disk Enclosing Tour (`main.tex:185`)**: for any simple polygon `P`, anchor
`s ∈ polygonRegion P`, and radius `r ≥ 0`, there is an anchored tour `γ` staying inside
`geodesicDisk s hs r` whose `filledHull` contains `geodesicDisk s hs r` and whose length is
at most `9 * P.numVertices * r`. -/
theorem exists_enclosing_tour_in_geodesicDisk (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices]
    {s : ℂ} (hs : s ∈ polygonRegion P) {r : ℝ} (hr : 0 ≤ r) :
    ∃ γ : AnchoredTour P s hs,
      tourImage γ ⊆ geodesicDisk s hs r ∧
      geodesicDisk s hs r ⊆ filledHull (tourImage γ) ∧
      tourLength γ ≤ ENNReal.ofReal (9 * (P.numVertices : ℝ) * r) := by
  obtain ⟨d, hch, _⟩ := exists_polygonDecomp P
  let D := geodesicDisk s hs r
  have hDcomp : IsCompact D := isCompact_geodesicDisk P hs r
  have hDball : D ⊆ closedBall s r := fun x hx ↦ by
    obtain ⟨hxP, hxd⟩ := mem_geodesicDisk_iff.mp hx
    rw [Metric.mem_closedBall, dist_comm]
    have h1 : edist s x ≤ ENNReal.ofReal r :=
      (TauCeti.edist_le_intrinsicEDist (⟨s, hs⟩ : polygonRegion P) ⟨x, hxP⟩).trans hxd
    rw [edist_dist] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hr).mp h1
  have hDsub : D ⊆ polygonRegion P := geodesicDisk_subset_polygonRegion r
  have hsD : s ∈ D := start_mem_geodesicDisk r
  have hDpc : IsPathConnected D := by
    refine ⟨s, hsD, fun {x} hx ↦ ?_⟩
    obtain ⟨hxP, hxd⟩ := mem_geodesicDisk_iff.mp hx
    obtain ⟨α, hα_var, _⟩ := exists_geodesic_path P hs hxP
    refine ⟨⟨⟨fun t ↦ (α t : ℂ), continuous_subtype_val.comp α.continuous⟩,
      congrArg (Subtype.val : polygonRegion P → ℂ) α.source,
      congrArg (Subtype.val : polygonRegion P → ℂ) α.target⟩, fun t ↦ ?_⟩
    rw [mem_geodesicDisk_iff]
    refine ⟨(α t).2, ?_⟩
    let φ : I → I := fun u ↦ ⟨(u : ℝ) * (t : ℝ),
      ⟨mul_nonneg u.2.1 t.2.1,
        calc (u : ℝ) * (t : ℝ) ≤ 1 * 1 := mul_le_mul u.2.2 t.2.2 t.2.1 zero_le_one
          _ = 1 := one_mul 1⟩⟩
    let α₁ : Path (⟨s, hs⟩ : polygonRegion P) (α t) :=
      { toFun := fun u ↦ α (φ u)
        continuous_toFun := α.continuous.comp ((by fun_prop : Continuous fun u : I ↦
          (u : ℝ) * (t : ℝ)).subtype_mk _)
        source' := by have : φ 0 = 0 := Subtype.ext (by simp [φ]); rw [this, α.source]
        target' := by have : φ 1 = t := Subtype.ext (by simp [φ]); rw [this] }
    have hφ_mono : Monotone φ := fun a b hab ↦
      Subtype.mk_le_mk.mpr (by nlinarith [show (a : ℝ) ≤ (b : ℝ) from hab, t.2.1])
    calc TauCeti.intrinsicEDist (⟨s, hs⟩ : polygonRegion P) ⟨(α t : ℂ), (α t).2⟩
        ≤ eVariationOn α₁ univ := Path.intrinsicEDist_le_eVariationOn α₁
      _ ≤ eVariationOn α univ :=
          eVariationOn.comp_le_of_monotoneOn α φ (hφ_mono.monotoneOn univ) (fun _ _ ↦ mem_univ _)
      _ = TauCeti.intrinsicEDist (⟨s, hs⟩ : polygonRegion P) ⟨x, hxP⟩ := hα_var
      _ ≤ ENNReal.ofReal r := hxd
  have hDleaves := convex_geodesicDisk_inter_leaf hch hs r
  obtain ⟨γD, hfh, _, _, hvar⟩ := exists_enclosing_tour_decomp d hch hr hDcomp hDball hDsub hDpc
    hDleaves hsD
  let γ : AnchoredTour P s hs :=
    { toFun := fun t ↦ ⟨(γD t : ℂ), hDsub (γD t).2⟩
      continuous_toFun := (continuous_subtype_val.comp γD.continuous).subtype_mk _
      source' := Subtype.ext (congrArg (Subtype.val : D → ℂ) γD.source)
      target' := Subtype.ext (congrArg (Subtype.val : D → ℂ) γD.target) }
  have himg : tourImage γ = range (fun t ↦ (γD t : ℂ)) := by
    ext z; simp only [mem_tourImage_iff, mem_range]; rfl
  have hlen : tourLength γ = eVariationOn γD univ := by
    rw [tourLength_eq_eVariationOn, TauCeti.eVariationOn_subtypeVal_comp,
      TauCeti.eVariationOn_subtypeVal_comp]; rfl
  refine ⟨γ, ?_, by rwa [himg], ?_⟩
  · rw [himg]; rintro _ ⟨t, rfl⟩; exact (γD t).2
  · rw [hlen]
    refine hvar.trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 : 3 ≤ P.numVertices := P.isSimple.three_le
    have hsub : ((P.numVertices - 2 : ℕ) : ℝ) = (P.numVertices : ℝ) - 2 := Nat.cast_sub (by omega)
    have hpi : π < 3.15 := Real.pi_lt_d2
    have hn3 : (3 : ℝ) ≤ (P.numVertices : ℝ) := by exact_mod_cast h3
    rw [hsub]
    nlinarith [mul_le_mul_of_nonneg_right (show 2 * π ≤ 6.3 by linarith) hr]

/-- **Lemma 5 (`lem:bounding_gamma_prime`, `main.tex:178-186`)**: for any simple `n`-gon `P`,
anchor `s ∈ polygonRegion P`, quota `A ≤ polygonArea P`, and any radius `r ≥ r_min`, the
shortest single quota watchman route `γ` within `geodesicDisk s hs r` satisfies
`r_min ≤ |γ| ≤ 9 * n * r_min`. -/
theorem bounding_gamma_prime (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices]
    {s : ℂ} (hs : s ∈ polygonRegion P) {A : ℝ≥0∞} {r : ℝ}
    (hA : A ≤ polygonArea P) (hr : minQuotaRadius s hs A ≤ r) :
    ENNReal.ofReal (minQuotaRadius s hs A) ≤ singleQuotaOptInDisk s hs r A ∧
    singleQuotaOptInDisk s hs r A ≤
      ENNReal.ofReal (9 * (P.numVertices : ℝ) * minQuotaRadius s hs A) := by
  let r₀ := minQuotaRadius s hs A
  have hr₀_nn : 0 ≤ r₀ := minQuotaRadius_nonneg s hs A
  constructor
  · refine le_singleQuotaOptInDisk fun γ _ hvis ↦ ?_
    by_cases hfin : tourLength γ = ⊤
    · rw [hfin]; exact le_top
    · have hle := (minQuotaRadius_le_tourLength hvis hfin).2
      calc ENNReal.ofReal r₀ ≤ ENNReal.ofReal (tourLength γ).toReal :=
            ENNReal.ofReal_le_ofReal hle
        _ = tourLength γ := ENNReal.ofReal_toReal hfin
  · obtain ⟨γ, hγ_disk, hγ_fh, hγ_len⟩ := exists_enclosing_tour_in_geodesicDisk P hs hr₀_nn
    have hγ_disk_r : tourImage γ ⊆ geodesicDisk s hs r :=
      hγ_disk.trans (geodesicDisk_mono hr)
    have hγ_vis : A ≤ volume (visibilityRegion (polygonRegion P) (tourImage γ)) := by
      have hV_sub : visibilityRegion (polygonRegion P) (geodesicDisk s hs r₀) ⊆
          visibilityRegion (polygonRegion P) (tourImage γ) :=
        visibilityRegion_subset_of_filledHull (isCompact_tourImage γ).isClosed
          (tourImage_subset_polygonRegion γ) hγ_fh
      exact
        (volume_visibilityRegion_geodesicDisk_minQuotaRadius P hs hA).trans (measure_mono hV_sub)
    exact (singleQuotaOptInDisk_le hγ_disk_r hγ_vis).trans hγ_len

/-! ### Part 3: Unconditional Budget Watchman Route (Lemma 4 via Arzelà–Ascoli) -/

/-- Reparameterize any finite-length anchored tour `γ` in `geodesicDisk s hs r` of length `≤ B`
into a continuous `1`-periodic `B`-Lipschitz map `y : ℝ → ℂ` with identical image. -/
private lemma reparam_tour_periodic_lipschitz {P : SimplePolygon ℝ ℂ}
    {s : ℂ} {hs : s ∈ polygonRegion P} {r B : ℝ} (hB : 0 ≤ B)
    (γ : AnchoredTour P s hs) (hγ_disk : tourImage γ ⊆ geodesicDisk s hs r)
    (hγ_len : tourLength γ ≤ ENNReal.ofReal B) :
    ∃ y : ℝ → ℂ,
      Continuous y ∧
      Function.Periodic y 1 ∧
      y 0 = s ∧
      (∀ t, y t ∈ geodesicDisk s hs r) ∧
      y '' Icc 0 1 = tourImage γ ∧
      ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, t₁ ≤ t₂ →
        dist (y t₂) (y t₁) ≤ B * (t₂ - t₁) := by
  let clamp : ℝ → I :=
    fun t ↦ ⟨max 0 (min 1 t), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  let γR : ℝ → ℂ := fun t ↦ (γ (clamp t) : ℂ)
  have hclamp_cont : Continuous clamp :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  have hγR_cont : Continuous γR := (continuous_subtype_val.comp γ.continuous).comp hclamp_cont
  have hγR_eq : ∀ t : I, γR (t : ℝ) = (γ t : ℂ) := fun t ↦ by
    have hc : clamp (t : ℝ) = t := Subtype.ext (by
      change max 0 (min 1 (t : ℝ)) = (t : ℝ)
      rw [min_eq_right t.2.2, max_eq_right t.2.1])
    dsimp only [γR]; rw [hc]
  have hγR_var : eVariationOn γR (Icc 0 1) = tourLength γ := by
    rw [tourLength_eq_eVariationOn, TauCeti.eVariationOn_subtypeVal_comp]
    apply le_antisymm
    · exact eVariationOn.comp_le_of_monotoneOn (fun t : I ↦ (γ t : ℂ)) clamp
        (fun a _ b _ hab ↦ Subtype.mk_le_mk.mpr (max_le_max_left 0 (min_le_min_left 1 hab)))
        (fun _ _ ↦ mem_univ _)
    · have h2 : eVariationOn (γR ∘ (Subtype.val : I → ℝ)) univ ≤ eVariationOn γR (Icc 0 1) :=
        eVariationOn.comp_le_of_monotoneOn γR (Subtype.val : I → ℝ)
          (fun _ _ _ _ hab ↦ hab) (fun t _ ↦ t.2)
      have hcongr : (γR ∘ (Subtype.val : I → ℝ)) = fun t : I ↦ (γ t : ℂ) := funext hγR_eq
      rwa [hcongr] at h2
  have hγR_bv : BoundedVariationOn γR (Icc 0 1) := by
    rw [BoundedVariationOn, hγR_var]
    exact lt_of_le_of_lt hγ_len ENNReal.ofReal_lt_top |>.ne
  let L : ℝ := (eVariationOn γR (Icc 0 1)).toReal
  have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
  have hL_le_B : L ≤ B := by
    dsimp only [L]; rw [hγR_var]
    exact (ENNReal.toReal_le_of_le_ofReal hB hγ_len)
  have hγR_0 : γR 0 = s := by
    rw [show (0 : ℝ) = ((0 : I) : ℝ) from rfl, hγR_eq 0]
    exact congrArg (Subtype.val : polygonRegion P → ℂ) γ.source
  have hγR_1 : γR 1 = s := by
    rw [show (1 : ℝ) = ((1 : I) : ℝ) from rfl, hγR_eq 1]
    exact congrArg (Subtype.val : polygonRegion P → ℂ) γ.target
  let g : ℝ → ℂ := naturalParameterization γR (Icc 0 1) 0
  have hg_img : g '' Icc 0 L = γR '' Icc 0 1 :=
    hγR_bv.image_naturalParameterization_Icc hγR_cont.continuousOn zero_le_one
  have hg_0 : g 0 = s := by
    rw [← hγR_0]
    exact
      hγR_bv.locallyBoundedVariationOn.naturalParameterization_zero (left_mem_Icc.mpr zero_le_one)
  have hg_L : g L = s := by
    rw [← hγR_1]
    exact hγR_bv.naturalParameterization_toReal_eVariationOn zero_le_one
  obtain ⟨g', hg'_lip, hg'_fac⟩ :=
    hγR_bv.exists_arclength_factorization hγR_cont.continuousOn zero_le_one
  have hg_eq_g' : EqOn g' g (Icc 0 L) :=
    hγR_bv.eqOn_naturalParameterization hγR_cont.continuousOn zero_le_one hg'_fac.1
  have hg_lip : LipschitzOnWith 1 g (Icc 0 L) := fun x hx y hy ↦ by
    rw [← hg_eq_g' hx, ← hg_eq_g' hy]; exact hg'_lip hx hy
  let y : ℝ → ℂ := fun t ↦ g (Int.fract t * L)
  have hy_per : Function.Periodic y 1 := fun t ↦ by dsimp only [y]; rw [Int.fract_add_one]
  have hy_0 : y 0 = s := by simp [y, hg_0]
  have hy_Icc : ∀ t ∈ Icc (0 : ℝ) 1, y t = g (t * L) := fun t ht ↦ by
    by_cases ht1 : t = 1
    · subst ht1; simp [y, hg_0, hg_L]
    · have ht_lt : t < 1 := lt_of_le_of_ne ht.2 ht1
      dsimp only [y]; rw [Int.fract_eq_self.mpr ⟨ht.1, ht_lt⟩]
  have hy_lip_Icc : ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, t₁ ≤ t₂ →
      dist (y t₂) (y t₁) ≤ B * (t₂ - t₁) := by
    intro t₁ ht₁ t₂ ht₂ h12
    rw [hy_Icc t₁ ht₁, hy_Icc t₂ ht₂]
    have h1 : t₁ * L ∈ Icc 0 L := ⟨mul_nonneg ht₁.1 hL_nn, by nlinarith [ht₁.2]⟩
    have h2 : t₂ * L ∈ Icc 0 L := ⟨mul_nonneg ht₂.1 hL_nn, by nlinarith [ht₂.2]⟩
    have hdist := hg_lip.dist_le_mul (t₂ * L) h2 (t₁ * L) h1
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, ← sub_mul,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr h12) hL_nn)] at hdist
    calc dist (g (t₂ * L)) (g (t₁ * L)) ≤ (t₂ - t₁) * L := hdist
      _ ≤ (t₂ - t₁) * B := mul_le_mul_of_nonneg_left hL_le_B (sub_nonneg.mpr h12)
      _ = B * (t₂ - t₁) := mul_comm _ _
  have hy_cont : Continuous y := by
    -- Continuous on `[0, 1]` with `y 0 = y 1` and `1`-periodic ⇒ globally continuous!
    have hcont_Icc : ContinuousOn y (Icc 0 1) := by
      have hcont_g : ContinuousOn (fun t ↦ g (t * L)) (Icc 0 1) :=
        hg_lip.continuousOn.comp (continuous_id.mul continuous_const).continuousOn
          fun t ht ↦ ⟨mul_nonneg ht.1 hL_nn, by nlinarith [ht.2]⟩
      exact hcont_g.congr hy_Icc
    rw [continuous_iff_continuousAt]
    intro t
    have hshift : ∀ k : ℤ, ContinuousOn y (Icc (k : ℝ) (k + 1)) := fun k ↦ by
      have heq : EqOn y (fun x ↦ y (x - k)) (Icc (k : ℝ) (k + 1)) := fun x _ ↦ by
        dsimp only
        have h1 : x - (k : ℝ) = x + ((-k : ℤ) : ℝ) * 1 := by push_cast; ring
        rw [h1, hy_per.int_mul (-k) x]
      refine (hcont_Icc.comp (continuous_id.sub continuous_const).continuousOn
        (fun x hx ↦ ⟨by change 0 ≤ x - (k : ℝ); linarith [hx.1],
          by change x - (k : ℝ) ≤ 1; linarith [hx.2]⟩)).congr heq
    let k : ℤ := Int.floor t
    by_cases htk : t = k
    · -- `t = k`: glue `[k - 1, k]` and `[k, k + 1]`!
      have h1 : ContinuousOn y (Icc ((k - 1 : ℤ) : ℝ) ((k - 1 : ℤ) + 1)) := hshift (k - 1)
      have h2 : ContinuousOn y (Icc (k : ℝ) (k + 1)) := hshift k
      have hunion : ContinuousOn y (Icc ((k : ℝ) - 1) (k + 1)) := by
        have heq1 : Icc ((k : ℝ) - 1) (k + 1) = Icc ((k - 1 : ℤ) : ℝ) ((k - 1 : ℤ) + 1) ∪
            Icc (k : ℝ) (k + 1) := by
          ext x; simp only [mem_Icc, mem_union, Int.cast_sub, Int.cast_one]
          constructor
          · intro ⟨h1', h2'⟩; rcases le_total x k with hx | hx
            · left; exact ⟨h1', by linarith⟩
            · right; exact ⟨hx, h2'⟩
          · rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩) <;> exact ⟨by linarith, by linarith⟩
        rw [heq1]
        exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
      exact hunion.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    · have hgt : (k : ℝ) < t := lt_of_le_of_ne (Int.floor_le t) (Ne.symm htk)
      have hlt : t < (k : ℝ) + 1 := Int.lt_floor_add_one t
      exact (hshift k).continuousAt (Icc_mem_nhds hgt hlt)
  have hγR_img : γR '' Icc 0 1 = tourImage γ := by
    ext z; simp only [mem_image, mem_Icc, mem_tourImage_iff]; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, (hγR_eq ⟨t, ht⟩).symm⟩
    · rintro ⟨t, rfl⟩; exact ⟨t.1, t.2, hγR_eq t⟩
  have hy_img : y '' Icc 0 1 = tourImage γ := by
    rw [← hγR_img, ← hg_img]
    ext z; simp only [mem_image]; constructor
    · rintro ⟨t, ht, rfl⟩
      rw [hy_Icc t ht]
      exact ⟨t * L, ⟨mul_nonneg ht.1 hL_nn, by nlinarith [ht.2]⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      by_cases hL0 : L = 0
      · have hu0 : u = 0 := le_antisymm (hL0 ▸ hu.2) hu.1
        subst hu0; exact ⟨0, left_mem_Icc.mpr zero_le_one, by simp [y]⟩
      · have hLp : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL0)
        refine ⟨u / L, ⟨div_nonneg hu.1 hLp.le, (div_le_one hLp).mpr hu.2⟩, ?_⟩
        rw [hy_Icc (u / L) ⟨div_nonneg hu.1 hLp.le, (div_le_one hLp).mpr hu.2⟩,
          div_mul_cancel₀ _ hLp.ne']
  have hy_disk : ∀ t, y t ∈ geodesicDisk s hs r := fun t ↦ by
    have hf : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have hmem : y (Int.fract t) ∈ y '' Icc 0 1 := mem_image_of_mem y hf
    rw [hy_img] at hmem
    have hy_eq : y t = y (Int.fract t) := by
      dsimp only [y]; rw [Int.fract_fract]
    rw [hy_eq]; exact hγ_disk hmem
  exact ⟨y, hy_cont, hy_per, hy_0, hy_disk, hy_img, hy_lip_Icc⟩

/-- **Lemma 4 (`lem:budget_watchman`, `main.tex:167-170`)**: for any simple polygon `P`, anchor
`s ∈ polygonRegion P`, radius `r ≥ 0`, budget `B ≥ 0`, and `ε > 0`, there exists an anchored tour
`γ'` of length at most `(1 + ε) * B` contained in `geodesicDisk s hs (r + ε * r)` that sees at
least as much visibility area as every `B`-length tour within `geodesicDisk s hs r`. -/
theorem exists_budget_watchman_route (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices]
    {s : ℂ} (hs : s ∈ polygonRegion P) {r B ε : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ γ' : AnchoredTour P s hs,
      tourLength γ' ≤ ENNReal.ofReal ((1 + ε) * B) ∧
      tourImage γ' ⊆ geodesicDisk s hs (r + ε * r) ∧
      ∀ γ : AnchoredTour P s hs,
        tourImage γ ⊆ geodesicDisk s hs r →
        tourLength γ ≤ ENNReal.ofReal B →
        volume (visibilityRegion (polygonRegion P) (tourImage γ)) ≤
          volume (visibilityRegion (polygonRegion P) (tourImage γ')) := by
  let F : Set (AnchoredTour P s hs) :=
    { γ | tourImage γ ⊆ geodesicDisk s hs r ∧ tourLength γ ≤ ENNReal.ofReal B }
  let S : ℝ≥0∞ := ⨆ γ : F, volume (visibilityRegion (polygonRegion P) (tourImage γ.1))
  have hS_fin : S < ⊤ := by
    refine lt_of_le_of_lt ?_ ((isCompact_polygonRegion P).measure_lt_top (μ := volume))
    refine iSup_le fun γ ↦ measure_mono (visibilityRegion_subset (polygonRegion P) _)
  have hF_ne : Nonempty F := by
    let γ0 : AnchoredTour P s hs := Path.refl (⟨s, hs⟩ : polygonRegion P)
    refine ⟨⟨γ0, ?_, ?_⟩⟩
    · intro z hz
      obtain ⟨_, rfl⟩ := mem_tourImage_iff.mp hz
      exact start_mem_geodesicDisk r
    · rw [tourLength_eq_eVariationOn, Path.eVariationOn_refl]; exact bot_le
  -- Pick a maximizing sequence `γseq : ℕ → F` with `volume (V(γseq k)) → S`.
  have hseq_ex : ∀ k : ℕ, ∃ γ : F,
      S ≤ volume (visibilityRegion (polygonRegion P) (tourImage γ.1)) +
        ENNReal.ofReal (1 / (k + 1 : ℝ)) := by
    intro k
    by_cases hS0 : S = 0
    · obtain ⟨γ0⟩ := hF_ne
      exact ⟨γ0, by rw [hS0]; exact bot_le⟩
    · have hpos : 0 < ENNReal.ofReal (1 / (k + 1 : ℝ)) := ENNReal.ofReal_pos.mpr (by positivity)
      by_contra hnone; push Not at hnone
      let δ := ENNReal.ofReal (1 / (k + 1 : ℝ))
      have hsub : ∀ γ : F, volume (visibilityRegion (polygonRegion P) (tourImage γ.1)) ≤ S - δ :=
        fun γ ↦ ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top (hnone γ).le
      have hS_le : S ≤ S - δ := iSup_le hsub
      rcases le_or_gt S δ with hSd | hSd
      · have h0 : S - δ = 0 := tsub_eq_zero_of_le hSd
        rw [h0] at hS_le; exact hS0 (le_antisymm hS_le bot_le)
      · have hlt : S - δ < S := ENNReal.sub_lt_self hS_fin.ne hS0 hpos.ne'
        exact not_lt.mpr hS_le hlt
  choose γseq hγseq using hseq_ex
  -- Reparameterize every `γseq k` into a continuous `1`-periodic `B`-Lipschitz map `y k`.
  have hy_ex : ∀ k : ℕ, ∃ y : ℝ → ℂ,
      Continuous y ∧ Function.Periodic y 1 ∧ y 0 = s ∧
      (∀ t, y t ∈ geodesicDisk s hs r) ∧ y '' Icc 0 1 = tourImage (γseq k).1 ∧
      ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, t₁ ≤ t₂ →
        dist (y t₂) (y t₁) ≤ B * (t₂ - t₁) :=
    fun k ↦ reparam_tour_periodic_lipschitz hB (γseq k).1 (γseq k).2.1 (γseq k).2.2
  choose y hy_cont hy_per hy_0 hy_disk hy_img hy_lip using hy_ex
  -- Apply TauCeti's periodic Arzelà–Ascoli theorem on compact `geodesicDisk s hs r`!
  have hρ_tend : Tendsto (fun d : ℝ ↦ B * d) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_mul B).tendsto (0 : ℝ)
  obtain ⟨ψ, hψ_mono, ystar, hystar_per, hystar_cont, htend⟩ :=
    TauCeti.exists_tendstoUniformly_subseq_of_periodic_of_modulus
      (isCompact_geodesicDisk P hs r) hy_cont hy_per hy_disk hρ_tend hy_lip
  have hystar_0 : ystar 0 = s := by
    have hpt := htend.tendsto_at 0
    have heq : (fun n ↦ y (ψ n) 0) = fun _ ↦ s := funext fun n ↦ hy_0 (ψ n)
    rw [heq] at hpt
    exact tendsto_nhds_unique hpt tendsto_const_nhds
  have hystar_1 : ystar 1 = s := by
    have := hystar_per 0; rw [zero_add] at this; rw [this, hystar_0]
  have hystar_disk : ∀ t : ℝ, ystar t ∈ geodesicDisk s hs r := fun t ↦
    (isCompact_geodesicDisk P hs r).isClosed.mem_of_tendsto (htend.tendsto_at t)
      (Eventually.of_forall fun n ↦ hy_disk (ψ n) t)
  have hystar_lip : ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, t₁ ≤ t₂ →
      dist (ystar t₂) (ystar t₁) ≤ B * (t₂ - t₁) := fun t₁ ht₁ t₂ ht₂ h12 ↦
    le_of_tendsto ((htend.tendsto_at t₂).dist (htend.tendsto_at t₁))
      (Eventually.of_forall fun n ↦ hy_lip (ψ n) t₁ ht₁ t₂ ht₂ h12)
  -- Wrap `ystar|_{[0, 1]}` as an `AnchoredTour P s hs`.
  let γ' : AnchoredTour P s hs :=
    { toFun := fun t ↦ ⟨ystar (t : ℝ), geodesicDisk_subset_polygonRegion r (hystar_disk t)⟩
      continuous_toFun := (hystar_cont.comp continuous_subtype_val).subtype_mk _
      source' := Subtype.ext hystar_0
      target' := Subtype.ext hystar_1 }
  have hγ'_disk : tourImage γ' ⊆ geodesicDisk s hs r := by
    intro z hz
    obtain ⟨t, rfl⟩ := mem_tourImage_iff.mp hz
    exact hystar_disk t
  have hγ'_len : tourLength γ' ≤ ENNReal.ofReal B := by
    rw [tourLength_eq_eVariationOn, TauCeti.eVariationOn_subtypeVal_comp]
    have hlip : LipschitzWith (Real.toNNReal B) (fun t : I ↦ ystar (t : ℝ)) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro a b
      rw [Real.coe_toNNReal B hB, Subtype.dist_eq, Real.dist_eq]
      rcases le_total (a : ℝ) (b : ℝ) with hab | hba
      · rw [abs_of_nonpos (sub_nonpos.mpr hab), dist_comm]
        simpa [neg_sub] using hystar_lip a a.2 b b.2 hab
      · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
        exact hystar_lip b b.2 a a.2 hba
    calc eVariationOn (fun t : I ↦ ystar (t : ℝ)) univ
        ≤ (Real.toNNReal B : ℝ≥0∞) := hlip.eVariationOn_unitInterval_le
      _ = ENNReal.ofReal B := rfl
  -- Upper semicontinuity of `volume (visibilityRegion P ·)`: `S ≤ volume (V(tourImage γ'))`!
  have hγ'_max : S ≤ volume (visibilityRegion (polygonRegion P) (tourImage γ')) := by
    let K : ℕ → Set ℂ := fun m ↦
      { x ∈ polygonRegion P | ∃ z ∈ tourImage γ', dist x z ≤ 1 / (m + 1 : ℝ) }
    have hK_comp : ∀ m, IsCompact (K m) := fun m ↦ by
      have hcl : IsClosed (K m) := by
        have heq : K m = polygonRegion P ∩ { x | infDist x (tourImage γ') ≤ 1 / (m + 1 : ℝ) } := by
          ext x; simp only [K, mem_ofPred_eq, mem_inter_iff]
          constructor
          · rintro ⟨hxP, z, hz, hxz⟩
            exact ⟨hxP, (Metric.infDist_le_dist_of_mem hz).trans hxz⟩
          · rintro ⟨hxP, hinf⟩
            obtain ⟨z, hz, hdist⟩ := (isCompact_tourImage γ').exists_infDist_eq_dist
              ⟨s, start_mem_tourImage γ'⟩ x
            exact ⟨hxP, z, hz, hdist ▸ hinf⟩
        rw [heq]
        exact (isClosed_polygonRegion P).inter
          (isClosed_Iic.preimage (Metric.continuous_infDist_pt (tourImage γ')))
      exact (isCompact_polygonRegion P).of_isClosed_subset hcl (fun _ h ↦ h.1)
    have hK_anti : Antitone K := fun a b hab x ⟨hxP, z, hz, hxz⟩ ↦
      ⟨hxP, z, hz, hxz.trans (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hab 1))⟩
    have hS_le_Km : ∀ m : ℕ, S ≤ volume (visibilityRegion (polygonRegion P) (K m)) := by
      intro m
      rw [Metric.tendstoUniformly_iff] at htend
      obtain ⟨N, hN⟩ := eventually_atTop.mp (htend (1 / (m + 1 : ℝ)) (by positivity))
      have hsub_n : ∀ n ≥ N, tourImage (γseq (ψ n)).1 ⊆ K m := fun n hn x hx ↦ by
        rw [← hy_img (ψ n)] at hx
        obtain ⟨t, ht, rfl⟩ := hx
        refine ⟨geodesicDisk_subset_polygonRegion r (hy_disk (ψ n) t), ystar t, ?_, ?_⟩
        · exact mem_tourImage_iff.mpr ⟨⟨t, ht⟩, rfl⟩
        · rw [dist_comm]; exact (hN n hn t).le
      have hle_add : ∀ n ≥ N,
          S ≤ volume (visibilityRegion (polygonRegion P) (K m)) + ENNReal.ofReal (1 / (n +
            1 : ℝ)) := by
        intro n hn
        have hψ : n ≤ ψ n := hψ_mono.id_le n
        have h1 : S ≤ volume (visibilityRegion (polygonRegion P) (tourImage (γseq (ψ n)).1)) +
            ENNReal.ofReal (1 / (ψ n + 1 : ℝ)) := hγseq (ψ n)
        have h2 : volume (visibilityRegion (polygonRegion P) (tourImage (γseq (ψ n)).1)) ≤
            volume (visibilityRegion (polygonRegion P) (K m)) :=
          measure_mono (visibilityRegion_mono (hsub_n n hn))
        have h3 : ENNReal.ofReal (1 / (ψ n + 1 : ℝ)) ≤ ENNReal.ofReal (1 / (n + 1 : ℝ)) :=
          ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hψ 1))
        exact h1.trans (add_le_add h2 h3)
      have htend_rhs : Tendsto
          (fun n : ℕ ↦ volume (visibilityRegion (polygonRegion P) (K m)) +
            ENNReal.ofReal (1 / (n + 1 : ℝ)))
          atTop (𝓝 (volume (visibilityRegion (polygonRegion P) (K m)) + 0)) := by
        refine tendsto_const_nhds.add ?_
        have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hcomp := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0)
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using hcomp
      rw [add_zero] at htend_rhs
      exact ge_of_tendsto htend_rhs (eventually_atTop.mpr ⟨N, hle_add⟩)
    -- By Cantor intersection, `⋂ m, V(K m) = V(tourImage γ')`!
    let V : ℕ → Set ℂ := fun m ↦ visibilityRegion (polygonRegion P) (K m)
    have hV_anti : Antitone V := fun a b hab ↦ visibilityRegion_mono (hK_anti hab)
    have hV_inter : (⋂ m, V m) = visibilityRegion (polygonRegion P) (tourImage γ') := by
      ext y; simp only [V, mem_iInter, mem_visibilityRegion_iff]; constructor
      · intro hy
        let C : ℕ → Set ℂ := fun m ↦ K m ∩ { x | Sees (polygonRegion P) x y }
        have hC_ne : ∀ m, (C m).Nonempty := fun m ↦ by
          obtain ⟨x, hxK, hsees⟩ := hy m; exact ⟨x, hxK, hsees⟩
        have hC_comp : ∀ m, IsCompact (C m) := fun m ↦
          (hK_comp m).of_isClosed_subset
            ((hK_comp m).isClosed.inter
              ((isClosed_sees_set P).preimage (continuous_id.prodMk continuous_const)))
            inter_subset_left
        have hC_anti : Antitone C := fun a b hab ↦ inter_subset_inter_left _ (hK_anti hab)
        obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
          C (fun m ↦ hC_anti (Nat.le_succ m)) hC_ne (hC_comp 0) (fun m ↦ (hC_comp m).isClosed)
        have hsees : Sees (polygonRegion P) x y := (mem_iInter.mp hx 0).2
        have hx_mem : x ∈ tourImage γ' := by
          rw [← (isCompact_tourImage γ').isClosed.closure_eq, Metric.mem_closure_iff]
          intro δ hδ
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
          obtain ⟨z, hz, hxz⟩ := (mem_iInter.mp hx m).1.2
          exact ⟨z, hz, lt_of_le_of_lt hxz hm⟩
        exact ⟨x, hx_mem, hsees⟩
      · intro ⟨x, hx, hsees⟩ m
        exact ⟨x, ⟨tourImage_subset_polygonRegion γ' hx, x, hx,
          by simp only [dist_self, one_div, inv_nonneg]; positivity⟩, hsees⟩
    have hV_meas : ∀ m, NullMeasurableSet (V m) volume := fun m ↦
      (isCompact_visibilityRegion P (hK_comp m)).isClosed.measurableSet.nullMeasurableSet
    have hV_fin : volume (V 0) ≠ ⊤ := ne_top_of_le_ne_top
      (isCompact_polygonRegion P).measure_lt_top.ne
      (measure_mono (visibilityRegion_subset (polygonRegion P) _))
    rw [← hV_inter, hV_anti.measure_iInter hV_meas ⟨0, hV_fin⟩]
    exact le_iInf hS_le_Km
  refine ⟨γ', hγ'_len.trans (ENNReal.ofReal_le_ofReal (by nlinarith)),
    hγ'_disk.trans (geodesicDisk_mono (by nlinarith)), fun γ hdisk hlen ↦ ?_⟩
  exact (le_iSup (fun g : F ↦ volume (visibilityRegion (polygonRegion P) (tourImage g.1)))
    ⟨γ, hdisk, hlen⟩).trans hγ'_max

/-- Canonical budget-watchman subroutine realizing **Lemma 4 (`lem:budget_watchman`)**
unconditionally under standard Lean axioms. -/
noncomputable def budgetWatchmanRoute (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices]
    {s : ℂ} (hs : s ∈ polygonRegion P) (r B ε : ℝ) (hr : 0 ≤ r) (hB : 0 ≤ B) (hε : 0 < ε) :
    AnchoredTour P s hs :=
  (exists_budget_watchman_route P hs hr hB hε).choose

/-- Length bound of `budgetWatchmanRoute` (`≤ (1 + ε) * B`). -/
theorem tourLength_budgetWatchmanRoute_le (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices]
    {s : ℂ} (hs : s ∈ polygonRegion P) {r B ε : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B) (hε : 0 < ε) :
    tourLength (budgetWatchmanRoute P hs r B ε hr hB hε) ≤ ENNReal.ofReal ((1 + ε) * B) :=
  (exists_budget_watchman_route P hs hr hB hε).choose_spec.1

/-- Geodesic-disk containment of `budgetWatchmanRoute` (`⊆ C_g(r + ε r)`). -/
theorem tourImage_budgetWatchmanRoute_subset (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices]
    {s : ℂ} (hs : s ∈ polygonRegion P) {r B ε : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B) (hε : 0 < ε) :
    tourImage (budgetWatchmanRoute P hs r B ε hr hB hε) ⊆ geodesicDisk s hs (r + ε * r) :=
  (exists_budget_watchman_route P hs hr hB hε).choose_spec.2.1

/-- Visibility optimality of `budgetWatchmanRoute` over all `B`-length tours in `C_g(r)`. -/
theorem volume_visibilityRegion_le_budgetWatchmanRoute (P : SimplePolygon ℝ ℂ)
    [NeZero P.numVertices] {s : ℂ} (hs : s ∈ polygonRegion P) {r B ε : ℝ}
    (hr : 0 ≤ r) (hB : 0 ≤ B) (hε : 0 < ε) {γ : AnchoredTour P s hs}
    (hdisk : tourImage γ ⊆ geodesicDisk s hs r) (hlen : tourLength γ ≤ ENNReal.ofReal B) :
    volume (visibilityRegion (polygonRegion P) (tourImage γ)) ≤
      volume (visibilityRegion (polygonRegion P)
        (tourImage (budgetWatchmanRoute P hs r B ε hr hB hε))) :=
  (exists_budget_watchman_route P hs hr hB hε).choose_spec.2.2 γ hdisk hlen

end

end Papers.arxiv_2405_21034
