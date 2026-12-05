module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. E. Calderón, E. Villar-Sepúlveda,
   "Unifying topological entropy notions for piecewise continuous maps on the interval",
   arXiv:2404.10867, https://arxiv.org/abs/2404.10867. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10867.IterateEntropy
public import Papers.arxiv_2404_10867.LapEntropy

import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Natural Cover, Preimages of Boundaries, and Lower Bound for Lap Entropy

Formalization of Section 7.1 (`main.tex:979-1078`) of *Unifying topological entropy notions for
piecewise continuous maps on the interval* (`arXiv:2404.10867`): invariance of `pcEntropy` under
critical-point refinement, the natural cover $\mathcal{D}$ and its topological frontier
$\partial \mathcal{C}$, `Lemma \ref{INTCAP}`, `Remark \ref{DNXD}`, `Lemma \ref{laweapelua}`,
`Lemma \ref{PARTIAL.FND}`, `Lemma \ref{CARDI.N}`, `c_n ≤ #(𝒟_g^n)`, and `Lemma \ref{CEPSILON}`
(`lapEntropy hab f ≤ pcEntropy f Set.univ`).

## Main declarations

- `Papers.arxiv_2404_10867.pcEntropy_eq_of_toFun_eq`,
  `Papers.arxiv_2404_10867.pcEntropy_critRefinement`:
  invariance of `pcEntropy f Set.univ` under pointwise-equal `PcMap`s and `f.critRefinement`
  (`main.tex:980`).
- `Papers.arxiv_2404_10867.PcMap.naturalCover`,
  `Papers.arxiv_2404_10867.coverFrontier`:
  the natural cover $\mathcal{D} = \{X_1, \ldots, X_N\}$ and topological frontier
  $\partial \mathcal{C}$ (`main.tex:982-986`).
- `Papers.arxiv_2404_10867.IsPiecewiseStrictMono.isOpen_and_ordConnected_preimage_inter`,
  `Papers.arxiv_2404_10867.IsPiecewiseStrictMono.intcap_connectedComponent`:
  `Lemma \ref{INTCAP}` (`main.tex:990-992`).
- `Papers.arxiv_2404_10867.coverFrontier_pcPreimage_naturalCover`:
  `Lemma \ref{laweapelua}` (`main.tex:1002-1004`).
- `Papers.arxiv_2404_10867.coverFrontier_pcDynCover_naturalCover`:
  `Lemma \ref{PARTIAL.FND}` (`main.tex:1027-1029`).
- `Papers.arxiv_2404_10867.subcoverMincard_pcDynCover_naturalCover`:
  `Lemma \ref{CARDI.N}` (`main.tex:1038-1040`).
- `Papers.arxiv_2404_10867.IsPiecewiseStrictMono.monotonePieceCount_le_ncard_naturalCover`:
  `c_n ≤ #(𝒟^n)` without the false converse equality on removable iterate discontinuities.
- `Papers.arxiv_2404_10867.IsPiecewiseStrictMono.pcCoverEntropy_naturalCover_le_pcEntropy`:
  `h_top(g, 𝒟) ≤ h_top(g)` (`\eqref{EDGARDO}`, `main.tex:1071`).
- `Papers.arxiv_2404_10867.lapEntropy_le_pcEntropy`:
  `Lemma \ref{CEPSILON}` (`main.tex:1048-1052`).

## Source correspondence

- `main.tex:980`: `pcEntropy_critRefinement`.
- `main.tex:982-986`: `PcMap.naturalCover`, `coverFrontier`, `coverFrontier_naturalCover`.
- `main.tex:990-999`: `intcap_connectedComponent`,
  `IsPiecewiseStrictMono.ordConnected_mem_pcDynCover_naturalCover`.
- `main.tex:1002-1035`:
  `coverFrontier_pcPreimage_naturalCover`, `coverFrontier_pcDynCover_naturalCover`.
- `main.tex:1038-1040`: `subcoverMincard_pcDynCover_naturalCover`.
- `main.tex:1046-1078` (`\label{CEPSILON}`, `\eqref{EDGARDO}`):
  `monotonePieceCount_le_ncard_naturalCover`, `pcCoverEntropy_naturalCover_le_pcEntropy`,
  `lapEntropy_le_pcEntropy`.

## Formalization Notes

In `main.tex:1046`, the prose claims $c_n = \#(\mathcal{D}^n)$ when $f$ is piecewise strictly
monotone without removable discontinuities; `PcMap.halfShift` satisfies $c_2 = 1 < 2 =
\#(\mathcal{D}^2)$. Both `Lemma \ref{CEPSILON}` (`lapEntropy_le_pcEntropy`) and `Theorem
\ref{HTOP.LEQ}` only require the valid bound $c_n \le \#(\mathcal{D}^n)$, proved here via
`exists_subdiv_of_pairwiseDisjoint_isOpen_ordConnected`. Also, the `main.tex:1071` limit
exchange $\sup_{\epsilon > 0} h_{\mathrm{top}}(f, \mathcal{C}_\epsilon) = h_{\mathrm{top}}(f,
\mathcal{D})$ is established cleanly via an $L$-block greedy anchor argument.
-/

public section

namespace Papers.arxiv_2404_10867

open Filter Function Set Topology
open scoped Topology

section CriticalRefinementEntropy

private lemma mem_pcDynCover_iff_of_pos' {α : Type*} {g : α → α} {Δ : Set α}
    {𝒞 : Set (Set α)} {m : ℕ} (hm : 1 ≤ m) {E : Set α} :
    E ∈ pcDynCover g Δ 𝒞 m ↔
      E.Nonempty ∧
        ∃ C : Fin m → Set α, (∀ j, C j ∈ 𝒞) ∧
          E = ⋂ j : Fin m, (g^[j.1]) ⁻¹' (C j \ Δ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [pcDynCover_succ_eq_pcBigJoin, mem_pcBigJoin_iff]
  constructor
  · rintro ⟨hne, B, hB, rfl⟩
    choose D hD hDeq using fun j ↦ (mem_pcPreimage_iff.mp (hB j)).2
    choose C hC hCeq using fun j ↦ (mem_pcSdiff_iff.mp (hD j)).2
    refine ⟨hne, C, hC, ?_⟩
    ext x
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_sdiff]
    refine forall_congr' fun j ↦ ?_
    rw [← hDeq j, ← hCeq j]
    rfl
  · rintro ⟨hne, C, hC, rfl⟩
    refine ⟨hne, fun j ↦ (g^[j.1]) ⁻¹' (C j \ Δ), fun j ↦ ?_, rfl⟩
    obtain ⟨x, hx⟩ := hne.mono (Set.iInter_subset _ j)
    exact mem_pcPreimage_iff.mpr ⟨⟨x, hx⟩, C j \ Δ,
      mem_pcSdiff_iff.mpr ⟨⟨g^[j.1] x, hx⟩, C j, hC j, rfl⟩, rfl⟩

private lemma relOpenCover_ball' {α : Type*} [MetricSpace α] [Nonempty α] {δ : ℝ} (hδ : 0 < δ) :
    IsRelOpenCover (Set.univ : Set α) Set.univ
      (Set.range (fun z : α ↦ Metric.ball z δ)) := by
  rw [isRelOpenCover_univ_iff, isPcCover_iff, isCollection_iff]
  refine ⟨⟨?_, ?_, fun x _ ↦ ?_⟩, ?_⟩
  · rintro ⟨z, hz⟩
    exact Set.notMem_empty z (hz ▸ Metric.mem_ball_self hδ)
  · exact ⟨Metric.ball (Classical.arbitrary α) δ, Classical.arbitrary α, rfl⟩
  · exact Set.mem_sUnion.mpr ⟨Metric.ball x δ, ⟨x, rfl⟩, Metric.mem_ball_self hδ⟩
  · rintro _ ⟨z, rfl⟩
    exact Metric.isOpen_ball

private lemma pcEntropy_le_of_toFun_eq {a b : ℝ} {hab : a < b} {f g : PcMap hab}
    (hfg : ∀ x : Set.Icc a b, g x = f x) :
    pcEntropy f Set.univ ≤ pcEntropy g Set.univ := by
  classical
  have hfun : (g : Set.Icc a b → Set.Icc a b) = f := funext hfg
  rw [pcEntropy_def, entropyOf_def]
  refine iSup₂_le fun 𝒰 h𝒰 ↦ ?_
  obtain ⟨δ, hδ, hleb⟩ := exists_lebesgue_number_relOpenCover isCompact_univ h𝒰
  have : Nonempty (Set.Icc a b) := ⟨PcMap.leftEnd (hab := hab)⟩
  let ℬ : Set (Set (Set.Icc a b)) := Set.range (fun z : Set.Icc a b ↦ Metric.ball z (δ / 3))
  have hℬ : IsRelOpenCover (Set.univ : Set (Set.Icc a b)) Set.univ ℬ :=
    relOpenCover_ball' (by positivity : 0 < δ / 3)
  have hfne : (Set.univ ∩ regularPointsOf f f.boundarySet).Nonempty := by
    simpa [f.regularPoints_eq] using f.nonempty_regularPoints
  have hfmap : MapsTo f (Set.univ ∩ regularPointsOf f f.boundarySet)
      (Set.univ ∩ regularPointsOf f f.boundarySet) := by
    simpa using mapsTo_regularPointsOf f f.boundarySet
  have hgne : (Set.univ ∩ regularPointsOf g g.boundarySet).Nonempty := by
    simpa [g.regularPoints_eq] using g.nonempty_regularPoints
  have hgmap : MapsTo g (Set.univ ∩ regularPointsOf g g.boundarySet)
      (Set.univ ∩ regularPointsOf g g.boundarySet) := by
    simpa using mapsTo_regularPointsOf g g.boundarySet
  have h𝒰fin : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet) 𝒰 < ⊤ :=
    (Dynamics.subcoverMincard_mono_subset Set.inter_subset_left 𝒰).trans_lt
      (h𝒰.subcoverMincard_lt_top isCompact_univ)
  have hℬfin : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf g g.boundarySet) ℬ < ⊤ :=
    (Dynamics.subcoverMincard_mono_subset Set.inter_subset_left ℬ).trans_lt
      (hℬ.subcoverMincard_lt_top isCompact_univ)
  have hcard_le : ∀ n : ℕ, 1 ≤ n →
      Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet)
          (pcDynCover f f.boundarySet 𝒰 n) ≤
        Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf g g.boundarySet)
          (pcDynCover g g.boundarySet ℬ n) := by
    intro n hn
    have hℬn : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf g g.boundarySet)
        (pcDynCover g g.boundarySet ℬ n) < ⊤ :=
      subcoverMincard_pcDynCover_lt_top_of_mapsTo (Δ := g.boundarySet)
        (mapsTo_univ g _) (hℬ.subcoverMincard_lt_top isCompact_univ) n
    obtain ⟨G, hGℬ, hGcov, hGcard⟩ := (Dynamics.subcoverMincard_finite_iff _ _).mp hℬn
    let G' : Finset (Set (Set.Icc a b)) := G.filter fun E ↦ E.Nonempty
    have hG'cov : Set.univ ∩ regularPointsOf g g.boundarySet ⊆ ⋃ E ∈ G', E := by
      intro x hx
      obtain ⟨E, hEG, hxE⟩ := Set.mem_iUnion₂.mp (hGcov hx)
      exact Set.mem_iUnion₂.mpr ⟨E, Finset.mem_filter.mpr ⟨hEG, ⟨x, hxE⟩⟩, hxE⟩
    have hlift : ∀ E : G', ∃ F ∈ Dynamics.dynSetCover f 𝒰 n,
        ∀ x ∈ f.regularPoints, x ∈ closure E.1 → x ∈ F := by
      rintro ⟨E, hEG'⟩
      have hEG : E ∈ G := (Finset.mem_filter.mp hEG').1
      rcases (mem_pcDynCover_iff_of_pos' hn).mp (hGℬ hEG) with ⟨_, B, hBℬ, rfl⟩
      choose z hz_eq using fun j : Fin n ↦ hBℬ j
      choose U hU𝒰 hUsub using fun j : Fin n ↦ hleb (z j) (Set.mem_univ _)
      refine ⟨⋂ j : Fin n, (f^[j.1]) ⁻¹' U j, ?_, fun x hxreg hxclo ↦ ?_⟩
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
        exact Dynamics.mem_dynSetCover_succ_iff.mpr ⟨U, hU𝒰, rfl⟩
      · refine Set.mem_iInter.mpr fun j ↦ ?_
        have hxnot : x ∉ f.iterBoundarySet j.1 := fun hbd ↦ by
          rcases f.mem_iterBoundarySet_iff.mp hbd with ⟨r, _, hrbd⟩
          exact f.mem_regularPoints_iff.mp hxreg r hrbd
        have hcont : ContinuousAt (f^[j.1]) x :=
          f.continuousAt_iterate_of_notMem_iterBoundarySet hxnot
        have hclo : f^[j.1] x ∈ Metric.closedBall (z j) (δ / 3) := by
          by_contra hnot
          have hnhds : (f^[j.1]) ⁻¹' (Metric.closedBall (z j) (δ / 3))ᶜ ∈ 𝓝 x :=
            hcont.preimage_mem_nhds (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot)
          obtain ⟨y, hy_not, hyE⟩ := mem_closure_iff_nhds.mp hxclo _ hnhds
          have hyj : g^[j.1] y ∈ B j := (Set.mem_iInter.mp hyE j).1
          rw [hfun, ← hz_eq j] at hyj
          exact hy_not (Metric.ball_subset_closedBall hyj)
        exact hUsub j (Metric.closedBall_subset_ball (by linarith) hclo)
    choose φ hφ𝒰 hφclo using hlift
    let H : Finset (Set (Set.Icc a b)) := G'.attach.image φ
    have hHU : (H : Set (Set (Set.Icc a b))) ⊆ Dynamics.dynSetCover f 𝒰 n := by
      intro F hF
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hF) with ⟨E, _, rfl⟩
      exact hφ𝒰 E
    have hclosed_union : IsClosed (⋃ E ∈ G', closure E) :=
      G'.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure
    have hreg_sub : g.regularPoints ⊆ ⋃ E ∈ G', closure E := fun x hx ↦ by
      have hx' : x ∈ Set.univ ∩ regularPointsOf g g.boundarySet :=
        ⟨Set.mem_univ x, g.regularPoints_eq ▸ hx⟩
      obtain ⟨E, hEG', hxE⟩ := Set.mem_iUnion₂.mp (hG'cov hx')
      exact Set.mem_iUnion₂.mpr ⟨E, hEG', subset_closure hxE⟩
    have huniv_sub : (Set.univ : Set (Set.Icc a b)) ⊆ ⋃ E ∈ G', closure E := by
      simpa only [g.dense_regularPoints.closure_eq] using
        hclosed_union.closure_subset_iff.mpr hreg_sub
    have hHcov : Set.univ ∩ regularPointsOf f f.boundarySet ⊆ ⋃ F ∈ H, F := by
      intro x ⟨hxU, hxreg⟩
      obtain ⟨E, hEG', hxclo⟩ := Set.mem_iUnion₂.mp (huniv_sub hxU)
      exact Set.mem_iUnion₂.mpr
        ⟨φ ⟨E, hEG'⟩, Finset.mem_image_of_mem φ (Finset.mem_attach G' ⟨E, hEG'⟩),
          hφclo ⟨E, hEG'⟩ x (f.regularPoints_eq ▸ hxreg) hxclo⟩
    rw [subcoverMincard_pcDynCover_eq_dynSetCover Set.inter_subset_right]
    refine (Dynamics.subcoverMincard_le_card hHU hHcov).trans ?_
    calc
      (H.card : ℕ∞) ≤ (G'.attach.card : ℕ∞) := WithTop.coe_le_coe.mpr Finset.card_image_le
      _ = (G'.card : ℕ∞) := by simp
      _ ≤ (G.card : ℕ∞) := WithTop.coe_le_coe.mpr (Finset.card_filter_le G _)
      _ = Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf g g.boundarySet)
            (pcDynCover g g.boundarySet ℬ n) := hGcard
  have hle_cov : coverEntropyOf f f.boundarySet Set.univ 𝒰 ≤
      coverEntropyOf g g.boundarySet Set.univ ℬ := by
    refine le_of_tendsto_of_tendsto (tendsto_coverEntropyOf hfne hfmap h𝒰fin)
      (tendsto_coverEntropyOf hgne hgmap hℬfin) (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    have hℬn : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf g g.boundarySet)
        (pcDynCover g g.boundarySet ℬ n) < ⊤ :=
      subcoverMincard_pcDynCover_lt_top_of_mapsTo (Δ := g.boundarySet)
        (mapsTo_univ g _) (hℬ.subcoverMincard_lt_top isCompact_univ) n
    have h𝒰n : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet)
        (pcDynCover f f.boundarySet 𝒰 n) < ⊤ := (hcard_le n hn).trans_lt hℬn
    have hpos : (0 : ℝ) < ((Dynamics.subcoverMincard
        (Set.univ ∩ regularPointsOf f f.boundarySet)
        (pcDynCover f f.boundarySet 𝒰 n)).toNat : ℝ) := by
      refine Nat.cast_pos.mpr (ENat.toNat_pos ?_ h𝒰n.ne)
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one (Dynamics.one_le_subcoverMincard_iff.mpr hfne))
    exact Real.log_le_log hpos (Nat.cast_le.mpr (ENat.toNat_le_toNat (hcard_le n hn) hℬn.ne))
  rw [pcEntropy_def]
  exact (EReal.coe_le_coe_iff.mpr hle_cov).trans
    (coe_coverEntropyOf_le_entropyOf g g.boundarySet Set.univ hℬ)

/-- Two `PcMap`s with the same underlying function have equal `pcEntropy` on `Set.univ`
(`main.tex:980`). -/
theorem pcEntropy_eq_of_toFun_eq {a b : ℝ} {hab : a < b} {f g : PcMap hab}
    (hfg : ∀ x : Set.Icc a b, g x = f x) :
    pcEntropy g Set.univ = pcEntropy f Set.univ :=
  le_antisymm (pcEntropy_le_of_toFun_eq fun x ↦ (hfg x).symm) (pcEntropy_le_of_toFun_eq hfg)

/-- Critical-point refinement preserves `pcEntropy` (`main.tex:980`). -/
@[simp]
theorem pcEntropy_critRefinement {a b : ℝ} {hab : a < b} (f : PcMap hab) :
    pcEntropy f.critRefinement Set.univ = pcEntropy f Set.univ :=
  pcEntropy_eq_of_toFun_eq f.critRefinement_apply

end CriticalRefinementEntropy

section NaturalCoverAndFrontier

/-- Natural cover `𝒟 := {X_1, ..., X_N}` of `f.boundarySetᶜ` (`main.tex:982`). -/
def PcMap.naturalCover {a b : ℝ} {hab : a < b} (f : PcMap hab) : Set (Set (Set.Icc a b)) :=
  Set.range f.pieces

/-- Definitional expansion of `PcMap.naturalCover`. -/
theorem PcMap.naturalCover_def {a b : ℝ} {hab : a < b} (f : PcMap hab) :
    f.naturalCover = Set.range f.pieces := by rfl

/-- Membership characterization for `PcMap.naturalCover`. -/
@[simp, grind =]
theorem PcMap.mem_naturalCover_iff {a b : ℝ} {hab : a < b} {f : PcMap hab}
    {C : Set (Set.Icc a b)} :
    C ∈ f.naturalCover ↔ ∃ i : Fin f.numPieces, f.pieces i = C := by rfl

/-- `f.naturalCover` is finite. -/
theorem PcMap.finite_naturalCover {a b : ℝ} {hab : a < b} (f : PcMap hab) :
    f.naturalCover.Finite :=
  Set.finite_range f.pieces

/-- Every element of `f.naturalCover` is open in `Set.Icc a b`. -/
theorem PcMap.isOpen_mem_naturalCover {a b : ℝ} {hab : a < b} {f : PcMap hab}
    {C : Set (Set.Icc a b)} (hC : C ∈ f.naturalCover) : IsOpen C := by
  rcases f.mem_naturalCover_iff.mp hC with ⟨i, rfl⟩
  exact f.isOpen_piece i

/-- Every element of `f.naturalCover` is non-empty. -/
theorem PcMap.nonempty_mem_naturalCover {a b : ℝ} {hab : a < b} {f : PcMap hab}
    {C : Set (Set.Icc a b)} (hC : C ∈ f.naturalCover) : C.Nonempty := by
  rcases f.mem_naturalCover_iff.mp hC with ⟨i, rfl⟩
  exact f.nonempty_piece i

/-- `f.naturalCover` is a cover of `f.boundarySetᶜ` (`main.tex:982`). -/
theorem PcMap.isPcCover_naturalCover {a b : ℝ} {hab : a < b} (f : PcMap hab) :
    IsPcCover f.boundarySetᶜ f.naturalCover := by
  rw [isPcCover_iff, isCollection_iff]
  refine ⟨?_, ?_, fun x hx ↦ ?_⟩
  · rintro ⟨i, hi⟩
    obtain ⟨y, hy⟩ := f.nonempty_piece i
    rw [hi] at hy
    exact hy
  · refine ⟨f.pieces ⟨0, f.one_le_numPieces⟩, ⟨⟨0, f.one_le_numPieces⟩, rfl⟩⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (f.mem_iUnion_pieces_iff.mpr hx)
    exact Set.mem_sUnion.mpr ⟨f.pieces i, ⟨i, rfl⟩, hi⟩

/-- `sUnion f.naturalCover = f.boundarySetᶜ`. -/
@[simp]
theorem PcMap.sUnion_naturalCover {a b : ℝ} {hab : a < b} (f : PcMap hab) :
    ⋃₀ f.naturalCover = f.boundarySetᶜ := by
  rw [PcMap.naturalCover_def, Set.sUnion_range, f.boundarySet_compl]

/-- Stripping `f.boundarySet` leaves `f.naturalCover` unchanged (`main.tex:982`). -/
@[simp]
theorem PcMap.pcSdiff_naturalCover_boundarySet {a b : ℝ} {hab : a < b} (f : PcMap hab) :
    pcSdiff f.naturalCover f.boundarySet = f.naturalCover := by
  ext C
  simp only [mem_pcSdiff_iff, PcMap.mem_naturalCover_iff]
  constructor
  · rintro ⟨_, C₀, ⟨i, rfl⟩, rfl⟩
    refine ⟨i, ?_⟩
    ext x
    simp only [Set.mem_sdiff]
    exact ⟨fun hxi ↦ ⟨hxi, fun hbd ↦
      (f.mem_iUnion_pieces_iff.mp (Set.mem_iUnion.mpr ⟨i, hxi⟩)) hbd⟩, fun h ↦ h.1⟩
  · rintro ⟨i, rfl⟩
    refine ⟨f.nonempty_piece i, f.pieces i, ⟨i, rfl⟩, ?_⟩
    ext x
    simp only [Set.mem_sdiff]
    exact ⟨fun h ↦ h.1, fun hxi ↦ ⟨hxi, fun hbd ↦
      (f.mem_iUnion_pieces_iff.mp (Set.mem_iUnion.mpr ⟨i, hxi⟩)) hbd⟩⟩

/-- Topological boundary `∂𝒞 := frontier (⋃₀ 𝒞)` of a collection `𝒞` (`main.tex:986`). -/
def coverFrontier {α : Type*} [TopologicalSpace α] (𝒞 : Set (Set α)) : Set α :=
  frontier (⋃₀ 𝒞)

/-- Definitional expansion of `coverFrontier`. -/
theorem coverFrontier_def {α : Type*} [TopologicalSpace α] (𝒞 : Set (Set α)) :
    coverFrontier 𝒞 = frontier (⋃₀ 𝒞) := by rfl

/-- `∂𝒟 = Δ_f` (`main.tex:986`). -/
@[simp]
theorem coverFrontier_naturalCover {a b : ℝ} {hab : a < b} (f : PcMap hab) :
    coverFrontier f.naturalCover = f.boundarySet := by
  rw [coverFrontier_def, f.sUnion_naturalCover, frontier]
  have hsub : f.regularPoints ⊆ f.boundarySetᶜ := fun x hx hbd ↦
    f.mem_regularPoints_iff.mp hx 0 hbd
  have hclo : closure (f.boundarySetᶜ) = Set.univ := by
    refine Set.Subset.antisymm (Set.subset_univ _) ?_
    simpa only [f.dense_regularPoints.closure_eq] using closure_mono hsub
  have hint : interior (f.boundarySetᶜ) = f.boundarySetᶜ :=
    f.finite_boundarySet.isClosed.isOpen_compl.interior_eq
  rw [hclo, hint]
  ext x
  simp

/-- Every `E ∈ 𝒟^n` (`n ≥ 1`) is of the form `⋂ j : Fin n, (f^[j.1])⁻¹' f.pieces (p j)`. -/
theorem mem_pcDynCover_naturalCover_iff {a b : ℝ} {hab : a < b} (f : PcMap hab) {n : ℕ}
    (hn : 1 ≤ n) {E : Set (Set.Icc a b)} :
    E ∈ pcDynCover f f.boundarySet f.naturalCover n ↔
      E.Nonempty ∧ ∃ p : Fin n → Fin f.numPieces,
        E = ⋂ j : Fin n, (f^[j.1]) ⁻¹' f.pieces (p j) := by
  rw [mem_pcDynCover_iff_of_pos' hn]
  constructor
  · rintro ⟨hne, C, hC, rfl⟩
    choose p hp using fun j ↦ f.mem_naturalCover_iff.mp (hC j)
    refine ⟨hne, p, ?_⟩
    ext x
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_sdiff]
    refine forall_congr' fun j ↦ ?_
    rw [← hp j]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hbd ↦
      (f.mem_iUnion_pieces_iff.mp (Set.mem_iUnion.mpr ⟨p j, h⟩)) hbd⟩⟩
  · rintro ⟨hne, p, rfl⟩
    refine ⟨hne, fun j ↦ f.pieces (p j), fun j ↦ ⟨p j, rfl⟩, ?_⟩
    ext x
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_sdiff]
    refine forall_congr' fun j ↦ ?_
    exact ⟨fun h ↦ ⟨h, fun hbd ↦
      (f.mem_iUnion_pieces_iff.mp (Set.mem_iUnion.mpr ⟨p j, h⟩)) hbd⟩, fun h ↦ h.1⟩

/-- `pcDynCover f f.boundarySet f.naturalCover n` is finite for every `n : ℕ`. -/
theorem finite_pcDynCover_naturalCover {a b : ℝ} {hab : a < b} (f : PcMap hab) (n : ℕ) :
    (pcDynCover f f.boundarySet f.naturalCover n).Finite := by
  cases n with
  | zero =>
    rw [pcDynCover_zero, sdiffEmpty_def]
    exact (Set.finite_singleton Set.univ).subset Set.sdiff_subset
  | succ m =>
    let φ : (Fin (m + 1) → Fin f.numPieces) → Set (Set.Icc a b) :=
      fun p ↦ ⋂ j : Fin (m + 1), (f^[j.1]) ⁻¹' f.pieces (p j)
    refine (Set.finite_range φ).subset fun E hE ↦ ?_
    obtain ⟨_, p, rfl⟩ := (mem_pcDynCover_naturalCover_iff f (Nat.succ_pos m)).mp hE
    exact ⟨p, rfl⟩

/-- `⋃₀ (𝒟^n) = (Δ^n)ᶜ` for every `n ≥ 1`. -/
theorem sUnion_pcDynCover_naturalCover {a b : ℝ} {hab : a < b} (f : PcMap hab) {n : ℕ}
    (hn : 1 ≤ n) :
    ⋃₀ pcDynCover f f.boundarySet f.naturalCover n = (f.iterBoundarySet n)ᶜ := by
  ext x
  simp only [Set.mem_sUnion, Set.mem_compl_iff, f.mem_iterBoundarySet_iff, not_exists, not_and]
  constructor
  · rintro ⟨E, hE, hxE⟩ j hj hbd
    obtain ⟨_, p, rfl⟩ := (mem_pcDynCover_naturalCover_iff f hn).mp hE
    have hxj := Set.mem_iInter.mp hxE ⟨j, hj⟩
    exact (f.mem_iUnion_pieces_iff.mp (Set.mem_iUnion.mpr ⟨p ⟨j, hj⟩, hxj⟩)) hbd
  · intro hx
    have hpiece : ∀ j : Fin n, ∃ i : Fin f.numPieces, f^[j.1] x ∈ f.pieces i := fun j ↦
      Set.mem_iUnion.mp (f.mem_iUnion_pieces_iff.mpr (hx j.1 j.isLt))
    choose p hp using hpiece
    let E := ⋂ j : Fin n, (f^[j.1]) ⁻¹' f.pieces (p j)
    have hxE : x ∈ E := Set.mem_iInter.mpr hp
    exact ⟨E, (mem_pcDynCover_naturalCover_iff f hn).mpr ⟨⟨x, hxE⟩, p, rfl⟩, hxE⟩

/-- Distinct elements of `𝒟^n` (`n ≥ 1`) are pairwise disjoint (`Remark \ref{DNXD}`). -/
theorem pairwiseDisjoint_pcDynCover_naturalCover {a b : ℝ} {hab : a < b} (f : PcMap hab)
    {n : ℕ} (hn : 1 ≤ n) :
    (pcDynCover f f.boundarySet f.naturalCover n).PairwiseDisjoint _root_.id := by
  intro E hE F hF hEF
  obtain ⟨_, p, rfl⟩ := (mem_pcDynCover_naturalCover_iff f hn).mp hE
  obtain ⟨_, q, rfl⟩ := (mem_pcDynCover_naturalCover_iff f hn).mp hF
  refine Set.disjoint_left.mpr fun x hxE hxF ↦ hEF ?_
  have hpq : p = q := funext fun j ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (f.pairwise_disjoint hne)
      (Set.mem_iInter.mp hxE j) (Set.mem_iInter.mp hxF j)
  subst hpq
  rfl

/-- Every element of `𝒟^n` (`n ≥ 1`) is open in `Set.Icc a b` (`Remark \ref{DNXD}`). -/
theorem isOpen_mem_pcDynCover_naturalCover {a b : ℝ} {hab : a < b} (f : PcMap hab)
    {n : ℕ} (hn : 1 ≤ n) {E : Set (Set.Icc a b)}
    (hE : E ∈ pcDynCover f f.boundarySet f.naturalCover n) : IsOpen E := by
  obtain ⟨_, p, rfl⟩ := (mem_pcDynCover_naturalCover_iff f hn).mp hE
  rw [isOpen_iff_mem_nhds]
  intro x hx
  refine Filter.iInter_mem.mpr fun j ↦ ?_
  have hx_not : x ∉ f.iterBoundarySet j.1 := fun hbd ↦ by
    rcases f.mem_iterBoundarySet_iff.mp hbd with ⟨r, hr, hrbd⟩
    have hxr := Set.mem_iInter.mp hx ⟨r, hr.trans j.isLt⟩
    exact (f.mem_iUnion_pieces_iff.mp (Set.mem_iUnion.mpr ⟨p ⟨r, hr.trans j.isLt⟩, hxr⟩)) hrbd
  exact (f.continuousAt_iterate_of_notMem_iterBoundarySet hx_not).preimage_mem_nhds
    ((f.isOpen_piece (p j)).mem_nhds (Set.mem_iInter.mp hx j))

/-- Every element of `𝒟^n` (`n ≥ 1`) meets `f.regularPoints` (`main.tex:1038`). -/
theorem nonempty_inter_regularPoints_mem_pcDynCover_naturalCover {a b : ℝ} {hab : a < b}
    (f : PcMap hab) {n : ℕ} (hn : 1 ≤ n) {E : Set (Set.Icc a b)}
    (hE : E ∈ pcDynCover f f.boundarySet f.naturalCover n) :
    (E ∩ f.regularPoints).Nonempty := by
  obtain ⟨hne, _, _⟩ := (mem_pcDynCover_naturalCover_iff f hn).mp hE
  exact f.dense_regularPoints.inter_open_nonempty E
    (isOpen_mem_pcDynCover_naturalCover f hn hE) hne

end NaturalCoverAndFrontier

section IntcapAndFrontiers

private lemma isPreconnected_of_ordConnected {a b : ℝ} {V : Set (Set.Icc a b)}
    (hV : V.OrdConnected) : IsPreconnected V := by
  rcases V.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact isPreconnected_empty
  have hIcc : ∀ {u v : Set.Icc a b}, u ≤ v → IsPreconnected (Set.Icc u v) := fun {u v} huv ↦ by
    have hab : a ≤ b := u.2.1.trans u.2.2
    let φ : ℝ → Set.Icc a b := fun t ↦ ⟨min b (max a t),
      ⟨le_min hab (le_max_left _ _), min_le_left _ _⟩⟩
    have hφcont : Continuous φ :=
      (continuous_const.min (continuous_const.max continuous_id)).subtype_mk _
    have himg : φ '' Set.Icc (u : ℝ) v = Set.Icc u v := by
      ext z
      simp only [Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨t, ⟨hut, htv⟩, rfl⟩
        have hmin : min b (max a t) = t := by
          rw [max_eq_right (u.2.1.trans hut), min_eq_right (htv.trans v.2.2)]
        exact ⟨Subtype.coe_le_coe.mp (by dsimp [φ]; rw [hmin]; exact hut),
          Subtype.coe_le_coe.mp (by dsimp [φ]; rw [hmin]; exact htv)⟩
      · rintro ⟨hxz, hzy⟩
        refine ⟨(z : ℝ), ⟨Subtype.coe_le_coe.mpr hxz, Subtype.coe_le_coe.mpr hzy⟩,
          Subtype.ext ?_⟩
        dsimp [φ]
        rw [max_eq_right z.2.1, min_eq_right z.2.2]
    rw [← himg]
    exact isPreconnected_Icc.image φ hφcont.continuousOn
  have hV_eq : V = ⋃ y : V, Set.Icc (min x₀ y.1) (max x₀ y.1) := by
    refine Set.Subset.antisymm (fun y hy ↦ Set.mem_iUnion.mpr
      ⟨⟨y, hy⟩, min_le_right _ _, le_max_right _ _⟩) (Set.iUnion_subset fun y ↦ ?_)
    rcases le_total x₀ y.1 with hxy | hyx
    · rw [min_eq_left hxy, max_eq_right hxy]
      exact hV.out hx₀ y.2
    · rw [min_eq_right hyx, max_eq_left hyx]
      exact hV.out y.2 hx₀
  rw [hV_eq]
  exact isPreconnected_iUnion
    ⟨x₀, Set.mem_iInter.mpr fun _ ↦ ⟨min_le_left _ _, le_max_left _ _⟩⟩
    fun _ ↦ hIcc (min_le_max)

/-- On any order-connected set `V ⊆ (f.iterBoundarySet k)ᶜ`, each iterate `f^[k]` of a
piecewise strictly monotone `PcMap` is continuous and either strictly monotone or strictly
antitone (`main.tex:989`). -/
theorem IsPiecewiseStrictMono.iterate_strictMonoOn_or_strictAntiOn_of_ordConnected
    {a b : ℝ} {hab : a < b} {f : PcMap hab} (hf : IsPiecewiseStrictMono f)
    {k : ℕ} {V : Set (Set.Icc a b)} (hVord : V.OrdConnected)
    (hVsub : V ⊆ (f.iterBoundarySet k)ᶜ) :
    ContinuousOn (f^[k]) V ∧ (StrictMonoOn (f^[k]) V ∨ StrictAntiOn (f^[k]) V) := by
  have hcont : ContinuousOn (f^[k]) V :=
    f.continuousOn_iterate_of_disjoint_iterBoundarySet
      (Set.subset_compl_iff_disjoint_right.mp hVsub)
  refine ⟨hcont, ?_⟩
  rcases V.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact Or.inl (fun _ h ↦ h.elim)
  induction k with
  | zero => exact Or.inl (fun _ _ _ _ h ↦ h)
  | succ k ih =>
    have hVsub_k : V ⊆ (f.iterBoundarySet k)ᶜ := fun x hx hbd ↦
      hVsub hx (f.iterBoundarySet_mono (Nat.le_succ k) hbd)
    have hcont_k : ContinuousOn (f^[k]) V :=
      f.continuousOn_iterate_of_disjoint_iterBoundarySet
        (Set.subset_compl_iff_disjoint_right.mp hVsub_k)
    have hmono_k := ih hVsub_k hcont_k
    have hk_not : ∀ z ∈ V, f^[k] z ∉ f.boundarySet := fun z hz hbd ↦
      hVsub hz (f.iterBoundarySet_succ k ▸ Or.inr hbd)
    have hcov : V ⊆ ⋃ i : Fin f.numPieces, (f^[k]) ⁻¹' f.pieces i := fun z hz ↦ by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (f.mem_iUnion_pieces_iff.mpr (hk_not z hz))
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcov hx₀)
    have hsub_i0 : V ⊆ (f^[k]) ⁻¹' f.pieces i₀ := by
      have hpre : IsPreconnected (f^[k] '' V) :=
        (isPreconnected_of_ordConnected hVord).image (f^[k]) hcont_k
      let W : Set (Set.Icc a b) := ⋃ j : {j : Fin f.numPieces // j ≠ i₀}, f.pieces j.1
      have hWo : IsOpen W := isOpen_iUnion fun j ↦ f.isOpen_piece j.1
      intro z hz
      by_contra hznot
      obtain ⟨j, hzj⟩ := Set.mem_iUnion.mp (hcov hz)
      have hji : j ≠ i₀ := fun h ↦ hznot (h ▸ hzj)
      have hsubVW : f^[k] '' V ⊆ f.pieces i₀ ∪ W := by
        rintro _ ⟨w, hw, rfl⟩
        obtain ⟨m, hwm⟩ := Set.mem_iUnion.mp (hcov hw)
        by_cases hmi : m = i₀
        · exact Or.inl (hmi ▸ hwm)
        · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hmi⟩, hwm⟩)
      obtain ⟨_, _, hwU, hwW⟩ := hpre (f.pieces i₀) W (f.isOpen_piece i₀) hWo hsubVW
        ⟨f^[k] x₀, ⟨x₀, hx₀, rfl⟩, hi₀⟩
        ⟨f^[k] z, ⟨z, hz, rfl⟩, Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hzj⟩⟩
      obtain ⟨m, hwm⟩ := Set.mem_iUnion.mp hwW
      exact Set.disjoint_left.mp (f.pairwise_disjoint m.2.symm) hwU hwm
    have hf_mono := (isPiecewiseStrictMono_iff.mp hf) i₀
    rcases hmono_k with hk_m | hk_a <;> rcases hf_mono with hf_m | hf_a
    · exact Or.inl fun x hx y hy hxy ↦ by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hf_m (hsub_i0 hx) (hsub_i0 hy) (hk_m hx hy hxy)
    · exact Or.inr fun x hx y hy hxy ↦ by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hf_a (hsub_i0 hx) (hsub_i0 hy) (hk_m hx hy hxy)
    · exact Or.inr fun x hx y hy hxy ↦ by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hf_m (hsub_i0 hy) (hsub_i0 hx) (hk_a hx hy hxy)
    · exact Or.inl fun x hx y hy hxy ↦ by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hf_a (hsub_i0 hy) (hsub_i0 hx) (hk_a hx hy hxy)

/-- `Lemma \ref{INTCAP}` (`main.tex:990-992`) in interval-open/order-connected form: if `f` is
piecewise strictly monotone, `U` is open and order-connected, `V ⊆ (f.iterBoundarySet n)ᶜ` is
open and order-connected, and `k ≤ n`, then `(f^[k]) ⁻¹' U ∩ V` is open and order-connected. -/
theorem IsPiecewiseStrictMono.isOpen_and_ordConnected_preimage_inter
    {a b : ℝ} {hab : a < b} {f : PcMap hab} (hf : IsPiecewiseStrictMono f)
    {n k : ℕ} (hkn : k ≤ n) {U V : Set (Set.Icc a b)}
    (hUo : IsOpen U) (hUord : U.OrdConnected)
    (hVo : IsOpen V) (hVord : V.OrdConnected) (hVsub : V ⊆ (f.iterBoundarySet n)ᶜ) :
    IsOpen ((f^[k]) ⁻¹' U ∩ V) ∧ ((f^[k]) ⁻¹' U ∩ V).OrdConnected := by
  have hVk : V ⊆ (f.iterBoundarySet k)ᶜ := fun x hx hbd ↦
    hVsub hx (f.iterBoundarySet_mono hkn hbd)
  obtain ⟨hcont, hmono⟩ := hf.iterate_strictMonoOn_or_strictAntiOn_of_ordConnected hVord hVk
  refine ⟨?_, ⟨fun x hx y hy z hz ↦ ?_⟩⟩
  · rw [isOpen_iff_mem_nhds]
    intro x ⟨hxU, hxV⟩
    have hxnot : x ∉ f.iterBoundarySet k := hVk hxV
    exact Filter.inter_mem
      ((f.continuousAt_iterate_of_notMem_iterBoundarySet hxnot).preimage_mem_nhds
        (hUo.mem_nhds hxU)) (hVo.mem_nhds hxV)
  · have hzV : z ∈ V := hVord.out hx.2 hy.2 hz
    refine ⟨?_, hzV⟩
    rcases hmono with hm | ha
    · exact hUord.out hx.1 hy.1 ⟨hm.monotoneOn hx.2 hzV hz.1, hm.monotoneOn hzV hy.2 hz.2⟩
    · exact hUord.out hy.1 hx.1 ⟨ha.antitoneOn hzV hy.2 hz.2, ha.antitoneOn hx.2 hzV hz.1⟩

private lemma isOpen_and_ordConnected_connectedComponentIn {a b : ℝ} {hab : a < b}
    (f : PcMap hab) (n : ℕ) {x₀ : Set.Icc a b} (_hx₀ : x₀ ∉ f.iterBoundarySet n) :
    let V := connectedComponentIn (f.iterBoundarySet n)ᶜ x₀
    IsOpen V ∧ V.OrdConnected ∧ V ⊆ (f.iterBoundarySet n)ᶜ := by
  intro V
  have hc_open : IsOpen (f.iterBoundarySet n)ᶜ := (f.isClosed_iterBoundarySet n).isOpen_compl
  have hVsub : V ⊆ (f.iterBoundarySet n)ᶜ := connectedComponentIn_subset _ _
  have hVopen : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    rcases Metric.isOpen_iff.mp hc_open x (hVsub hx) with ⟨ε, hε, hball⟩
    have hball_ord : (Metric.ball x ε).OrdConnected := ⟨fun u hu v hv w hw ↦ by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hu hv ⊢
      have huv1 := abs_lt.mp hu
      have huv2 := abs_lt.mp hv
      have hw1 : (u : ℝ) ≤ w := Subtype.coe_le_coe.mpr hw.1
      have hw2 : (w : ℝ) ≤ v := Subtype.coe_le_coe.mpr hw.2
      exact abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    have hball_pre : IsPreconnected (Metric.ball x ε) := isPreconnected_of_ordConnected hball_ord
    have hsub_V : Metric.ball x ε ⊆ V := fun y hy ↦ by
      have hconn_y : y ∈ connectedComponentIn (f.iterBoundarySet n)ᶜ x :=
        hball_pre.subset_connectedComponentIn (Metric.mem_ball_self hε) hball hy
      have hV_eq : V = connectedComponentIn (f.iterBoundarySet n)ᶜ x :=
        connectedComponentIn_eq hx
      rwa [hV_eq]
    exact Filter.mem_of_superset (Metric.ball_mem_nhds x hε) hsub_V
  have hVord : V.OrdConnected := ⟨fun u hu v hv w hw ↦ by
    have huv : u ≤ v := hw.1.trans hw.2
    have hIcc_ord : (Set.Icc u v).OrdConnected := Set.ordConnected_Icc
    have hIcc_sub : Set.Icc u v ⊆ (f.iterBoundarySet n)ᶜ := by
      have hc_pre : IsPreconnected V := isPreconnected_connectedComponentIn
      intro z hz hbd
      let L : Set (Set.Icc a b) := {t | t < z}
      let R : Set (Set.Icc a b) := {t | z < t}
      have hV_sub_LR : V ⊆ L ∪ R := fun t ht ↦
        lt_or_gt_of_ne (a := t) (b := z) fun heq ↦ hVsub ht (heq ▸ hbd)
      obtain ⟨t, _, htL, htR⟩ := hc_pre L R (isOpen_Iio) (isOpen_Ioi) hV_sub_LR
        ⟨u, hu, lt_of_le_of_ne hz.1 fun h ↦ hVsub hu (by rw [h]; exact hbd)⟩
        ⟨v, hv, lt_of_le_of_ne hz.2 fun h ↦ hVsub hv (by rw [← h]; exact hbd)⟩
      exact lt_asymm (show t < z from htL) (show z < t from htR)
    have hconn_w : w ∈ connectedComponentIn (f.iterBoundarySet n)ᶜ u :=
      (isPreconnected_of_ordConnected hIcc_ord).subset_connectedComponentIn
        (Set.left_mem_Icc.mpr huv) hIcc_sub hw
    have hV_eq : V = connectedComponentIn (f.iterBoundarySet n)ᶜ u :=
      connectedComponentIn_eq hu
    rwa [hV_eq]⟩
  exact ⟨hVopen, hVord, hVsub⟩

/-- `Lemma \ref{INTCAP}` (`main.tex:990-992`) for connected components of `X \ Δ^n`: for `n ≥ 1`,
`k ≤ n`, an open order-connected interval `U`, and a connected component `V` of `(Δ^n)ᶜ`,
`(f^[k])⁻¹' U ∩ V` is either empty or a non-empty open order-connected interval. -/
theorem IsPiecewiseStrictMono.intcap_connectedComponent {a b : ℝ} {hab : a < b}
    {f : PcMap hab} (hf : IsPiecewiseStrictMono f) {n k : ℕ} (hkn : k ≤ n)
    {U : Set (Set.Icc a b)} (hUo : IsOpen U) (hUord : U.OrdConnected)
    {x₀ : Set.Icc a b} (hx₀ : x₀ ∉ f.iterBoundarySet n) :
    let V := connectedComponentIn (f.iterBoundarySet n)ᶜ x₀
    (f^[k]) ⁻¹' U ∩ V = ∅ ∨
      (IsOpen ((f^[k]) ⁻¹' U ∩ V) ∧ ((f^[k]) ⁻¹' U ∩ V).OrdConnected ∧
        ((f^[k]) ⁻¹' U ∩ V).Nonempty) := by
  intro V
  obtain ⟨hVo, hVord, hVsub⟩ := isOpen_and_ordConnected_connectedComponentIn f n hx₀
  obtain ⟨hO, hOrd⟩ := hf.isOpen_and_ordConnected_preimage_inter hkn hUo hUord hVo hVord hVsub
  rcases ((f^[k]) ⁻¹' U ∩ V).eq_empty_or_nonempty with hemp | hne
  · exact Or.inl hemp
  · exact Or.inr ⟨hO, hOrd, hne⟩

/-- `Remark \ref{DNXD}` (`main.tex:998-999`): for a piecewise strictly monotone `PcMap` `f` and
`n ≥ 1`, every `E ∈ 𝒟^n` is order-connected (an open interval) and coincides with the connected
component of `x` in `X \ Δ^n`. -/
theorem IsPiecewiseStrictMono.ordConnected_mem_pcDynCover_naturalCover {a b : ℝ} {hab : a < b}
    {f : PcMap hab} (hf : IsPiecewiseStrictMono f) {n : ℕ} (hn : 1 ≤ n)
    {E : Set (Set.Icc a b)} (hE : E ∈ pcDynCover f f.boundarySet f.naturalCover n) :
    E.OrdConnected := by
  obtain ⟨_, p, rfl⟩ := (mem_pcDynCover_naturalCover_iff f hn).mp hE
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hpref : ∀ (r : ℕ) (hr : r ≤ m),
      (⋂ j : Fin (r + 1), (f^[j.1]) ⁻¹' f.pieces (p ⟨j.1, by omega⟩)).OrdConnected := by
    intro r hr
    induction r with
    | zero =>
      have heq : (⋂ j : Fin 1, (f^[j.1]) ⁻¹' f.pieces (p ⟨j.1, by omega⟩)) =
          f.pieces (p ⟨0, by omega⟩) := by
        ext x; simp
      rw [heq]
      exact f.ordConnected_piece _
    | succ r ih =>
      let prev := ⋂ j : Fin (r + 1), (f^[j.1]) ⁻¹' f.pieces (p ⟨j.1, by omega⟩)
      have hprev_ord : prev.OrdConnected := ih (Nat.le_of_lt hr)
      have hprev_sub : prev ⊆ (f.iterBoundarySet (r + 1))ᶜ := fun x hx hbd ↦ by
        rcases f.mem_iterBoundarySet_iff.mp hbd with ⟨j, hj, hjbd⟩
        have hxj := Set.mem_iInter.mp hx ⟨j, hj⟩
        exact (f.mem_iUnion_pieces_iff.mp (Set.mem_iUnion.mpr ⟨_, hxj⟩)) hjbd
      have hmono := (hf.iterate_strictMonoOn_or_strictAntiOn_of_ordConnected hprev_ord hprev_sub).2
      have hstep_eq : (⋂ j : Fin (r + 2), (f^[j.1]) ⁻¹' f.pieces (p ⟨j.1, by omega⟩)) =
          (f^[r + 1]) ⁻¹' f.pieces (p ⟨r + 1, by omega⟩) ∩ prev := by
        ext x
        simp only [prev, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
        constructor
        · intro h
          refine ⟨h ⟨r + 1, Nat.lt_succ_self _⟩, fun j ↦ ?_⟩
          simpa using h ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩
        · rintro ⟨h1, h2⟩ ⟨j, hj⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | rfl
          · exact h2 ⟨j, hjlt⟩
          · exact h1
      rw [hstep_eq]
      refine ⟨fun x hx y hy z hz ↦ ?_⟩
      have hz_prev : z ∈ prev := hprev_ord.out hx.2 hy.2 hz
      refine ⟨?_, hz_prev⟩
      rcases hmono with hm | ha
      · exact (f.ordConnected_piece _).out hx.1 hy.1
          ⟨hm.monotoneOn hx.2 hz_prev hz.1, hm.monotoneOn hz_prev hy.2 hz.2⟩
      · exact (f.ordConnected_piece _).out hy.1 hx.1
          ⟨ha.antitoneOn hz_prev hy.2 hz.2, ha.antitoneOn hx.2 hz_prev hz.1⟩
  simpa using hpref m le_rfl

/-- `Lemma \ref{laweapelua}` (`main.tex:1002-1004`): for every `PcMap` `f` and `n : ℕ`,
`f^{-n}(Δ) ⊆ ∂(f^{-n}(𝒟)) ⊆ Δ^{n+1}`. -/
theorem coverFrontier_pcPreimage_naturalCover {a b : ℝ} {hab : a < b} (f : PcMap hab) (n : ℕ) :
    (f^[n]) ⁻¹' f.boundarySet ⊆ coverFrontier (pcPreimage f n f.naturalCover) ∧
      coverFrontier (pcPreimage f n f.naturalCover) ⊆ f.iterBoundarySet (n + 1) := by
  have hsU : ⋃₀ pcPreimage f n f.naturalCover = ((f^[n]) ⁻¹' f.boundarySet)ᶜ := by
    ext x
    simp only [Set.mem_sUnion, mem_pcPreimage_iff, PcMap.mem_naturalCover_iff,
      Set.mem_compl_iff, Set.mem_preimage]
    constructor
    · rintro ⟨E, ⟨_, C, ⟨i, rfl⟩, rfl⟩, hxE⟩ hbd
      exact (f.mem_iUnion_pieces_iff.mp (Set.mem_iUnion.mpr ⟨i, hxE⟩)) hbd
    · intro hnot
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (f.mem_iUnion_pieces_iff.mpr hnot)
      exact ⟨(f^[n]) ⁻¹' f.pieces i, ⟨⟨x, hi⟩, f.pieces i, ⟨i, rfl⟩, rfl⟩, hi⟩
  have hclo : closure (⋃₀ pcPreimage f n f.naturalCover) = Set.univ := by
    rw [hsU]
    have hsub : f.regularPoints ⊆ ((f^[n]) ⁻¹' f.boundarySet)ᶜ := fun x hx hbd ↦
      f.mem_regularPoints_iff.mp hx n hbd
    refine Set.Subset.antisymm (Set.subset_univ _) ?_
    simpa only [f.dense_regularPoints.closure_eq] using closure_mono hsub
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [coverFrontier_def, frontier, hclo]
    refine ⟨Set.mem_univ y, fun hint ↦ ?_⟩
    have hyU : y ∈ ⋃₀ pcPreimage f n f.naturalCover := interior_subset hint
    rw [hsU] at hyU
    exact hyU hy
  · by_contra hnot
    have hopen : IsOpen (f.iterBoundarySet (n + 1))ᶜ :=
      (f.isClosed_iterBoundarySet (n + 1)).isOpen_compl
    have hsub : (f.iterBoundarySet (n + 1))ᶜ ⊆ ⋃₀ pcPreimage f n f.naturalCover := by
      rw [hsU]
      exact fun z hz hbd ↦ hz (f.iterBoundarySet_succ n ▸ Or.inr hbd)
    have hint : y ∈ interior (⋃₀ pcPreimage f n f.naturalCover) :=
      (hopen.subset_interior_iff.mpr hsub) hnot
    exact hy.2 hint

/-- `Lemma \ref{PARTIAL.FND}` (`main.tex:1027-1029`): for every `PcMap` `f` and `n ≥ 1`,
`∂(𝒟^n) = Δ^n`. -/
theorem coverFrontier_pcDynCover_naturalCover {a b : ℝ} {hab : a < b} (f : PcMap hab)
    {n : ℕ} (hn : 1 ≤ n) :
    coverFrontier (pcDynCover f f.boundarySet f.naturalCover n) = f.iterBoundarySet n := by
  rw [coverFrontier_def, sUnion_pcDynCover_naturalCover f hn, frontier]
  have hsub : f.regularPoints ⊆ (f.iterBoundarySet n)ᶜ := fun x hx hbd ↦ by
    rcases f.mem_iterBoundarySet_iff.mp hbd with ⟨j, _, h⟩
    exact f.mem_regularPoints_iff.mp hx j h
  have hclo : closure (f.iterBoundarySet n)ᶜ = Set.univ := by
    refine Set.Subset.antisymm (Set.subset_univ _) ?_
    simpa only [f.dense_regularPoints.closure_eq] using closure_mono hsub
  have hint : interior (f.iterBoundarySet n)ᶜ = (f.iterBoundarySet n)ᶜ :=
    (f.isClosed_iterBoundarySet n).isOpen_compl.interior_eq
  rw [hclo, hint]
  ext x
  simp

end IntcapAndFrontiers

section CardinalityAndLowerBound

/-- `Lemma \ref{CARDI.N}` (`main.tex:1038-1040`): for every `PcMap` `f` and `n ≥ 1`,
`ℵ_{X̃}(𝒟^n) = #(𝒟^n)` (and `1 ≤ #(𝒟^n)`). -/
theorem subcoverMincard_pcDynCover_naturalCover {a b : ℝ} {hab : a < b} (f : PcMap hab)
    {n : ℕ} (hn : 1 ≤ n) :
    Dynamics.subcoverMincard (Set.univ ∩ f.regularPoints)
        (pcDynCover f f.boundarySet f.naturalCover n) =
      ((pcDynCover f f.boundarySet f.naturalCover n).ncard : ℕ∞) ∧
      1 ≤ (pcDynCover f f.boundarySet f.naturalCover n).ncard := by
  classical
  let 𝒟n := pcDynCover f f.boundarySet f.naturalCover n
  have hfin : 𝒟n.Finite := finite_pcDynCover_naturalCover f n
  let 𝒰 : Finset (Set (Set.Icc a b)) := hfin.toFinset
  have h𝒰_sub : (𝒰 : Set (Set (Set.Icc a b))) ⊆ 𝒟n := fun E hE ↦
    hfin.mem_toFinset.mp (Finset.mem_coe.mp hE)
  have h𝒰_cov : Set.univ ∩ f.regularPoints ⊆ ⋃ E ∈ 𝒰, E := by
    intro x ⟨_, hxreg⟩
    have hx_compl : x ∈ (f.iterBoundarySet n)ᶜ := fun hbd ↦ by
      rcases f.mem_iterBoundarySet_iff.mp hbd with ⟨j, _, h⟩
      exact f.mem_regularPoints_iff.mp hxreg j h
    rw [← sUnion_pcDynCover_naturalCover f hn] at hx_compl
    obtain ⟨E, hE, hxE⟩ := Set.mem_sUnion.mp hx_compl
    exact Set.mem_iUnion₂.mpr ⟨E, hfin.mem_toFinset.mpr hE, hxE⟩
  have hle : Dynamics.subcoverMincard (Set.univ ∩ f.regularPoints) 𝒟n ≤ (𝒟n.ncard : ℕ∞) := by
    rw [Set.ncard_eq_toFinset_card 𝒟n hfin]
    exact Dynamics.subcoverMincard_le_card h𝒰_sub h𝒰_cov
  have hlt : Dynamics.subcoverMincard (Set.univ ∩ f.regularPoints) 𝒟n < ⊤ :=
    hle.trans_lt (WithTop.coe_lt_top _)
  obtain ⟨G, hGsub, hGcov, hGcard⟩ := (Dynamics.subcoverMincard_finite_iff _ _).mp hlt
  have h𝒰G : 𝒰 ⊆ G := by
    intro E hE𝒰
    have hE := hfin.mem_toFinset.mp hE𝒰
    obtain ⟨x, hxE, hxreg⟩ := nonempty_inter_regularPoints_mem_pcDynCover_naturalCover f hn hE
    obtain ⟨F, hFG, hxF⟩ := Set.mem_iUnion₂.mp (hGcov ⟨Set.mem_univ x, hxreg⟩)
    have hEF : E = F := by
      by_contra hne
      exact Set.disjoint_left.mp
        (pairwiseDisjoint_pcDynCover_naturalCover f hn hE (hGsub hFG) hne) hxE hxF
    rwa [hEF]
  have hge : (𝒟n.ncard : ℕ∞) ≤ Dynamics.subcoverMincard (Set.univ ∩ f.regularPoints) 𝒟n := by
    rw [← hGcard, Set.ncard_eq_toFinset_card 𝒟n hfin]
    exact WithTop.coe_le_coe.mpr (Finset.card_le_card h𝒰G)
  have hpos : 1 ≤ 𝒟n.ncard := by
    obtain ⟨x, hx⟩ := f.nonempty_regularPoints
    obtain ⟨E, hEG, _⟩ := Set.mem_iUnion₂.mp (hGcov ⟨Set.mem_univ x, hx⟩)
    rw [Set.ncard_eq_toFinset_card 𝒟n hfin]
    exact Finset.card_pos.mpr ⟨E, hfin.mem_toFinset.mpr (hGsub hEG)⟩
  exact ⟨le_antisymm hle hge, hpos⟩

/-- For a piecewise strictly monotone `PcMap` `f` and `n ≥ 1`,
`monotonePieceCount hab (f^[n]) ≤ (pcDynCover f f.boundarySet f.naturalCover n).ncard`.
This captures the valid inequality underlying `main.tex:1046` without the false equality on
removable iterate discontinuities (`PcMap.halfShift` has `c_2 = 1 < 2 = #(𝒟^2)`). -/
theorem IsPiecewiseStrictMono.monotonePieceCount_le_ncard_naturalCover
    {a b : ℝ} {hab : a < b} {f : PcMap hab} (hf : IsPiecewiseStrictMono f)
    {n : ℕ} (hn : 1 ≤ n) :
    monotonePieceCount hab (f^[n]) ≤
      (pcDynCover f f.boundarySet f.naturalCover n).ncard := by
  classical
  let 𝒟n := pcDynCover f f.boundarySet f.naturalCover n
  have hfin : 𝒟n.Finite := finite_pcDynCover_naturalCover f n
  let 𝒰 : Finset (Set (Set.Icc a b)) := hfin.toFinset
  have h𝒰ne : 𝒰.Nonempty := by
    obtain ⟨x, hxreg⟩ := f.nonempty_regularPoints
    have hx_compl : x ∈ (f.iterBoundarySet n)ᶜ := fun hbd ↦ by
      rcases f.mem_iterBoundarySet_iff.mp hbd with ⟨j, _, h⟩
      exact f.mem_regularPoints_iff.mp hxreg j h
    rw [← sUnion_pcDynCover_naturalCover f hn] at hx_compl
    obtain ⟨E, hE, _⟩ := Set.mem_sUnion.mp hx_compl
    exact ⟨E, hfin.mem_toFinset.mpr hE⟩
  have h𝒰open : ∀ U ∈ 𝒰, IsOpen U := fun U hU ↦
    isOpen_mem_pcDynCover_naturalCover f hn (hfin.mem_toFinset.mp hU)
  have h𝒰nonempty : ∀ U ∈ 𝒰, U.Nonempty := fun U hU ↦
    ((mem_pcDynCover_naturalCover_iff f hn).mp (hfin.mem_toFinset.mp hU)).1
  have h𝒰ord : ∀ U ∈ 𝒰, U.OrdConnected := fun U hU ↦
    hf.ordConnected_mem_pcDynCover_naturalCover hn (hfin.mem_toFinset.mp hU)
  have h𝒰disj : (𝒰 : Set (Set (Set.Icc a b))).PairwiseDisjoint _root_.id := fun U hU V hV hUV ↦
    pairwiseDisjoint_pcDynCover_naturalCover f hn
      (hfin.mem_toFinset.mp (Finset.mem_coe.mp hU))
      (hfin.mem_toFinset.mp (Finset.mem_coe.mp hV)) hUV
  have h𝒰cov : (⋃ U ∈ 𝒰, closure U) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    have hsub : f.regularPoints ⊆ ⋃ U ∈ 𝒰, U := fun y hy ↦ by
      have hy_compl : y ∈ (f.iterBoundarySet n)ᶜ := fun hbd ↦ by
        rcases f.mem_iterBoundarySet_iff.mp hbd with ⟨j, _, h⟩
        exact f.mem_regularPoints_iff.mp hy j h
      rw [← sUnion_pcDynCover_naturalCover f hn] at hy_compl
      obtain ⟨U, hU, hyU⟩ := Set.mem_sUnion.mp hy_compl
      exact Set.mem_iUnion₂.mpr ⟨U, hfin.mem_toFinset.mpr hU, hyU⟩
    have hclosed : IsClosed (⋃ U ∈ 𝒰, closure U) :=
      𝒰.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure
    have hcl_sub : f.regularPoints ⊆ ⋃ U ∈ 𝒰, closure U := fun y hy ↦ by
      obtain ⟨U, hU, hyU⟩ := Set.mem_iUnion₂.mp (hsub hy)
      exact Set.mem_iUnion₂.mpr ⟨U, hU, subset_closure hyU⟩
    have hxclo : x ∈ closure f.regularPoints := by
      rw [f.dense_regularPoints.closure_eq]; exact Set.mem_univ x
    exact hclosed.closure_subset_iff.mpr hcl_sub hxclo
  obtain ⟨M, s, e, hMeq, hM, hs, hesub⟩ :=
    exists_subdiv_of_pairwiseDisjoint_isOpen_ordConnected h𝒰ne h𝒰open h𝒰nonempty h𝒰ord h𝒰disj h𝒰cov
  have hdisj_bd : ∀ i : Fin M,
      Disjoint (f.critRefinement.iterBoundarySet n) (Set.Ioo (s i.castSucc) (s i.succ)) := by
    intro i
    refine Set.disjoint_left.mpr fun x hx_bd hx_Ioo ↦ ?_
    have hxU : x ∈ (e i).1 := hesub i hx_Ioo
    have he_mem : (e i).1 ∈ 𝒟n := hfin.mem_toFinset.mp (e i).2
    have hU_compl : (e i).1 ⊆ (f.iterBoundarySet n)ᶜ := by
      rw [← sUnion_pcDynCover_naturalCover f hn]
      exact Set.subset_sUnion_of_mem he_mem
    have hcrit_eq : f.critRefinement.iterBoundarySet n = f.iterBoundarySet n := by
      ext y
      simp only [PcMap.mem_iterBoundarySet_iff]
      refine exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
      rw [funext f.critRefinement_apply, f.boundarySet_critRefinement, hf.critSet_eq_empty,
        Set.union_empty]
    rw [hcrit_eq] at hx_bd
    exact hU_compl hxU hx_bd
  obtain ⟨part, hpart, hcard⟩ :=
    isMonotonePartition_subdiv_of_disjoint_iterBoundarySet f hM hs hdisj_bd
  calc
    monotonePieceCount hab (f^[n]) ≤ part.card :=
      monotonePieceCount_le_of_isMonotonePartition (mem_monotonePartitions_iff.mp hpart)
    _ = 𝒟n.ncard := by rw [hcard, hMeq, Set.ncard_eq_toFinset_card 𝒟n hfin]

private lemma exists_naturalCover_block_data {a b : ℝ} {hab : a < b} {g : PcMap hab}
    (_hg : IsPiecewiseStrictMono g) {L : ℕ} (_hL : 1 ≤ L) :
    ∃ (ε : ℝ) (pieceOf : Set.Icc a b → Bool → Fin L → Fin g.numPieces),
      0 < ε ∧
      ∀ y ∈ g.boundarySet, ∀ t ∈ Metric.ball y ε, ∀ m : Fin L,
        (t < y → g^[m.1] t ∈ g.pieces (pieceOf y false m)) ∧
        (y < t → g^[m.1] t ∈ g.pieces (pieceOf y true m)) := by
  classical
  have hbd_sub : ∀ y ∈ g.boundarySet,
      PcMap.leftEnd (hab := hab) < y ∧ y < PcMap.rightEnd (hab := hab) := fun y hy ↦
    ⟨lt_of_le_of_ne (PcMap.leftEnd_le y) fun h ↦ g.leftEnd_notMem_boundarySet (h ▸ hy),
     lt_of_le_of_ne (PcMap.le_rightEnd y) fun h ↦ g.rightEnd_notMem_boundarySet (h.symm ▸ hy)⟩
  have hdisj_exist : ∀ y : Set.Icc a b,
      ∃ δ : ℝ, 0 < δ ∧
        (y ∈ g.boundarySet →
          Disjoint (g.iterBoundarySet L) (Set.Ioo ⟨min b (max a ((y : ℝ) - δ)),
            ⟨le_min hab.le (le_max_left _ _), min_le_left _ _⟩⟩ y) ∧
          Disjoint (g.iterBoundarySet L) (Set.Ioo y ⟨max a (min b ((y : ℝ) + δ)),
            ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩⟩) ∧
          a < (y : ℝ) - δ ∧ (y : ℝ) + δ < b) := by
    intro y
    by_cases hy : y ∈ g.boundarySet
    · obtain ⟨hay, hyb⟩ := hbd_sub y hy
      have hfinL : (g.iterBoundarySet L).Finite := g.finite_iterBoundarySet L
      let B_lt : Finset (Set.Icc a b) := hfinL.toFinset.filter fun z ↦ z < y
      let u : Set.Icc a b := if h : B_lt.Nonempty then B_lt.max' h else PcMap.leftEnd (hab := hab)
      have huy : u < y := by
        dsimp only [u]
        split_ifs with h
        · exact (Finset.mem_filter.mp (B_lt.max'_mem h)).2
        · exact hay
      have hdisjL : Disjoint (g.iterBoundarySet L) (Set.Ioo u y) := by
        refine Set.disjoint_left.mpr fun z hz ⟨huz, hzy⟩ ↦ ?_
        have hzB : z ∈ B_lt := Finset.mem_filter.mpr ⟨hfinL.mem_toFinset.mpr hz, hzy⟩
        dsimp only [u] at huz
        split_ifs at huz with h
        · exact absurd (B_lt.le_max' z hzB) huz.not_ge
        · exact h ⟨z, hzB⟩
      let B_gt : Finset (Set.Icc a b) := hfinL.toFinset.filter fun z ↦ y < z
      let v : Set.Icc a b := if h : B_gt.Nonempty then B_gt.min' h else PcMap.rightEnd (hab := hab)
      have hyv : y < v := by
        dsimp only [v]
        split_ifs with h
        · exact (Finset.mem_filter.mp (B_gt.min'_mem h)).2
        · exact hyb
      have hdisjR : Disjoint (g.iterBoundarySet L) (Set.Ioo y v) := by
        refine Set.disjoint_left.mpr fun z hz ⟨hyz, hzv⟩ ↦ ?_
        have hzB : z ∈ B_gt := Finset.mem_filter.mpr ⟨hfinL.mem_toFinset.mpr hz, hyz⟩
        dsimp only [v] at hzv
        split_ifs at hzv with h
        · exact absurd (B_gt.min'_le z hzB) hzv.not_ge
        · exact h ⟨z, hzB⟩
      let δ : ℝ := min (((y : ℝ) - u) / 2) (((v : ℝ) - y) / 2)
      have hδ_pos : 0 < δ := lt_min
        (half_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr huy)))
        (half_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr hyv)))
      have hu_le : (u : ℝ) < (y : ℝ) - δ := by
        have h1 : δ ≤ ((y : ℝ) - u) / 2 := min_le_left _ _
        have h2 : (u : ℝ) < y := Subtype.coe_lt_coe.mpr huy
        linarith
      have hv_ge : (y : ℝ) + δ < (v : ℝ) := by
        have h1 : δ ≤ ((v : ℝ) - y) / 2 := min_le_right _ _
        have h2 : (y : ℝ) < v := Subtype.coe_lt_coe.mpr hyv
        linarith
      have ha_lt : a < (y : ℝ) - δ := (u.2.1).trans_lt hu_le
      have hb_gt : (y : ℝ) + δ < b := hv_ge.trans_le v.2.2
      refine ⟨δ, hδ_pos, fun _ ↦ ⟨?_, ?_, ha_lt, hb_gt⟩⟩
      · refine hdisjL.mono_right (Set.Ioo_subset_Ioo_left ?_)
        exact Subtype.coe_le_coe.mp (le_min u.2.2 (le_max_of_le_right hu_le.le))
      · refine hdisjR.mono_right (Set.Ioo_subset_Ioo_right ?_)
        exact Subtype.coe_le_coe.mp (max_le v.2.1 (min_le_of_right_le hv_ge.le))
    · exact ⟨1, one_pos, fun h ↦ absurd h hy⟩
  choose δ₀ hδ₀ hδ₀_spec using hdisj_exist
  let Δfin : Finset (Set.Icc a b) := g.finite_boundarySet.toFinset
  by_cases hΔ : Δfin.Nonempty
  · let ε : ℝ := Δfin.inf' hΔ δ₀
    have hε : 0 < ε := (Finset.lt_inf'_iff hΔ).mpr fun y _ ↦ hδ₀ y
    have hε_le : ∀ y ∈ g.boundarySet, ε ≤ δ₀ y := fun y hy ↦
      Finset.inf'_le δ₀ (g.finite_boundarySet.mem_toFinset.mpr hy)
    have hside : ∀ (y : Set.Icc a b) (σ : Bool) (m : Fin L), ∃ i : Fin g.numPieces,
        y ∈ g.boundarySet →
        ∀ t ∈ Metric.ball y ε, (σ = false → t < y → g^[m.1] t ∈ g.pieces i) ∧
          (σ = true → y < t → g^[m.1] t ∈ g.pieces i) := by
      intro y σ m
      by_cases hy : y ∈ g.boundarySet
      · obtain ⟨hdisjL, hdisjR, ha_lt, hb_gt⟩ := hδ₀_spec y hy
        obtain ⟨hay, hyb⟩ := hbd_sub y hy
        have hε_le_y := hε_le y hy
        let u₀ : Set.Icc a b := ⟨min b (max a ((y : ℝ) - δ₀ y)),
          ⟨le_min hab.le (le_max_left _ _), min_le_left _ _⟩⟩
        let v₀ : Set.Icc a b := ⟨max a (min b ((y : ℝ) + δ₀ y)),
          ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩⟩
        have hu0_val : (u₀ : ℝ) = (y : ℝ) - δ₀ y := by
          change min b (max a ((y : ℝ) - δ₀ y)) = (y : ℝ) - δ₀ y
          rw [max_eq_right ha_lt.le, min_eq_right (by linarith [y.2.2, hδ₀ y])]
        have hv0_val : (v₀ : ℝ) = (y : ℝ) + δ₀ y := by
          change max a (min b ((y : ℝ) + δ₀ y)) = (y : ℝ) + δ₀ y
          rw [min_eq_right hb_gt.le, max_eq_right (by linarith [y.2.1, hδ₀ y])]
        have huy : u₀ < y := Subtype.coe_lt_coe.mp (by rw [hu0_val]; linarith [hδ₀ y])
        have hyv : y < v₀ := Subtype.coe_lt_coe.mp (by rw [hv0_val]; linarith [hδ₀ y])
        cases σ
        · have hsubL : Set.Ioo u₀ y ⊆ (g.iterBoundarySet L)ᶜ :=
            Set.subset_compl_iff_disjoint_left.mpr hdisjL
          have hsubL_m : Set.Ioo u₀ y ⊆ (g.iterBoundarySet m.1)ᶜ := fun z hz hbd ↦
            hsubL hz (g.iterBoundarySet_mono m.isLt.le hbd)
          have hcont_m := g.continuousOn_iterate_of_disjoint_iterBoundarySet
            (Set.subset_compl_iff_disjoint_right.mp hsubL_m)
          let mid : Set.Icc a b := ⟨((u₀ : ℝ) + y) / 2,
            ⟨by linarith [u₀.2.1, y.2.1], by linarith [u₀.2.2, y.2.2]⟩⟩
          have hmid : mid ∈ Set.Ioo u₀ y :=
            ⟨Subtype.coe_lt_coe.mp (by dsimp [mid]; linarith [Subtype.coe_lt_coe.mpr huy]),
             Subtype.coe_lt_coe.mp (by dsimp [mid]; linarith [Subtype.coe_lt_coe.mpr huy])⟩
          have hcov : Set.Ioo u₀ y ⊆ ⋃ i : Fin g.numPieces, (g^[m.1]) ⁻¹' g.pieces i :=
            fun z hz ↦ by
              have hnot : g^[m.1] z ∉ g.boundarySet := fun hbd ↦
                hsubL hz (g.mem_iterBoundarySet_iff.mpr ⟨m.1, m.isLt, hbd⟩)
              obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (g.mem_iUnion_pieces_iff.mpr hnot)
              exact Set.mem_iUnion.mpr ⟨i, hi⟩
          obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcov hmid)
          refine ⟨i₀, fun _ t ht ↦ ⟨fun _ hty ↦ ?_, fun h ↦ Bool.noConfusion h⟩⟩
          have htIoo : t ∈ Set.Ioo u₀ y := by
            refine ⟨Subtype.coe_lt_coe.mp ?_, hty⟩
            rw [hu0_val]
            rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at ht
            linarith [(abs_lt.mp ht).1]
          by_contra htnot
          obtain ⟨j, htj⟩ := Set.mem_iUnion.mp (hcov htIoo)
          have hji : j ≠ i₀ := fun h ↦ htnot (h ▸ htj)
          let W : Set (Set.Icc a b) := ⋃ k : {k : Fin g.numPieces // k ≠ i₀}, g.pieces k.1
          have hsubVW : g^[m.1] '' Set.Ioo u₀ y ⊆ g.pieces i₀ ∪ W := by
            rintro _ ⟨w, hw, rfl⟩
            obtain ⟨k, hwk⟩ := Set.mem_iUnion.mp (hcov hw)
            by_cases hki : k = i₀
            · exact Or.inl (hki ▸ hwk)
            · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨k, hki⟩, hwk⟩)
          have hpre : IsPreconnected (g^[m.1] '' Set.Ioo u₀ y) :=
            (isPreconnected_of_ordConnected Set.ordConnected_Ioo).image (g^[m.1]) hcont_m
          obtain ⟨_, _, hwU, hwW⟩ := hpre (g.pieces i₀) W (g.isOpen_piece i₀)
            (isOpen_iUnion fun k ↦ g.isOpen_piece k.1) hsubVW
            ⟨g^[m.1] mid, ⟨mid, hmid, rfl⟩, hi₀⟩
            ⟨g^[m.1] t, ⟨t, htIoo, rfl⟩, Set.mem_iUnion.mpr ⟨⟨j, hji⟩, htj⟩⟩
          obtain ⟨k, hwk⟩ := Set.mem_iUnion.mp hwW
          exact Set.disjoint_left.mp (g.pairwise_disjoint k.2.symm) hwU hwk
        · have hsubR : Set.Ioo y v₀ ⊆ (g.iterBoundarySet L)ᶜ :=
            Set.subset_compl_iff_disjoint_left.mpr hdisjR
          have hsubR_m : Set.Ioo y v₀ ⊆ (g.iterBoundarySet m.1)ᶜ := fun z hz hbd ↦
            hsubR hz (g.iterBoundarySet_mono m.isLt.le hbd)
          have hcont_m := g.continuousOn_iterate_of_disjoint_iterBoundarySet
            (Set.subset_compl_iff_disjoint_right.mp hsubR_m)
          let mid : Set.Icc a b := ⟨((y : ℝ) + v₀) / 2,
            ⟨by linarith [y.2.1, v₀.2.1], by linarith [y.2.2, v₀.2.2]⟩⟩
          have hmid : mid ∈ Set.Ioo y v₀ :=
            ⟨Subtype.coe_lt_coe.mp (by dsimp [mid]; linarith [Subtype.coe_lt_coe.mpr hyv]),
             Subtype.coe_lt_coe.mp (by dsimp [mid]; linarith [Subtype.coe_lt_coe.mpr hyv])⟩
          have hcov : Set.Ioo y v₀ ⊆ ⋃ i : Fin g.numPieces, (g^[m.1]) ⁻¹' g.pieces i :=
            fun z hz ↦ by
              have hnot : g^[m.1] z ∉ g.boundarySet := fun hbd ↦
                hsubR hz (g.mem_iterBoundarySet_iff.mpr ⟨m.1, m.isLt, hbd⟩)
              obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (g.mem_iUnion_pieces_iff.mpr hnot)
              exact Set.mem_iUnion.mpr ⟨i, hi⟩
          obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcov hmid)
          refine ⟨i₀, fun _ t ht ↦ ⟨fun h ↦ Bool.noConfusion h, fun _ hyt ↦ ?_⟩⟩
          have htIoo : t ∈ Set.Ioo y v₀ := by
            refine ⟨hyt, Subtype.coe_lt_coe.mp ?_⟩
            rw [hv0_val]
            rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at ht
            linarith [(abs_lt.mp ht).2]
          by_contra htnot
          obtain ⟨j, htj⟩ := Set.mem_iUnion.mp (hcov htIoo)
          have hji : j ≠ i₀ := fun h ↦ htnot (h ▸ htj)
          let W : Set (Set.Icc a b) := ⋃ k : {k : Fin g.numPieces // k ≠ i₀}, g.pieces k.1
          have hsubVW : g^[m.1] '' Set.Ioo y v₀ ⊆ g.pieces i₀ ∪ W := by
            rintro _ ⟨w, hw, rfl⟩
            obtain ⟨k, hwk⟩ := Set.mem_iUnion.mp (hcov hw)
            by_cases hki : k = i₀
            · exact Or.inl (hki ▸ hwk)
            · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨k, hki⟩, hwk⟩)
          have hpre : IsPreconnected (g^[m.1] '' Set.Ioo y v₀) :=
            (isPreconnected_of_ordConnected Set.ordConnected_Ioo).image (g^[m.1]) hcont_m
          obtain ⟨_, _, hwU, hwW⟩ := hpre (g.pieces i₀) W (g.isOpen_piece i₀)
            (isOpen_iUnion fun k ↦ g.isOpen_piece k.1) hsubVW
            ⟨g^[m.1] mid, ⟨mid, hmid, rfl⟩, hi₀⟩
            ⟨g^[m.1] t, ⟨t, htIoo, rfl⟩, Set.mem_iUnion.mpr ⟨⟨j, hji⟩, htj⟩⟩
          obtain ⟨k, hwk⟩ := Set.mem_iUnion.mp hwW
          exact Set.disjoint_left.mp (g.pairwise_disjoint k.2.symm) hwU hwk
      · exact ⟨⟨0, g.one_le_numPieces⟩, fun h ↦ absurd h hy⟩
    choose pieceOf hpieceOf using hside
    exact ⟨ε, pieceOf, hε, fun y hy t ht m ↦ hpieceOf y false m hy t ht |>.1 rfl |> fun h1 ↦
      ⟨h1, hpieceOf y true m hy t ht |>.2 rfl⟩⟩
  · refine ⟨1, fun _ _ _ ↦ ⟨0, g.one_le_numPieces⟩, one_pos, fun y hy ↦ ?_⟩
    exact absurd ⟨y, g.finite_boundarySet.mem_toFinset.mpr hy⟩ hΔ

private def greedyAnchorsNat (n L : ℕ) (hL : 1 ≤ L) (isBad : ℕ → Bool) (start : ℕ) : Finset ℕ :=
  if h : start < n then
    if isBad start then insert start (greedyAnchorsNat n L hL isBad (start + L))
    else greedyAnchorsNat n L hL isBad (start + 1)
  else ∅
termination_by n - start

private lemma greedyAnchorsNat_mem {n L : ℕ} (hL : 1 ≤ L) (isBad : ℕ → Bool) (start r : ℕ)
    (hr : r ∈ greedyAnchorsNat n L hL isBad start) : start ≤ r ∧ r < n ∧ isBad r = true := by
  fun_induction greedyAnchorsNat n L hL isBad start with
  | case1 start h hbad ih =>
    rcases Finset.mem_insert.mp hr with rfl | hmem
    · exact ⟨le_rfl, h, hbad⟩
    · obtain ⟨h1, h2, h3⟩ := ih hmem
      exact ⟨(Nat.le_add_right start L).trans h1, h2, h3⟩
  | case2 start h hbad ih =>
    obtain ⟨h1, h2, h3⟩ := ih hr
    exact ⟨(Nat.le_succ start).trans h1, h2, h3⟩
  | case3 start h => simp at hr

private lemma greedyAnchorsNat_cover {n L : ℕ} (hL : 1 ≤ L) (isBad : ℕ → Bool) (start r : ℕ)
    (hsr : start ≤ r) (hrn : r < n) (hr : isBad r = true) :
    ∃ a ∈ greedyAnchorsNat n L hL isBad start, a ≤ r ∧ r < a + L := by
  fun_induction greedyAnchorsNat n L hL isBad start with
  | case1 start h hbad ih =>
    by_cases hlt : r < start + L
    · exact ⟨start, Finset.mem_insert_self _ _, hsr, hlt⟩
    · obtain ⟨a, ha, har, hra⟩ := ih (Nat.le_of_not_lt hlt)
      exact ⟨a, Finset.mem_insert_of_mem ha, har, hra⟩
  | case2 start h hbad ih =>
    have hne : start ≠ r := fun heq ↦ hbad (heq ▸ hr)
    exact ih (Nat.succ_le_of_lt (lt_of_le_of_ne hsr hne))
  | case3 start h => exact absurd (hsr.trans_lt hrn) h

private lemma greedyAnchorsNat_card_le {n L : ℕ} (hL : 1 ≤ L) (isBad : ℕ → Bool) (start : ℕ) :
    (greedyAnchorsNat n L hL isBad start).card * L ≤ (n - start) + (L - 1) := by
  fun_induction greedyAnchorsNat n L hL isBad start with
  | case1 start h hbad ih =>
    by_cases hle : n ≤ start + L
    · have hempty : greedyAnchorsNat n L hL isBad (start + L) = ∅ := by
        rw [greedyAnchorsNat]; simp [Nat.not_lt.mpr hle]
      rw [hempty]
      simp only [Finset.card_insert_of_notMem (Finset.notMem_empty _), Finset.card_empty,
        zero_add, one_mul]
      omega
    · calc
        (insert start (greedyAnchorsNat n L hL isBad (start + L))).card * L
            ≤ ((greedyAnchorsNat n L hL isBad (start + L)).card + 1) * L :=
              Nat.mul_le_mul_right L (Finset.card_insert_le _ _)
        _ = (greedyAnchorsNat n L hL isBad (start + L)).card * L + L := Nat.succ_mul _ _
        _ ≤ ((n - (start + L)) + (L - 1)) + L := Nat.add_le_add_right ih L
        _ = (n - start) + (L - 1) := by omega
  | case2 start h hbad ih => exact ih.trans (by omega)
  | case3 start h => simp

private lemma greedyAnchorsNat_card_le_div_succ {n L : ℕ} (hL : 1 ≤ L) (isBad : ℕ → Bool) :
    (greedyAnchorsNat n L hL isBad 0).card ≤ n / L + 1 := by
  have h1 := @greedyAnchorsNat_card_le n L hL isBad 0
  simp only [Nat.sub_zero] at h1
  have hlt_n : n + (L - 1) < L * (n / L) + 2 * L := by
    have hmod := Nat.div_add_mod n L
    have hlt_mod := Nat.mod_lt n hL
    omega
  have hmul : (greedyAnchorsNat n L hL isBad 0).card * L < (n / L + 2) * L := by
    calc
      (greedyAnchorsNat n L hL isBad 0).card * L ≤ n + (L - 1) := h1
      _ < L * (n / L) + 2 * L := hlt_n
      _ = (n / L + 2) * L := by ring
  exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hmul)

private lemma relOpenCover_naturalCover_union_balls {a b : ℝ} {hab : a < b} (g : PcMap hab)
    {ε : ℝ} (hε : 0 < ε) :
    IsRelOpenCover Set.univ Set.univ
      (g.naturalCover ∪ {Metric.ball y ε | y ∈ g.boundarySet}) := by
  have hnat := isPcCover_iff.mp g.isPcCover_naturalCover
  rw [isRelOpenCover_univ_iff, isPcCover_iff, isCollection_iff]
  refine ⟨⟨?_, ?_, fun x _ ↦ ?_⟩, ?_⟩
  · rintro (h0 | ⟨y, _, hy0⟩)
    · exact (isCollection_iff.mp hnat.1) h0
    · have hy : y ∈ Metric.ball y ε := Metric.mem_ball_self hε
      rw [hy0] at hy
      exact hy
  · obtain ⟨C, hC⟩ := hnat.2.1
    exact ⟨C, Or.inl hC⟩
  · by_cases hx : x ∈ g.boundarySet
    · exact Set.mem_sUnion.mpr ⟨Metric.ball x ε, Or.inr ⟨x, hx, rfl⟩, Metric.mem_ball_self hε⟩
    · obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.mp (hnat.2.2 hx)
      exact Set.mem_sUnion.mpr ⟨C, Or.inl hC, hxC⟩
  · rintro E (hE | ⟨y, _, rfl⟩)
    · exact g.isOpen_mem_naturalCover hE
    · exact Metric.isOpen_ball

private lemma subcoverMincard_naturalCover_block_le {a b : ℝ} {hab : a < b} (g : PcMap hab)
    {L n : ℕ} (hL : 1 ≤ L) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {pieceOf : Set.Icc a b → Bool → Fin L → Fin g.numPieces}
    (hblk : ∀ y ∈ g.boundarySet, ∀ t ∈ Metric.ball y ε, ∀ m : Fin L,
      (t < y → g^[m.1] t ∈ g.pieces (pieceOf y false m)) ∧
      (y < t → g^[m.1] t ∈ g.pieces (pieceOf y true m))) :
    Dynamics.subcoverMincard (Set.univ ∩ g.regularPoints)
        (pcDynCover g g.boundarySet g.naturalCover n) ≤
      Dynamics.subcoverMincard (Set.univ ∩ g.regularPoints)
        (pcDynCover g g.boundarySet
          (g.naturalCover ∪ {Metric.ball y ε | y ∈ g.boundarySet}) n) *
        ((2 ^ (n / L + 1) : ℕ) : ℕ∞) := by
  classical
  let 𝒞ε := g.naturalCover ∪ {Metric.ball y ε | y ∈ g.boundarySet}
  have h𝒞ε := relOpenCover_naturalCover_union_balls g hε
  have hlt : Dynamics.subcoverMincard (Set.univ ∩ g.regularPoints)
      (pcDynCover g g.boundarySet 𝒞ε n) < ⊤ := by
    have h := subcoverMincard_pcDynCover_lt_top_of_mapsTo (Δ := g.boundarySet)
      (mapsTo_univ g _) (h𝒞ε.subcoverMincard_lt_top isCompact_univ) n
    rwa [← g.regularPoints_eq] at h
  obtain ⟨G, hG𝒞ε, hGcov, hGcard⟩ := (Dynamics.subcoverMincard_finite_iff _ _).mp hlt
  have hE : ∀ E : G, ∃ ℋ : Finset (Set (Set.Icc a b)),
      (ℋ : Set (Set (Set.Icc a b))) ⊆ pcDynCover g g.boundarySet g.naturalCover n ∧
      E.1 ∩ g.regularPoints ⊆ ⋃ F ∈ ℋ, F ∧
      ℋ.card ≤ 2 ^ (n / L + 1) := by
    rintro ⟨E, hEG⟩
    obtain ⟨_, B, hB, rfl⟩ := (mem_pcDynCover_iff_of_pos' hn).mp (hG𝒞ε hEG)
    let isBad : ℕ → Bool := fun r ↦
      if hr : r < n then decide (B ⟨r, hr⟩ ∉ g.naturalCover) else false
    let anchorOf : ℕ → Set.Icc a b := fun r ↦
      if hr : r < n then
        if hbad : B ⟨r, hr⟩ ∉ g.naturalCover then
          Classical.choose ((hB ⟨r, hr⟩).resolve_left hbad)
        else PcMap.leftEnd (hab := hab)
      else PcMap.leftEnd (hab := hab)
    have hanchor_spec : ∀ r (hr : r < n), isBad r = true →
        anchorOf r ∈ g.boundarySet ∧ B ⟨r, hr⟩ = Metric.ball (anchorOf r) ε := fun r hr hbad ↦ by
      have hnb : B ⟨r, hr⟩ ∉ g.naturalCover := by
        simp only [isBad, hr, ↓reduceDIte] at hbad
        exact of_decide_eq_true hbad
      have hspec := Classical.choose_spec ((hB ⟨r, hr⟩).resolve_left hnb)
      have ha_eq : anchorOf r = Classical.choose ((hB ⟨r, hr⟩).resolve_left hnb) := by
        dsimp only [anchorOf]
        split_ifs
        rfl
      rw [ha_eq]
      exact ⟨hspec.1, hspec.2.symm⟩
    let J := greedyAnchorsNat n L hL isBad 0
    have hanc : ∀ r : Fin n, isBad r.1 = true →
        ∃ a ∈ J, a ≤ r.1 ∧ r.1 < a + L := fun r hr ↦
      greedyAnchorsNat_cover hL isBad 0 r.1 (Nat.zero_le _) r.isLt hr
    let blockAnchor : (r : Fin n) → isBad r.1 = true → ℕ :=
      fun r hr ↦ Classical.choose (hanc r hr)
    have hba_mem : ∀ r hr, blockAnchor r hr ∈ J :=
      fun r hr ↦ (Classical.choose_spec (hanc r hr)).1
    have hba_le : ∀ r hr, blockAnchor r hr ≤ r.1 :=
      fun r hr ↦ (Classical.choose_spec (hanc r hr)).2.1
    have hba_lt : ∀ r hr, r.1 < blockAnchor r hr + L :=
      fun r hr ↦ (Classical.choose_spec (hanc r hr)).2.2
    let pieceCover : (J → Bool) → Fin n → Set (Set.Icc a b) := fun σ r ↦
      if hr : isBad r.1 = true then
        let a := blockAnchor r hr
        have hm : r.1 - a < L := by have := hba_le r hr; have := hba_lt r hr; omega
        g.pieces (pieceOf (anchorOf a) (σ ⟨a, hba_mem r hr⟩) ⟨r.1 - a, hm⟩)
      else B r
    let blockSet : (J → Bool) → Set (Set.Icc a b) := fun σ ↦
      ⋂ r : Fin n, (g^[r.1]) ⁻¹' (pieceCover σ r \ g.boundarySet)
    let goodSigma : Finset (J → Bool) :=
      Finset.univ.filter fun σ ↦ (blockSet σ ∩ g.regularPoints).Nonempty
    refine ⟨goodSigma.image blockSet, ?_, ?_, ?_⟩
    · intro F hF
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hF) with ⟨σ, hσ, rfl⟩
      obtain ⟨z, hz_blk, _⟩ := (Finset.mem_filter.mp hσ).2
      refine (mem_pcDynCover_iff_of_pos' hn).mpr ⟨⟨z, hz_blk⟩, pieceCover σ, fun r ↦ ?_, rfl⟩
      dsimp only [pieceCover]
      split_ifs with hr
      · exact ⟨_, rfl⟩
      · have hdec : decide (B r ∉ g.naturalCover) = false := by
          simp only [isBad, r.isLt, ↓reduceDIte] at hr
          exact Bool.eq_false_iff.mpr hr
        exact not_not.mp (of_decide_eq_false hdec)
    · rintro x ⟨hxE, hxreg⟩
      let σx : J → Bool := fun a ↦ decide (anchorOf a.1 < g^[a.1] x)
      have hx_blk : x ∈ blockSet σx := by
        refine Set.mem_iInter.mpr fun r ↦ ?_
        have hx_reg_m : ∀ m : ℕ, g^[m] x ∉ g.boundarySet := g.mem_regularPoints_iff.mp hxreg
        refine ⟨?_, hx_reg_m r.1⟩
        dsimp only [pieceCover]
        split_ifs with hr
        · let a := blockAnchor r hr
          have haJ := hba_mem r hr
          have ha_mem := greedyAnchorsNat_mem hL isBad 0 a haJ
          obtain ⟨hy_bd, hBa⟩ := hanchor_spec a ha_mem.2.1 ha_mem.2.2
          have hxa : g^[a] x ∈ Metric.ball (anchorOf a) ε := by
            have h1 := (Set.mem_iInter.mp hxE ⟨a, ha_mem.2.1⟩).1
            rw [hBa] at h1
            exact h1
          have hne_ty : g^[a] x ≠ anchorOf a := fun heq ↦ hx_reg_m a (heq ▸ hy_bd)
          have hm_lt : r.1 - a < L := by have := hba_le r hr; have := hba_lt r hr; omega
          have hblk_apply := hblk (anchorOf a) hy_bd (g^[a] x) hxa ⟨r.1 - a, hm_lt⟩
          have hstep_eq : g^[r.1 - a] (g^[a] x) = g^[r.1] x := by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel (hba_le r hr)]
          rw [← hstep_eq]
          dsimp only [σx]
          cases hdec : decide (anchorOf a < g^[a] x)
          · exact hblk_apply.1 (lt_of_le_of_ne (le_of_not_gt (of_decide_eq_false hdec)) hne_ty)
          · exact hblk_apply.2 (of_decide_eq_true hdec)
        · exact (Set.mem_iInter.mp hxE r).1
      have hσx : σx ∈ goodSigma := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hx_blk, hxreg⟩⟩
      exact Set.mem_iUnion₂.mpr ⟨blockSet σx, Finset.mem_image_of_mem _ hσx, hx_blk⟩
    · calc
        (goodSigma.image blockSet).card ≤ goodSigma.card := Finset.card_image_le
        _ ≤ (Finset.univ : Finset (J → Bool)).card := Finset.card_filter_le _ _
        _ = 2 ^ J.card := by simp
        _ ≤ 2 ^ (n / L + 1) :=
            Nat.pow_le_pow_right (by decide : 1 ≤ 2) (greedyAnchorsNat_card_le_div_succ hL isBad)
  choose ℋ hℋsub hℋcov hℋcard using hE
  let H : Finset (Set (Set.Icc a b)) := G.attach.biUnion ℋ
  have hHsub : (H : Set (Set (Set.Icc a b))) ⊆ pcDynCover g g.boundarySet g.naturalCover n := by
    intro F hF
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hF) with ⟨E, _, hFE⟩
    exact hℋsub E hFE
  have hHcov : Set.univ ∩ g.regularPoints ⊆ ⋃ F ∈ H, F := by
    intro x hx
    obtain ⟨E, hEG, hxE⟩ := Set.mem_iUnion₂.mp (hGcov hx)
    obtain ⟨F, hFℋ, hxF⟩ := Set.mem_iUnion₂.mp (hℋcov ⟨E, hEG⟩ ⟨hxE, hx.2⟩)
    exact Set.mem_iUnion₂.mpr
      ⟨F, Finset.mem_biUnion.mpr ⟨⟨E, hEG⟩, Finset.mem_attach G _, hFℋ⟩, hxF⟩
  refine (Dynamics.subcoverMincard_le_card hHsub hHcov).trans ?_
  calc
    (H.card : ℕ∞) ≤ ((∑ E ∈ G.attach, (ℋ E).card : ℕ) : ℕ∞) :=
      WithTop.coe_le_coe.mpr Finset.card_biUnion_le
    _ ≤ ((∑ _E ∈ G.attach, 2 ^ (n / L + 1) : ℕ) : ℕ∞) :=
      WithTop.coe_le_coe.mpr (Finset.sum_le_sum fun E _ ↦ hℋcard E)
    _ = ((G.card * 2 ^ (n / L + 1) : ℕ) : ℕ∞) := by simp
    _ = (G.card : ℕ∞) * ((2 ^ (n / L + 1) : ℕ) : ℕ∞) := by push_cast; rfl
    _ = Dynamics.subcoverMincard (Set.univ ∩ g.regularPoints)
          (pcDynCover g g.boundarySet 𝒞ε n) * ((2 ^ (n / L + 1) : ℕ) : ℕ∞) := by rw [hGcard]

/-- Equation `\eqref{EDGARDO}` (`main.tex:1071`): for every piecewise strictly monotone `PcMap` `g`,
`((pcCoverEntropy g Set.univ g.naturalCover : ℝ) : EReal) ≤ pcEntropy g Set.univ`. -/
theorem IsPiecewiseStrictMono.pcCoverEntropy_naturalCover_le_pcEntropy {a b : ℝ} {hab : a < b}
    {g : PcMap hab} (hg : IsPiecewiseStrictMono g) :
    ((pcCoverEntropy g Set.univ g.naturalCover : ℝ) : EReal) ≤ pcEntropy g Set.univ := by
  rcases eq_top_or_lt_top (pcEntropy g Set.univ) with htop | hfin
  · exact htop ▸ le_top
  have hneU : (Set.univ : Set (Set.Icc a b)).Nonempty :=
    ⟨PcMap.leftEnd (hab := hab), Set.mem_univ _⟩
  have hbot : ⊥ < pcEntropy g Set.univ :=
    lt_of_lt_of_le (by simp) (pcEntropy_nonneg g hneU)
  let r : ℝ := (pcEntropy g Set.univ).toReal
  have hr_eq : (r : EReal) = pcEntropy g Set.univ := EReal.coe_toReal hfin.ne hbot.ne'
  rw [← hr_eq, EReal.coe_le_coe_iff]
  have hne_g : (Set.univ ∩ regularPointsOf g g.boundarySet).Nonempty := by
    simpa [g.regularPoints_eq] using g.nonempty_regularPoints
  have hmap_g : MapsTo g (Set.univ ∩ regularPointsOf g g.boundarySet)
      (Set.univ ∩ regularPointsOf g g.boundarySet) := by
    simpa using mapsTo_regularPointsOf g g.boundarySet
  have hnat_one := (subcoverMincard_pcDynCover_naturalCover g le_rfl).1
  rw [pcDynCover_one, g.pcSdiff_naturalCover_boundarySet, g.regularPoints_eq] at hnat_one
  have hnat_fin : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf g g.boundarySet)
      g.naturalCover < ⊤ := hnat_one ▸ WithTop.coe_lt_top _
  have hL_bound : ∀ L : ℕ, 1 ≤ L →
      pcCoverEntropy g Set.univ g.naturalCover ≤ r + Real.log 2 / (L : ℝ) := fun L hL ↦ by
    obtain ⟨ε, _, hε, hblk⟩ := exists_naturalCover_block_data hg hL
    let 𝒞ε := g.naturalCover ∪ {Metric.ball y ε | y ∈ g.boundarySet}
    have h𝒞ε := relOpenCover_naturalCover_union_balls g hε
    have h𝒞ε_fin : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf g g.boundarySet)
        𝒞ε < ⊤ :=
      (Dynamics.subcoverMincard_mono_subset Set.inter_subset_left 𝒞ε).trans_lt
        (h𝒞ε.subcoverMincard_lt_top isCompact_univ)
    have hle_r : coverEntropyOf g g.boundarySet Set.univ 𝒞ε ≤ r := by
      have h1 := coe_coverEntropyOf_le_entropyOf g g.boundarySet Set.univ h𝒞ε
      rw [← pcEntropy_def, ← hr_eq] at h1
      exact EReal.coe_le_coe_iff.mp h1
    have htend_nat : Tendsto (fun n : ℕ ↦
        Real.log ((Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf g g.boundarySet)
          (pcDynCover g g.boundarySet g.naturalCover n)).toNat : ℝ) / (n : ℝ)) atTop
        (𝓝 (pcCoverEntropy g Set.univ g.naturalCover)) := by
      rw [pcCoverEntropy_def]
      exact tendsto_coverEntropyOf hne_g hmap_g hnat_fin
    have htend_rhs : Tendsto (fun n : ℕ ↦
        Real.log ((Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf g g.boundarySet)
          (pcDynCover g g.boundarySet 𝒞ε n)).toNat : ℝ) / (n : ℝ) +
        (1 / (L : ℝ) + 1 / (n : ℝ)) * Real.log 2) atTop
        (𝓝 (coverEntropyOf g g.boundarySet Set.univ 𝒞ε + Real.log 2 / (L : ℝ))) := by
      have h1 := tendsto_coverEntropyOf hne_g hmap_g h𝒞ε_fin
      have h2 : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / (L : ℝ) + 1 / (n : ℝ)) * Real.log 2) atTop
          (𝓝 ((1 / (L : ℝ) + 0) * Real.log 2)) :=
        (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).mul
          tendsto_const_nhds
      simpa [add_zero, one_div, div_eq_mul_inv, mul_comm] using h1.add h2
    have hstep := le_of_tendsto_of_tendsto htend_nat htend_rhs
      (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    · exact hstep.trans (by gcongr)
    have hblk_card := subcoverMincard_naturalCover_block_le g hL hn hε hblk
    rw [g.regularPoints_eq] at hblk_card
    have hlt_𝒞ε : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf g g.boundarySet)
        (pcDynCover g g.boundarySet 𝒞ε n) < ⊤ :=
      subcoverMincard_pcDynCover_lt_top_of_mapsTo (Δ := g.boundarySet)
        (mapsTo_univ g _) (h𝒞ε.subcoverMincard_lt_top isCompact_univ) n
    have hpow_lt : ((2 ^ (n / L + 1) : ℕ) : ℕ∞) < ⊤ := WithTop.coe_lt_top _
    have hmul_lt : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf g g.boundarySet)
        (pcDynCover g g.boundarySet 𝒞ε n) * ((2 ^ (n / L + 1) : ℕ) : ℕ∞) < ⊤ :=
      WithTop.mul_lt_top hlt_𝒞ε hpow_lt
    have hlt_nat : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf g g.boundarySet)
        (pcDynCover g g.boundarySet g.naturalCover n) < ⊤ :=
      hblk_card.trans_lt hmul_lt
    have hnat_le : (Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf g g.boundarySet)
        (pcDynCover g g.boundarySet g.naturalCover n)).toNat ≤
        (Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf g g.boundarySet)
          (pcDynCover g g.boundarySet 𝒞ε n)).toNat * 2 ^ (n / L + 1) := by
      have := ENat.toNat_le_toNat hblk_card hmul_lt.ne
      rw [ENat.toNat_mul, ENat.toNat_natCast] at this
      exact this
    have hpos_nat : (0 : ℝ) < ((Dynamics.subcoverMincard
        (Set.univ ∩ regularPointsOf g g.boundarySet)
        (pcDynCover g g.boundarySet g.naturalCover n)).toNat : ℝ) := by
      refine Nat.cast_pos.mpr (ENat.toNat_pos ?_ hlt_nat.ne)
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one (Dynamics.one_le_subcoverMincard_iff.mpr hne_g))
    have hpos_𝒞ε : (0 : ℝ) < ((Dynamics.subcoverMincard
        (Set.univ ∩ regularPointsOf g g.boundarySet)
        (pcDynCover g g.boundarySet 𝒞ε n)).toNat : ℝ) := by
      refine Nat.cast_pos.mpr (ENat.toNat_pos ?_ hlt_𝒞ε.ne)
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one (Dynamics.one_le_subcoverMincard_iff.mpr hne_g))
    have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ (n / L + 1) := by positivity
    have hlog_le : Real.log ((Dynamics.subcoverMincard
          (Set.univ ∩ regularPointsOf g g.boundarySet)
          (pcDynCover g g.boundarySet g.naturalCover n)).toNat : ℝ) ≤
        Real.log ((Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf g g.boundarySet)
          (pcDynCover g g.boundarySet 𝒞ε n)).toNat : ℝ) +
        ((n / L + 1 : ℕ) : ℝ) * Real.log 2 := by
      have h1 := Real.log_le_log hpos_nat (Nat.cast_le.mpr hnat_le)
      push_cast at h1
      rw [Real.log_mul hpos_𝒞ε.ne' hpos_pow.ne', Real.log_pow] at h1
      exact h1
    have hdiv := div_le_div_of_nonneg_right hlog_le (Nat.cast_nonneg n)
    have hdivL : ((n / L : ℕ) : ℝ) ≤ (n : ℝ) / (L : ℝ) := by
      have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
      exact (le_div_iff₀ hLpos).mpr (by exact_mod_cast Nat.div_mul_le_self n L)
    have hratio : ((n / L + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 / (L : ℝ) + 1 / (n : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      push_cast
      rw [add_div]
      refine add_le_add ?_ le_rfl
      calc
        ((n / L : ℕ) : ℝ) / (n : ℝ) ≤ ((n : ℝ) / (L : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hdivL hn_pos.le
        _ = 1 / (L : ℝ) := by field_simp [hn_pos.ne']
    refine hdiv.trans ?_
    dsimp only
    rw [add_div]
    exact add_le_add le_rfl ((div_mul_eq_mul_div _ _ _).symm.le.trans
      (mul_le_mul_of_nonneg_right hratio (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))))
  have hL_lim : Tendsto (fun L : ℕ ↦ r + Real.log 2 / (L : ℝ)) atTop (𝓝 r) := by
    have h0 : Tendsto (fun L : ℕ ↦ r + Real.log 2 / (L : ℝ)) atTop (𝓝 (r + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    simpa only [add_zero] using h0
  exact ge_of_tendsto hL_lim (eventually_atTop.mpr ⟨1, hL_bound⟩)

/-- `Lemma \ref{CEPSILON}` (`main.tex:1048-1052`): for every `PcMap` `f`,
`((lapEntropy hab f : ℝ) : EReal) ≤ pcEntropy f Set.univ`. -/
theorem lapEntropy_le_pcEntropy {a b : ℝ} {hab : a < b} (f : PcMap hab) :
    ((lapEntropy hab f : ℝ) : EReal) ≤ pcEntropy f Set.univ := by
  let g := f.critRefinement
  have hg : IsPiecewiseStrictMono g := f.isPiecewiseStrictMono_critRefinement
  rw [← lapEntropy_critRefinement hab f, ← pcEntropy_critRefinement f]
  have hne_g : (Set.univ ∩ regularPointsOf g g.boundarySet).Nonempty := by
    simpa [g.regularPoints_eq] using g.nonempty_regularPoints
  have hmap_g : MapsTo g (Set.univ ∩ regularPointsOf g g.boundarySet)
      (Set.univ ∩ regularPointsOf g g.boundarySet) := by
    simpa using mapsTo_regularPointsOf g g.boundarySet
  have hnat_one := (subcoverMincard_pcDynCover_naturalCover g le_rfl).1
  rw [pcDynCover_one, g.pcSdiff_naturalCover_boundarySet, g.regularPoints_eq] at hnat_one
  have hnat_fin : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf g g.boundarySet)
      g.naturalCover < ⊤ := hnat_one ▸ WithTop.coe_lt_top _
  have hle_nat : lapEntropy hab g ≤ pcCoverEntropy g Set.univ g.naturalCover := by
    rw [pcCoverEntropy_def]
    refine le_of_tendsto_of_tendsto (tendsto_log_monotonePieceCount_div hab g)
      (tendsto_coverEntropyOf hne_g hmap_g hnat_fin) (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    have hcard_nat := (subcoverMincard_pcDynCover_naturalCover g hn).1
    rw [g.regularPoints_eq] at hcard_nat
    have hcn_le : monotonePieceCount hab (g^[n]) ≤
        (Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf g g.boundarySet)
          (pcDynCover g g.boundarySet g.naturalCover n)).toNat := by
      rw [hcard_nat, ENat.toNat_natCast]
      exact hg.monotonePieceCount_le_ncard_naturalCover hn
    have hpos_cn : (0 : ℝ) < (monotonePieceCount hab (g^[n]) : ℝ) :=
      Nat.cast_pos.mpr (one_le_monotonePieceCount_iterate g n)
    exact Real.log_le_log hpos_cn (Nat.cast_le.mpr hcn_le)
  exact (EReal.coe_le_coe_iff.mpr hle_nat).trans hg.pcCoverEntropy_naturalCover_le_pcEntropy

end CardinalityAndLowerBound

end Papers.arxiv_2404_10867
