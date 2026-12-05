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

public import PaperLib.Dynamics.TopologicalEntropy.OpenCover
public import Papers.arxiv_2404_10867.Covers

import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Topological Entropy for Piecewise Continuous Interval Maps and Basic Properties

Formalization of Section 4 (`main.tex:381-445`) and Section 6 (`main.tex:573-613, 670-737`,
covering Theorem `\ref{ENTROPY}` parts (2), (3), (5), and (6)) of *Unifying topological entropy
notions for piecewise continuous maps on the interval* (`arXiv:2404.10867`). Part (4)
(`PROP.ENTROPY.4`, iterates $f^k$) and Part (1) (`ENTROPY(1)`, coincidence with AKM entropy for
continuous maps) follow in `IterateEntropy.lean`.

## Main declarations

- `Papers.arxiv_2404_10867.coverEntropyOf`, `Papers.arxiv_2404_10867.pcCoverEntropy`:
  cover topological entropy $h_{\mathrm{top}}(g|_A, \mathcal{C})$ (`main.tex:411`).
- `Papers.arxiv_2404_10867.subadditive_log_subcoverMincard_pcDynCover`,
  `Papers.arxiv_2404_10867.tendsto_coverEntropyOf`: subadditivity and Fekete convergence
  (`Lemma \ref{COVERENTROPY}`, `main.tex:384-390`).
- `Papers.arxiv_2404_10867.coverEntropyOf_le_of_isCoverRefinement`,
  `Papers.arxiv_2404_10867.coverEntropyOf_pcCap_le`: cover monotonicity
  (`Lemma \ref{TOPOCOVERS}`, `main.tex:416-422`).
- `Papers.arxiv_2404_10867.entropyOf`, `Papers.arxiv_2404_10867.pcEntropy`,
  `Papers.arxiv_2404_10867.entropyOf_eq_iSup_finset`: topological entropy
  $h_{\mathrm{top}}(f|_A)$ (`Definition \ref{ENTROPY.DEF}`, `main.tex:434-441`).
- `Papers.arxiv_2404_10867.entropyOf_congr_sdiff_boundary`: independence of values on $\Delta$
  (`Remark \ref{INDEP.HTOP}`, `main.tex:443-445`).
- `Papers.arxiv_2404_10867.pcEntropy_le_univ`: `Lemma \ref{INVARIANTENTROPY}` /
  `Theorem \ref{ENTROPY}(2)` (`main.tex:577-579`).
- `Papers.arxiv_2404_10867.IsTopSemiConj.pcEntropy_le`,
  `Papers.arxiv_2404_10867.IsTopConj.pcEntropy_eq`: `Lemma \ref{CONJ}` /
  `Theorem \ref{ENTROPY}(3)` (`main.tex:584-586`).
- `Papers.arxiv_2404_10867.tendsto_log_sum_div`,
  `Papers.arxiv_2404_10867.pcEntropy_eq_sup_of_iUnion`: `Lemma \ref{ELEMENTARY}` and
  `Lemma \ref{QUEQUE}` / `Theorem \ref{ENTROPY}(5)` (`main.tex:672-691`).
- `Papers.arxiv_2404_10867.exists_lebesgue_number_relOpenCover`,
  `Papers.arxiv_2404_10867.tendsto_pcCoverEntropy_of_tendsto_coverDiam`:
  `Lemma \ref{LEBESGUE}` and `Lemma \ref{CKCK}` / `Theorem \ref{ENTROPY}(6)` (`main.tex:711-723`).

## Source correspondence

- `main.tex:384-414`: `coverEntropyOf`,
  `pcCoverEntropy`, `subadditive_log_subcoverMincard_pcDynCover`, `tendsto_coverEntropyOf`.
- `main.tex:416-431`: `coverEntropyOf_le_of_isCoverRefinement`,
  `coverEntropyOf_pcCap_le`, `subcoverMincard_pcDynCover_pcCap`.
- `main.tex:434-445`: `entropyOf`, `pcEntropy`,
  `entropyOf_eq_iSup_finset`, `entropyOf_congr_sdiff_boundary`, `pcEntropy_congr_sdiff_boundarySet`.
- `main.tex:577-611`: `pcEntropy_le_univ`,
  `IsTopSemiConj.pcEntropy_le`, `IsTopConj.pcEntropy_eq`.
- `main.tex:672-736`:
  `tendsto_log_sum_div`, `pcEntropy_eq_sup_of_iUnion`, `exists_lebesgue_number_relOpenCover`,
  `tendsto_pcCoverEntropy_of_tendsto_coverDiam`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2404_10867

open Filter Function Set Topology
open scoped Topology

section CoverEntropySection

variable {α : Type*}

private lemma subcoverMincard_pcDynCover_lt_top_inter {g : α → α} {Δ A : Set α}
    (hmap : MapsTo g (A ∩ regularPointsOf g Δ) (A ∩ regularPointsOf g Δ))
    {𝒞 : Set (Set α)} (h𝒞 : Dynamics.subcoverMincard (A ∩ regularPointsOf g Δ) 𝒞 < ⊤)
    (n : ℕ) :
    Dynamics.subcoverMincard (A ∩ regularPointsOf g Δ) (pcDynCover g Δ 𝒞 n) < ⊤ := by
  have h := subcoverMincard_pcDynCover_lt_top_of_mapsTo (Δ := Δ) hmap h𝒞 n
  rwa [Set.inter_assoc, Set.inter_self] at h

/-- Topological entropy of `(g, Δ)` on `A` with respect to `𝒞` (`main.tex:411`):
`lim_{n → ∞} (log ℵ_{A ∩ X̃}(𝒞_g^n)) / n`, realized via Fekete's infimum formula. -/
noncomputable def coverEntropyOf (g : α → α) (Δ A : Set α) (𝒞 : Set (Set α)) : ℝ :=
  sInf ((fun n : ℕ ↦
    Real.log ((Dynamics.subcoverMincard (A ∩ regularPointsOf g Δ)
      (pcDynCover g Δ 𝒞 n)).toNat : ℝ) / (n : ℝ)) '' Set.Ici 1)

/-- Definitional expansion of `coverEntropyOf`. -/
theorem coverEntropyOf_def (g : α → α) (Δ A : Set α) (𝒞 : Set (Set α)) :
    coverEntropyOf g Δ A 𝒞 =
      sInf ((fun n : ℕ ↦
        Real.log ((Dynamics.subcoverMincard (A ∩ regularPointsOf g Δ)
          (pcDynCover g Δ 𝒞 n)).toNat : ℝ) / (n : ℝ)) '' Set.Ici 1) := by rfl

/-- Topological entropy of a `PcMap` `f` on `A` with respect to a cover `𝒞`
(`main.tex:411`). -/
noncomputable def pcCoverEntropy {a b : ℝ} {hab : a < b} (f : PcMap hab)
    (A : Set (Set.Icc a b)) (𝒞 : Set (Set (Set.Icc a b))) : ℝ :=
  coverEntropyOf f f.boundarySet A 𝒞

/-- Definitional expansion of `pcCoverEntropy`. -/
theorem pcCoverEntropy_def {a b : ℝ} {hab : a < b} (f : PcMap hab)
    (A : Set (Set.Icc a b)) (𝒞 : Set (Set (Set.Icc a b))) :
    pcCoverEntropy f A 𝒞 = coverEntropyOf f f.boundarySet A 𝒞 := by rfl

private lemma log_nat_nonneg (k : ℕ) : 0 ≤ Real.log (k : ℝ) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · exact Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk))

/-- Nonnegativity of `coverEntropyOf` (`main.tex:411`). -/
theorem coverEntropyOf_nonneg (g : α → α) (Δ A : Set α) (𝒞 : Set (Set α)) :
    0 ≤ coverEntropyOf g Δ A 𝒞 := by
  rw [coverEntropyOf_def]
  refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨n, _, rfl⟩
  exact div_nonneg (log_nat_nonneg _) (Nat.cast_nonneg n)

/-- Nonnegativity of `pcCoverEntropy`. -/
theorem pcCoverEntropy_nonneg {a b : ℝ} {hab : a < b} (f : PcMap hab)
    (A : Set (Set.Icc a b)) (𝒞 : Set (Set (Set.Icc a b))) :
    0 ≤ pcCoverEntropy f A 𝒞 :=
  coverEntropyOf_nonneg f f.boundarySet A 𝒞

/-- `coverEntropyOf` expressed via `Dynamics.akmLogSubcoverSeq` on `A ∩ regularPointsOf g Δ`. -/
theorem coverEntropyOf_eq_sInf_akmLogSubcoverSeq (g : α → α) (Δ A : Set α)
    (𝒞 : Set (Set α)) :
    coverEntropyOf g Δ A 𝒞 =
      sInf ((fun n : ℕ ↦
        Dynamics.akmLogSubcoverSeq g (A ∩ regularPointsOf g Δ) 𝒞 n / (n : ℝ)) ''
          Set.Ici 1) := by
  rw [coverEntropyOf_def]
  congr 1
  ext y
  simp only [Set.mem_image]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
  rw [Dynamics.akmLogSubcoverSeq_apply,
    subcoverMincard_pcDynCover_eq_dynSetCover Set.inter_subset_right]

/-- `Lemma \ref{COVERENTROPY}` (`main.tex:384-390`), subadditivity part: the sequence
`a_n = log ℵ_{A ∩ X̃}(𝒞_g^n)` is subadditive whenever `A ∩ X̃ ≠ ∅`, `g` maps `A ∩ X̃` to itself,
and `ℵ_{A ∩ X̃}(𝒞) < ∞`. -/
theorem subadditive_log_subcoverMincard_pcDynCover {g : α → α} {Δ A : Set α}
    (hne : (A ∩ regularPointsOf g Δ).Nonempty)
    (hmap : MapsTo g (A ∩ regularPointsOf g Δ) (A ∩ regularPointsOf g Δ))
    {𝒞 : Set (Set α)} (hfin : Dynamics.subcoverMincard (A ∩ regularPointsOf g Δ) 𝒞 < ⊤) :
    Subadditive (fun n : ℕ ↦
      Real.log ((Dynamics.subcoverMincard (A ∩ regularPointsOf g Δ)
        (pcDynCover g Δ 𝒞 n)).toNat : ℝ)) := by
  have hsub := Dynamics.subadditive_akmLogSubcoverSeq hne hmap hfin
  have hfun : (fun n : ℕ ↦
      Real.log ((Dynamics.subcoverMincard (A ∩ regularPointsOf g Δ)
        (pcDynCover g Δ 𝒞 n)).toNat : ℝ)) =
      Dynamics.akmLogSubcoverSeq g (A ∩ regularPointsOf g Δ) 𝒞 := by
    ext n
    rw [Dynamics.akmLogSubcoverSeq_apply,
      subcoverMincard_pcDynCover_eq_dynSetCover Set.inter_subset_right]
  rwa [hfun]

/-- `Lemma \ref{COVERENTROPY}` (`main.tex:384-390`) & `main.tex:411`: Fekete convergence
`(log ℵ_{A ∩ X̃}(𝒞_g^n)) / n → coverEntropyOf g Δ A 𝒞`. -/
theorem tendsto_coverEntropyOf {g : α → α} {Δ A : Set α}
    (hne : (A ∩ regularPointsOf g Δ).Nonempty)
    (hmap : MapsTo g (A ∩ regularPointsOf g Δ) (A ∩ regularPointsOf g Δ))
    {𝒞 : Set (Set α)} (hfin : Dynamics.subcoverMincard (A ∩ regularPointsOf g Δ) 𝒞 < ⊤) :
    Tendsto (fun n : ℕ ↦
      Real.log ((Dynamics.subcoverMincard (A ∩ regularPointsOf g Δ)
        (pcDynCover g Δ 𝒞 n)).toNat : ℝ) / (n : ℝ)) atTop
      (𝓝 (coverEntropyOf g Δ A 𝒞)) := by
  rw [coverEntropyOf_eq_sInf_akmLogSubcoverSeq]
  have ht := Dynamics.tendsto_akmLogSubcoverSeq_div hne hmap hfin
  refine ht.congr fun n ↦ ?_
  rw [Dynamics.akmLogSubcoverSeq_apply,
    subcoverMincard_pcDynCover_eq_dynSetCover Set.inter_subset_right]

/-- Specialized `Lemma \ref{COVERENTROPY}` convergence for a `PcMap` and compact
`f`-(pseudo-)invariant `A` with an `A`-open cover `𝒞`. -/
theorem tendsto_pcCoverEntropy {a b : ℝ} {hab : a < b} {f : PcMap hab} {A : Set (Set.Icc a b)}
    (hAc : IsCompact A) (hA : IsInvariantOrPseudoInvariant f A)
    (hne : (A ∩ f.regularPoints).Nonempty) {𝒞 : Set (Set (Set.Icc a b))}
    (h𝒞 : IsRelOpenCover A A 𝒞) :
    Tendsto (fun n : ℕ ↦
      Real.log ((Dynamics.subcoverMincard (A ∩ f.regularPoints)
        (pcDynCover f f.boundarySet 𝒞 n)).toNat : ℝ) / (n : ℝ)) atTop
      (𝓝 (pcCoverEntropy f A 𝒞)) := by
  have hne' : (A ∩ regularPointsOf f f.boundarySet).Nonempty := f.regularPoints_eq ▸ hne
  have hmap' : MapsTo f (A ∩ regularPointsOf f f.boundarySet)
      (A ∩ regularPointsOf f f.boundarySet) :=
    f.regularPoints_eq ▸ hA.mapsTo_inter_regularPoints
  have hfin' : Dynamics.subcoverMincard (A ∩ regularPointsOf f f.boundarySet) 𝒞 < ⊤ :=
    f.regularPoints_eq ▸ (Dynamics.subcoverMincard_mono_subset Set.inter_subset_left 𝒞).trans_lt
      (h𝒞.subcoverMincard_lt_top hAc)
  simpa only [pcCoverEntropy, f.regularPoints_eq] using tendsto_coverEntropyOf hne' hmap' hfin'

/-- Coincidence between `(coverEntropyOf g Δ A 𝒞 : EReal)` and `Dynamics.akmCoverEntropy`
on `A ∩ regularPointsOf g Δ`. -/
theorem coe_coverEntropyOf_eq_akmCoverEntropy {g : α → α} {Δ A : Set α}
    (hne : (A ∩ regularPointsOf g Δ).Nonempty)
    (hmap : MapsTo g (A ∩ regularPointsOf g Δ) (A ∩ regularPointsOf g Δ))
    {𝒞 : Set (Set α)} (hfin : Dynamics.subcoverMincard (A ∩ regularPointsOf g Δ) 𝒞 < ⊤) :
    ((coverEntropyOf g Δ A 𝒞 : ℝ) : EReal) =
      Dynamics.akmCoverEntropy g (A ∩ regularPointsOf g Δ) 𝒞 := by
  rw [coverEntropyOf_eq_sInf_akmLogSubcoverSeq, Dynamics.akmCoverEntropy_eq_sInf hne hmap hfin]

/-- `Lemma \ref{TOPOCOVERS}`(a) (`main.tex:419`): if `𝒟` refines `𝒞`
(`Dynamics.IsCoverRefinement 𝒟 𝒞`), then `coverEntropyOf g Δ A 𝒞 ≤ coverEntropyOf g Δ A 𝒟`. -/
theorem coverEntropyOf_le_of_isCoverRefinement {g : α → α} {Δ A : Set α}
    (hne : (A ∩ regularPointsOf g Δ).Nonempty)
    (hmap : MapsTo g (A ∩ regularPointsOf g Δ) (A ∩ regularPointsOf g Δ))
    {𝒞 𝒟 : Set (Set α)}
    (h𝒞fin : Dynamics.subcoverMincard (A ∩ regularPointsOf g Δ) 𝒞 < ⊤)
    (h𝒟fin : Dynamics.subcoverMincard (A ∩ regularPointsOf g Δ) 𝒟 < ⊤)
    (href : Dynamics.IsCoverRefinement 𝒟 𝒞) :
    coverEntropyOf g Δ A 𝒞 ≤ coverEntropyOf g Δ A 𝒟 := by
  refine le_of_tendsto_of_tendsto (tendsto_coverEntropyOf hne hmap h𝒞fin)
    (tendsto_coverEntropyOf hne hmap h𝒟fin) (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  have hle : Dynamics.subcoverMincard (A ∩ regularPointsOf g Δ) (pcDynCover g Δ 𝒞 n) ≤
      Dynamics.subcoverMincard (A ∩ regularPointsOf g Δ) (pcDynCover g Δ 𝒟 n) :=
    (isCoverRefinement_pcDynCover href n).subcoverMincard_le (A ∩ regularPointsOf g Δ)
  have h𝒟n : Dynamics.subcoverMincard (A ∩ regularPointsOf g Δ) (pcDynCover g Δ 𝒟 n) < ⊤ :=
    subcoverMincard_pcDynCover_lt_top_inter hmap h𝒟fin n
  have h𝒞n : Dynamics.subcoverMincard (A ∩ regularPointsOf g Δ) (pcDynCover g Δ 𝒞 n) < ⊤ :=
    hle.trans_lt h𝒟n
  have hpos : (0 : ℝ) < ((Dynamics.subcoverMincard (A ∩ regularPointsOf g Δ)
      (pcDynCover g Δ 𝒞 n)).toNat : ℝ) := by
    refine Nat.cast_pos.mpr (ENat.toNat_pos ?_ h𝒞n.ne)
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (Dynamics.one_le_subcoverMincard_iff.mpr hne))
  refine Real.log_le_log hpos ?_
  exact Nat.cast_le.mpr (ENat.toNat_le_toNat hle h𝒟n.ne)

/-- Identity `main.tex:430` / `Remark \ref{REMARK.CAP}`: when `g` maps `A ∩ regularPointsOf g Δ`
into itself, restricting `𝒞` to `A` via `pcCap 𝒞 A` preserves `subcoverMincard` of `pcDynCover`
on `A ∩ regularPointsOf g Δ` for every `n : ℕ`. -/
theorem subcoverMincard_pcDynCover_pcCap {g : α → α} {Δ A : Set α}
    (hmap : MapsTo g (A ∩ regularPointsOf g Δ) (A ∩ regularPointsOf g Δ))
    (𝒞 : Set (Set α)) (n : ℕ) :
    Dynamics.subcoverMincard (A ∩ regularPointsOf g Δ) (pcDynCover g Δ (pcCap 𝒞 A) n) =
      Dynamics.subcoverMincard (A ∩ regularPointsOf g Δ) (pcDynCover g Δ 𝒞 n) := by
  rw [subcoverMincard_pcDynCover_eq_dynSetCover Set.inter_subset_right,
    subcoverMincard_pcDynCover_eq_dynSetCover Set.inter_subset_right]
  have href : Dynamics.IsCoverRefinement (Dynamics.dynSetCover g (pcCap 𝒞 A) n)
      (Dynamics.dynSetCover g 𝒞 n) := by
    cases n with
    | zero =>
      simp only [Dynamics.dynSetCover_zero]
      exact Dynamics.IsCoverRefinement.refl _
    | succ m =>
      intro E hE
      rcases Dynamics.mem_dynSetCover_succ_iff.mp hE with ⟨C, hC, rfl⟩
      choose D hD𝒞 hDeq using fun k ↦ (mem_pcCap_iff.mp (hC k)).2
      refine ⟨⋂ k : Fin (m + 1), (g^[k.1]) ⁻¹' D k,
        Dynamics.mem_dynSetCover_succ_iff.mpr ⟨D, hD𝒞, rfl⟩, Set.iInter_mono fun k ↦ ?_⟩
      rw [← hDeq k]
      exact Set.preimage_mono Set.inter_subset_left
  refine le_antisymm ?_ (href.subcoverMincard_le _)
  classical
  cases n with
  | zero =>
    simp [Dynamics.dynSetCover_zero]
  | succ m =>
    rcases eq_top_or_lt_top
        (Dynamics.subcoverMincard (A ∩ regularPointsOf g Δ)
          (Dynamics.dynSetCover g 𝒞 (m + 1))) with htop | hfin
    · exact htop ▸ le_top
    obtain ⟨G, hGC, hcov, hcard⟩ :=
      (Dynamics.subcoverMincard_finite_iff _ _).mp hfin
    let G' : Finset (Set α) := G.filter fun E ↦ (E ∩ (A ∩ regularPointsOf g Δ)).Nonempty
    have hG' : ∀ E : G', ∃ B ∈ Dynamics.dynSetCover g (pcCap 𝒞 A) (m + 1),
        E.1 ∩ (A ∩ regularPointsOf g Δ) ⊆ B := by
      rintro ⟨E, hEG'⟩
      rw [Finset.mem_filter] at hEG'
      rcases Dynamics.mem_dynSetCover_succ_iff.mp (hGC hEG'.1) with ⟨C, hC𝒞, rfl⟩
      obtain ⟨x, hxE, hxA⟩ := hEG'.2
      refine ⟨⋂ k : Fin (m + 1), (g^[k.1]) ⁻¹' (C k ∩ A),
        Dynamics.mem_dynSetCover_succ_iff.mpr ⟨fun k ↦ C k ∩ A, fun k ↦ ?_, rfl⟩, ?_⟩
      · refine mem_pcCap_iff.mpr ⟨⟨g^[k.1] x, Set.mem_iInter.mp hxE k,
          ((hmap.iterate k.1) hxA).1⟩, C k, hC𝒞 k, rfl⟩
      · intro y ⟨hyE, hyA⟩
        exact Set.mem_iInter.mpr fun k ↦
          ⟨Set.mem_iInter.mp hyE k, ((hmap.iterate k.1) hyA).1⟩
    choose φ hφmem hφsub using hG'
    let H : Finset (Set α) := G'.attach.image φ
    have hHC : (H : Set (Set α)) ⊆ Dynamics.dynSetCover g (pcCap 𝒞 A) (m + 1) := by
      intro B hB
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hB) with ⟨E, _, rfl⟩
      exact hφmem E
    have hcovH : A ∩ regularPointsOf g Δ ⊆ ⋃ B ∈ H, B := by
      intro x hxA
      obtain ⟨E, hEG, hxE⟩ := Set.mem_iUnion₂.mp (hcov hxA)
      have hEG' : E ∈ G' := Finset.mem_filter.mpr ⟨hEG, ⟨x, hxE, hxA⟩⟩
      exact Set.mem_iUnion₂.mpr
        ⟨φ ⟨E, hEG'⟩, Finset.mem_image_of_mem φ (Finset.mem_attach G' ⟨E, hEG'⟩),
          hφsub ⟨E, hEG'⟩ ⟨hxE, hxA⟩⟩
    refine (Dynamics.subcoverMincard_le_card hHC hcovH).trans ?_
    have hle1 : (H.card : ℕ∞) ≤ G'.card := by
      calc
        (H.card : ℕ∞) ≤ (G'.attach.card : ℕ∞) := by exact_mod_cast Finset.card_image_le
        _ = (G'.card : ℕ∞) := by simp
    have hle2 : (G'.card : ℕ∞) ≤ G.card := by exact_mod_cast Finset.card_filter_le G _
    exact (hle1.trans hle2).trans hcard.le

/-- `Lemma \ref{TOPOCOVERS}`(b) (`main.tex:420`): if `A ⊆ B` and `𝒞` covers `B` with finite
minimal cardinality on `B ∩ X̃`, then
`coverEntropyOf g Δ A (pcCap 𝒞 A) ≤ coverEntropyOf g Δ B 𝒞`. -/
theorem coverEntropyOf_pcCap_le {g : α → α} {Δ A B : Set α} (hAB : A ⊆ B)
    (hAne : (A ∩ regularPointsOf g Δ).Nonempty)
    (hAmap : MapsTo g (A ∩ regularPointsOf g Δ) (A ∩ regularPointsOf g Δ))
    (hBmap : MapsTo g (B ∩ regularPointsOf g Δ) (B ∩ regularPointsOf g Δ))
    {𝒞 : Set (Set α)} (h𝒞fin : Dynamics.subcoverMincard (B ∩ regularPointsOf g Δ) 𝒞 < ⊤) :
    coverEntropyOf g Δ A (pcCap 𝒞 A) ≤ coverEntropyOf g Δ B 𝒞 := by
  have hBne : (B ∩ regularPointsOf g Δ).Nonempty :=
    hAne.mono (Set.inter_subset_inter_left _ hAB)
  have hAfin : Dynamics.subcoverMincard (A ∩ regularPointsOf g Δ) (pcCap 𝒞 A) < ⊤ := by
    have h1 := subcoverMincard_pcDynCover_pcCap hAmap 𝒞 1
    rw [subcoverMincard_pcDynCover_eq_dynSetCover Set.inter_subset_right (pcCap 𝒞 A) 1,
      subcoverMincard_pcDynCover_eq_dynSetCover Set.inter_subset_right 𝒞 1,
      Dynamics.dynSetCover_one, Dynamics.dynSetCover_one] at h1
    rw [h1]
    exact (Dynamics.subcoverMincard_mono_subset
      (Set.inter_subset_inter_left _ hAB) 𝒞).trans_lt h𝒞fin
  refine le_of_tendsto_of_tendsto (tendsto_coverEntropyOf hAne hAmap hAfin)
    (tendsto_coverEntropyOf hBne hBmap h𝒞fin) (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  rw [subcoverMincard_pcDynCover_pcCap hAmap 𝒞 n]
  have hle : Dynamics.subcoverMincard (A ∩ regularPointsOf g Δ) (pcDynCover g Δ 𝒞 n) ≤
      Dynamics.subcoverMincard (B ∩ regularPointsOf g Δ) (pcDynCover g Δ 𝒞 n) :=
    Dynamics.subcoverMincard_mono_subset (Set.inter_subset_inter_left _ hAB) _
  have hBn : Dynamics.subcoverMincard (B ∩ regularPointsOf g Δ) (pcDynCover g Δ 𝒞 n) < ⊤ :=
    subcoverMincard_pcDynCover_lt_top_inter hBmap h𝒞fin n
  have hAn : Dynamics.subcoverMincard (A ∩ regularPointsOf g Δ) (pcDynCover g Δ 𝒞 n) < ⊤ :=
    hle.trans_lt hBn
  have hpos : (0 : ℝ) < ((Dynamics.subcoverMincard (A ∩ regularPointsOf g Δ)
      (pcDynCover g Δ 𝒞 n)).toNat : ℝ) := by
    refine Nat.cast_pos.mpr (ENat.toNat_pos ?_ hAn.ne)
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (Dynamics.one_le_subcoverMincard_iff.mpr hAne))
  exact Real.log_le_log hpos (Nat.cast_le.mpr (ENat.toNat_le_toNat hle hBn.ne))

end CoverEntropySection

section TopologicalEntropyDef

/-- Topological entropy `h_top(g|_A)` of `(g, Δ)` on `A` (`Definition \ref{ENTROPY.DEF}`,
`main.tex:438`): supremum over all `A`-open covers `𝒞` of `coverEntropyOf g Δ A 𝒞`. -/
noncomputable def entropyOf {α : Type*} [TopologicalSpace α] (g : α → α)
    (Δ A : Set α) : EReal :=
  ⨆ (𝒞 : Set (Set α)) (_ : IsRelOpenCover A A 𝒞), ((coverEntropyOf g Δ A 𝒞 : ℝ) : EReal)

/-- Definitional expansion of `entropyOf`. -/
theorem entropyOf_def {α : Type*} [TopologicalSpace α] (g : α → α) (Δ A : Set α) :
    entropyOf g Δ A =
      ⨆ (𝒞 : Set (Set α)) (_ : IsRelOpenCover A A 𝒞),
        ((coverEntropyOf g Δ A 𝒞 : ℝ) : EReal) := by rfl

/-- Topological entropy `h_top(f|_A)` of a `PcMap` `f` on `A`
(`Definition \ref{ENTROPY.DEF}`, `main.tex:438`). -/
noncomputable def pcEntropy {a b : ℝ} {hab : a < b} (f : PcMap hab)
    (A : Set (Set.Icc a b)) : EReal :=
  entropyOf f f.boundarySet A

/-- Definitional expansion of `pcEntropy`. -/
theorem pcEntropy_def {a b : ℝ} {hab : a < b} (f : PcMap hab) (A : Set (Set.Icc a b)) :
    pcEntropy f A = entropyOf f f.boundarySet A := by rfl

/-- Any `A`-open cover upper-bounds `coverEntropyOf` by `entropyOf`. -/
theorem coe_coverEntropyOf_le_entropyOf {α : Type*} [TopologicalSpace α] (g : α → α)
    (Δ A : Set α) {𝒞 : Set (Set α)} (h𝒞 : IsRelOpenCover A A 𝒞) :
    ((coverEntropyOf g Δ A 𝒞 : ℝ) : EReal) ≤ entropyOf g Δ A :=
  le_iSup₂ (f := fun (𝒞 : Set (Set α)) (_ : IsRelOpenCover A A 𝒞) ↦
    ((coverEntropyOf g Δ A 𝒞 : ℝ) : EReal)) 𝒞 h𝒞

/-- Nonnegativity of `entropyOf` whenever `A.Nonempty` (`main.tex:438`). -/
theorem entropyOf_nonneg {α : Type*} [TopologicalSpace α] (g : α → α) (Δ : Set α)
    {A : Set α} (hAne : A.Nonempty) : 0 ≤ entropyOf g Δ A := by
  have hcov : IsRelOpenCover A A ({A} : Set (Set α)) := by
    rw [isRelOpenCover_iff, isPcCover_iff, isCollection_iff]
    refine ⟨⟨?_, Set.singleton_nonempty A, ?_⟩, fun C hC ↦ ?_⟩
    · simp [hAne.ne_empty.symm]
    · simp [Dynamics.isSetCover_iff]
    · exact ⟨Set.univ, isOpen_univ, by rw [Set.mem_singleton_iff.mp hC, Set.univ_inter]⟩
  exact le_trans (EReal.coe_nonneg.mpr (coverEntropyOf_nonneg g Δ A {A}))
    (coe_coverEntropyOf_le_entropyOf g Δ A hcov)

/-- Nonnegativity of `pcEntropy` whenever `A.Nonempty`. -/
theorem pcEntropy_nonneg {a b : ℝ} {hab : a < b} (f : PcMap hab)
    {A : Set (Set.Icc a b)} (hAne : A.Nonempty) : 0 ≤ pcEntropy f A :=
  entropyOf_nonneg f f.boundarySet hAne

/-- `main.tex:441`: on compact `A` with `(A ∩ regularPointsOf g Δ).Nonempty` and `g`-invariance of
`A ∩ regularPointsOf g Δ`, `entropyOf g Δ A` can be taken over finite `A`-open covers. -/
theorem entropyOf_eq_iSup_finset {α : Type*} [TopologicalSpace α] {g : α → α} {Δ A : Set α}
    (hAc : IsCompact A) (hne : (A ∩ regularPointsOf g Δ).Nonempty)
    (hmap : MapsTo g (A ∩ regularPointsOf g Δ) (A ∩ regularPointsOf g Δ)) :
    entropyOf g Δ A =
      ⨆ (ℳ : Finset (Set α)) (_ : IsRelOpenCover A A (ℳ : Set (Set α))),
        ((coverEntropyOf g Δ A (ℳ : Set (Set α)) : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun 𝒞 h𝒞 ↦ ?_
    have h𝒞' := isRelOpenCover_iff.mp h𝒞
    have h𝒞pc := isPcCover_iff.mp h𝒞'.1
    obtain ⟨ℳ, hℳ𝒞, hAℳ⟩ := h𝒞.exists_finite_subcover hAc
    have hℳne : (ℳ : Set (Set α)).Nonempty := by
      obtain ⟨x, hxA, _⟩ := hne
      obtain ⟨C, hCℳ, _⟩ := Set.mem_iUnion₂.mp (hAℳ hxA)
      exact ⟨C, hCℳ⟩
    have hℳcov : IsRelOpenCover A A (ℳ : Set (Set α)) := by
      rw [isRelOpenCover_iff, isPcCover_iff, isCollection_iff]
      refine ⟨⟨fun h0 ↦ (isCollection_iff.mp h𝒞pc.1) (hℳ𝒞 h0), hℳne, fun x hxA ↦ ?_⟩,
        fun C hC ↦ h𝒞'.2 C (hℳ𝒞 hC)⟩
      obtain ⟨C, hCℳ, hxC⟩ := Set.mem_iUnion₂.mp (hAℳ hxA)
      exact Set.mem_sUnion.mpr ⟨C, hCℳ, hxC⟩
    have h𝒞fin : Dynamics.subcoverMincard (A ∩ regularPointsOf g Δ) 𝒞 < ⊤ :=
      (Dynamics.subcoverMincard_mono_subset Set.inter_subset_left 𝒞).trans_lt
        (h𝒞.subcoverMincard_lt_top hAc)
    have hℳfin : Dynamics.subcoverMincard (A ∩ regularPointsOf g Δ) (ℳ : Set (Set α)) < ⊤ :=
      (Dynamics.subcoverMincard_mono_subset Set.inter_subset_left _).trans_lt
        (hℳcov.subcoverMincard_lt_top hAc)
    have hle := coverEntropyOf_le_of_isCoverRefinement hne hmap h𝒞fin hℳfin
      (Dynamics.IsCoverRefinement.of_subset hℳ𝒞)
    exact (EReal.coe_le_coe_iff.mpr hle).trans
      (le_iSup₂ (f := fun (ℳ : Finset (Set α)) (_ : IsRelOpenCover A A (ℳ : Set (Set α))) ↦
        ((coverEntropyOf g Δ A (ℳ : Set (Set α)) : ℝ) : EReal)) ℳ hℳcov)
  · refine iSup₂_le fun ℳ hℳ ↦ coe_coverEntropyOf_le_entropyOf g Δ A hℳ

/-- `Remark \ref{INDEP.HTOP}` (`main.tex:443-445`): if `Δ₁ = Δ₂` and `g₁ = g₂` off `Δ₁`, then
`regularPointsOf g₁ Δ₁ = regularPointsOf g₂ Δ₂`. -/
theorem regularPointsOf_congr_sdiff_boundary {α : Type*} {g₁ g₂ : α → α} {Δ₁ Δ₂ : Set α}
    (hΔ : Δ₁ = Δ₂) (hfg : ∀ x ∉ Δ₁, g₁ x = g₂ x) :
    regularPointsOf g₁ Δ₁ = regularPointsOf g₂ Δ₂ := by
  subst hΔ
  have hiter : ∀ x, (∀ n, g₁^[n] x ∉ Δ₁) → ∀ n, g₁^[n] x = g₂^[n] x := by
    intro x hx n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, hfg _ (hx k)]
  have hiter' : ∀ x, (∀ n, g₂^[n] x ∉ Δ₁) → ∀ n, g₂^[n] x = g₁^[n] x := by
    intro x hx n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, (hfg _ (hx k)).symm]
  ext x
  simp only [mem_regularPointsOf_iff]
  constructor
  · intro hx n
    rw [← hiter x hx n]
    exact hx n
  · intro hx n
    rw [← hiter' x hx n]
    exact hx n

/-- `Remark \ref{INDEP.HTOP}` (`main.tex:443-445`): `coverEntropyOf` does not depend on how the
map is defined on `Δ`. -/
theorem coverEntropyOf_congr_sdiff_boundary {α : Type*} {g₁ g₂ : α → α} {Δ₁ Δ₂ : Set α}
    (hΔ : Δ₁ = Δ₂) (hfg : ∀ x ∉ Δ₁, g₁ x = g₂ x) (A : Set α) (𝒞 : Set (Set α)) :
    coverEntropyOf g₁ Δ₁ A 𝒞 = coverEntropyOf g₂ Δ₂ A 𝒞 := by
  subst hΔ
  have hreg : regularPointsOf g₁ Δ₁ = regularPointsOf g₂ Δ₁ :=
    regularPointsOf_congr_sdiff_boundary rfl hfg
  have hiter : ∀ x ∈ regularPointsOf g₁ Δ₁, ∀ k : ℕ, g₁^[k] x = g₂^[k] x := by
    intro x hx k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hx2 : x ∈ regularPointsOf g₂ Δ₁ := hreg ▸ hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        hfg _ (mem_regularPointsOf_iff.mp hx2 k)]
  have hcard : ∀ n : ℕ,
      Dynamics.subcoverMincard (A ∩ regularPointsOf g₁ Δ₁) (pcDynCover g₁ Δ₁ 𝒞 n) =
        Dynamics.subcoverMincard (A ∩ regularPointsOf g₂ Δ₁) (pcDynCover g₂ Δ₁ 𝒞 n) := by
    intro n
    rw [subcoverMincard_pcDynCover_eq_dynSetCover Set.inter_subset_right,
      subcoverMincard_pcDynCover_eq_dynSetCover Set.inter_subset_right, ← hreg]
    cases n with
    | zero => simp [Dynamics.dynSetCover_zero]
    | succ m =>
      classical
      refine le_antisymm ?_ ?_
      · rcases eq_top_or_lt_top (Dynamics.subcoverMincard (A ∩ regularPointsOf g₁ Δ₁)
            (Dynamics.dynSetCover g₂ 𝒞 (m + 1))) with htop | hfin
        · exact htop ▸ le_top
        obtain ⟨G, hGC, hcov, hcard⟩ := (Dynamics.subcoverMincard_finite_iff _ _).mp hfin
        choose C hC𝒞 hCeq using fun E : G ↦
          Dynamics.mem_dynSetCover_succ_iff.mp (hGC E.2)
        let φ : G → Set α := fun E ↦ ⋂ k : Fin (m + 1), (g₁^[k.1]) ⁻¹' C E k
        let H : Finset (Set α) := G.attach.image φ
        have hHC : (H : Set (Set α)) ⊆ Dynamics.dynSetCover g₁ 𝒞 (m + 1) := by
          intro B hB
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hB) with ⟨E, _, rfl⟩
          exact Dynamics.mem_dynSetCover_succ_iff.mpr ⟨C E, hC𝒞 E, rfl⟩
        have hcovH : A ∩ regularPointsOf g₁ Δ₁ ⊆ ⋃ B ∈ H, B := by
          intro x hx
          obtain ⟨E, hEG, hxE⟩ := Set.mem_iUnion₂.mp (hcov hx)
          refine Set.mem_iUnion₂.mpr
            ⟨φ ⟨E, hEG⟩, Finset.mem_image_of_mem φ (Finset.mem_attach G ⟨E, hEG⟩), ?_⟩
          have hEeq := hCeq ⟨E, hEG⟩
          dsimp only at hEeq
          rw [hEeq] at hxE
          refine Set.mem_iInter.mpr fun k ↦ ?_
          rw [Set.mem_preimage, hiter x hx.2 k.1]
          exact Set.mem_iInter.mp hxE k
        have hle1 : (H.card : ℕ∞) ≤ G.card := by
          calc
            (H.card : ℕ∞) ≤ (G.attach.card : ℕ∞) := by exact_mod_cast Finset.card_image_le
            _ = (G.card : ℕ∞) := by simp
        exact (Dynamics.subcoverMincard_le_card hHC hcovH).trans (hle1.trans hcard.le)
      · rcases eq_top_or_lt_top (Dynamics.subcoverMincard (A ∩ regularPointsOf g₁ Δ₁)
            (Dynamics.dynSetCover g₁ 𝒞 (m + 1))) with htop | hfin
        · exact htop ▸ le_top
        obtain ⟨G, hGC, hcov, hcard⟩ := (Dynamics.subcoverMincard_finite_iff _ _).mp hfin
        choose C hC𝒞 hCeq using fun E : G ↦
          Dynamics.mem_dynSetCover_succ_iff.mp (hGC E.2)
        let φ : G → Set α := fun E ↦ ⋂ k : Fin (m + 1), (g₂^[k.1]) ⁻¹' C E k
        let H : Finset (Set α) := G.attach.image φ
        have hHC : (H : Set (Set α)) ⊆ Dynamics.dynSetCover g₂ 𝒞 (m + 1) := by
          intro B hB
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hB) with ⟨E, _, rfl⟩
          exact Dynamics.mem_dynSetCover_succ_iff.mpr ⟨C E, hC𝒞 E, rfl⟩
        have hcovH : A ∩ regularPointsOf g₁ Δ₁ ⊆ ⋃ B ∈ H, B := by
          intro x hx
          obtain ⟨E, hEG, hxE⟩ := Set.mem_iUnion₂.mp (hcov hx)
          refine Set.mem_iUnion₂.mpr
            ⟨φ ⟨E, hEG⟩, Finset.mem_image_of_mem φ (Finset.mem_attach G ⟨E, hEG⟩), ?_⟩
          have hEeq := hCeq ⟨E, hEG⟩
          dsimp only at hEeq
          rw [hEeq] at hxE
          refine Set.mem_iInter.mpr fun k ↦ ?_
          rw [Set.mem_preimage, ← hiter x hx.2 k.1]
          exact Set.mem_iInter.mp hxE k
        have hle1 : (H.card : ℕ∞) ≤ G.card := by
          calc
            (H.card : ℕ∞) ≤ (G.attach.card : ℕ∞) := by exact_mod_cast Finset.card_image_le
            _ = (G.card : ℕ∞) := by simp
        exact (Dynamics.subcoverMincard_le_card hHC hcovH).trans (hle1.trans hcard.le)
  simp only [coverEntropyOf_def]
  congr 1
  ext y
  simp only [Set.mem_image]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
  simp only [hcard n]

/-- `Remark \ref{INDEP.HTOP}` (`main.tex:443-445`): `entropyOf` does not depend on values on `Δ`. -/
theorem entropyOf_congr_sdiff_boundary {α : Type*} [TopologicalSpace α] {g₁ g₂ : α → α}
    {Δ₁ Δ₂ : Set α} (hΔ : Δ₁ = Δ₂) (hfg : ∀ x ∉ Δ₁, g₁ x = g₂ x) (A : Set α) :
    entropyOf g₁ Δ₁ A = entropyOf g₂ Δ₂ A := by
  simp only [entropyOf_def, coverEntropyOf_congr_sdiff_boundary hΔ hfg]

/-- `Remark \ref{INDEP.HTOP}` (`main.tex:443-445`) specialized to `PcMap`s: changing a `PcMap` on
`Δ_f` leaves `pcEntropy` unchanged. -/
theorem pcEntropy_congr_sdiff_boundarySet {a b : ℝ} {hab : a < b} {f g : PcMap hab}
    (hΔ : f.boundarySet = g.boundarySet) (hfg : ∀ x ∉ f.boundarySet, f x = g x)
    (A : Set (Set.Icc a b)) :
    pcEntropy f A = pcEntropy g A :=
  entropyOf_congr_sdiff_boundary hΔ hfg A

end TopologicalEntropyDef

section EntropyPropertiesSection6

/-- `Lemma \ref{INVARIANTENTROPY}` / `Theorem \ref{ENTROPY}(2)` (`main.tex:577-579`):
for compact `f`-(pseudo-)invariant `A` with `A ∩ f.regularPoints ≠ ∅`,
`pcEntropy f A ≤ pcEntropy f Set.univ`. -/
theorem pcEntropy_le_univ {a b : ℝ} {hab : a < b} {f : PcMap hab} {A : Set (Set.Icc a b)}
    (hAc : IsCompact A) (hA : IsInvariantOrPseudoInvariant f A)
    (hne : (A ∩ f.regularPoints).Nonempty) :
    pcEntropy f A ≤ pcEntropy f Set.univ := by
  classical
  refine iSup₂_le fun ℬ hℬ ↦ ?_
  have hℬ' := isRelOpenCover_iff.mp hℬ
  have hℬpc := isPcCover_iff.mp hℬ'.1
  choose U hUo hUeq using fun B : ℬ ↦ hℬ'.2 B.1 B.2
  let 𝒞 : Set (Set (Set.Icc a b)) := sdiffEmpty (insert Aᶜ (Set.range U))
  have h𝒞cov : IsRelOpenCover Set.univ Set.univ 𝒞 := by
    rw [isRelOpenCover_iff, isPcCover_iff]
    refine ⟨⟨isCollection_sdiffEmpty _, ?_, fun x _ ↦ ?_⟩, fun C hC ↦ ?_⟩
    · obtain ⟨x, hxA, _⟩ := hne
      obtain ⟨B, hBℬ, hxB⟩ := Set.mem_sUnion.mp (hℬpc.2.2 hxA)
      have hxUA : x ∈ U ⟨B, hBℬ⟩ ∩ A := by rwa [← hUeq ⟨B, hBℬ⟩]
      have hxU : x ∈ U ⟨B, hBℬ⟩ := hxUA.1
      exact ⟨U ⟨B, hBℬ⟩, mem_sdiffEmpty_iff.mpr
        ⟨Or.inr ⟨⟨B, hBℬ⟩, rfl⟩, ⟨x, hxU⟩⟩⟩
    · by_cases hxA : x ∈ A
      · obtain ⟨B, hBℬ, hxB⟩ := Set.mem_sUnion.mp (hℬpc.2.2 hxA)
        have hxUA : x ∈ U ⟨B, hBℬ⟩ ∩ A := by rwa [← hUeq ⟨B, hBℬ⟩]
        have hxU : x ∈ U ⟨B, hBℬ⟩ := hxUA.1
        exact Set.mem_sUnion.mpr ⟨U ⟨B, hBℬ⟩, mem_sdiffEmpty_iff.mpr
          ⟨Or.inr ⟨⟨B, hBℬ⟩, rfl⟩, ⟨x, hxU⟩⟩, hxU⟩
      · exact Set.mem_sUnion.mpr ⟨Aᶜ, mem_sdiffEmpty_iff.mpr
          ⟨Or.inl rfl, ⟨x, hxA⟩⟩, hxA⟩
    · rcases (mem_sdiffEmpty_iff.mp hC).1 with rfl | ⟨B, rfl⟩
      · exact ⟨Aᶜ, hAc.isClosed.isOpen_compl, (Set.inter_univ _).symm⟩
      · exact ⟨U B, hUo B, (Set.inter_univ _).symm⟩
  have hcap : pcCap 𝒞 A = ℬ := by
    ext B
    dsimp only [𝒞]
    simp only [mem_pcCap_iff, mem_sdiffEmpty_iff]
    constructor
    · rintro ⟨hneB, C, ⟨rfl | ⟨B₀, rfl⟩, _⟩, rfl⟩
      · simp at hneB
      · rw [← hUeq B₀]
        exact B₀.2
    · intro hBℬ
      have hneB : B.Nonempty :=
        Set.nonempty_iff_ne_empty.mpr fun h0 ↦ (isCollection_iff.mp hℬpc.1) (h0 ▸ hBℬ)
      refine ⟨hneB, U ⟨B, hBℬ⟩, ⟨Or.inr ⟨⟨B, hBℬ⟩, rfl⟩, hneB.mono fun x hx ↦ ?_⟩,
        (hUeq ⟨B, hBℬ⟩).symm⟩
      have hx' : x ∈ U ⟨B, hBℬ⟩ ∩ A := by rwa [← hUeq ⟨B, hBℬ⟩]
      exact hx'.1
  have hAne' : (A ∩ regularPointsOf f f.boundarySet).Nonempty := f.regularPoints_eq ▸ hne
  have hAmap' : MapsTo f (A ∩ regularPointsOf f f.boundarySet)
      (A ∩ regularPointsOf f f.boundarySet) :=
    f.regularPoints_eq ▸ hA.mapsTo_inter_regularPoints
  have hUmap' : MapsTo f (Set.univ ∩ regularPointsOf f f.boundarySet)
      (Set.univ ∩ regularPointsOf f f.boundarySet) := by
    simpa only [Set.univ_inter] using mapsTo_regularPointsOf f f.boundarySet
  have h𝒞fin : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet) 𝒞 < ⊤ :=
    (Dynamics.subcoverMincard_mono_subset Set.inter_subset_left 𝒞).trans_lt
      (h𝒞cov.subcoverMincard_lt_top isCompact_univ)
  have hle := coverEntropyOf_pcCap_le (Set.subset_univ A) hAne' hAmap' hUmap' h𝒞fin
  rw [hcap] at hle
  exact (EReal.coe_le_coe_iff.mpr hle).trans (coe_coverEntropyOf_le_entropyOf f _ _ h𝒞cov)

/-- `Lemma \ref{CONJ}` / `Theorem \ref{ENTROPY}(3)` (`main.tex:584-586`), semiconjugacy part:
if `f` is topologically semiconjugate to `g` via `φ`, then
`pcEntropy g Set.univ ≤ pcEntropy f Set.univ`. -/
theorem IsTopSemiConj.pcEntropy_le {a b c d : ℝ} {hab : a < b} {hcd : c < d}
    {f : PcMap hab} {g : PcMap hcd} {φ : Set.Icc a b → Set.Icc c d}
    (hφ : IsTopSemiConj f g φ) :
    pcEntropy g Set.univ ≤ pcEntropy f Set.univ := by
  have hφ' := hφ
  rw [isTopSemiConj_iff] at hφ
  refine iSup₂_le fun ℬ hℬ ↦ ?_
  have hℬ' := isRelOpenCover_iff.mp hℬ
  have hℬpc := isPcCover_iff.mp hℬ'.1
  let 𝒞 : Set (Set (Set.Icc a b)) := Dynamics.coverPreimage φ ℬ
  have h𝒞cov : IsRelOpenCover Set.univ Set.univ 𝒞 := by
    rw [isRelOpenCover_iff, isPcCover_iff, isCollection_iff]
    refine ⟨⟨?_, ?_, fun x _ ↦ ?_⟩, fun C hC ↦ ?_⟩
    · rintro ⟨B, hBℬ, h0⟩
      apply (isCollection_iff.mp hℬpc.1)
      have hB0 : B = ∅ := by
        ext y
        simp only [Set.mem_empty_iff_false, iff_false]
        obtain ⟨x, rfl⟩ := hφ.2.1 y
        intro hyB
        have hx0 : x ∈ φ ⁻¹' B := hyB
        dsimp only at h0
        rw [h0] at hx0
        exact hx0
      rwa [← hB0]
    · obtain ⟨B, hBℬ⟩ := hℬpc.2.1
      exact ⟨φ ⁻¹' B, B, hBℬ, rfl⟩
    · obtain ⟨B, hBℬ, hφxB⟩ := Set.mem_sUnion.mp (hℬpc.2.2 (Set.mem_univ (φ x)))
      exact Set.mem_sUnion.mpr ⟨φ ⁻¹' B, ⟨B, hBℬ, rfl⟩, hφxB⟩
    · rcases hC with ⟨B, hBℬ, rfl⟩
      obtain ⟨U, hUo, hUeq⟩ := hℬ'.2 B hBℬ
      rw [Set.inter_univ] at hUeq
      refine ⟨φ ⁻¹' U, hUo.preimage hφ.1, ?_⟩
      rw [hUeq, Set.inter_univ]
  have hle : pcCoverEntropy g Set.univ ℬ ≤ pcCoverEntropy f Set.univ 𝒞 := by
    have hfne : (Set.univ ∩ regularPointsOf f f.boundarySet).Nonempty := by
      simpa [f.regularPoints_eq] using f.nonempty_regularPoints
    have hgne : (Set.univ ∩ regularPointsOf g g.boundarySet).Nonempty := by
      simpa [g.regularPoints_eq] using g.nonempty_regularPoints
    have hfmap : MapsTo f (Set.univ ∩ regularPointsOf f f.boundarySet)
        (Set.univ ∩ regularPointsOf f f.boundarySet) := by
      simpa using mapsTo_regularPointsOf f f.boundarySet
    have hgmap : MapsTo g (Set.univ ∩ regularPointsOf g g.boundarySet)
        (Set.univ ∩ regularPointsOf g g.boundarySet) := by
      simpa using mapsTo_regularPointsOf g g.boundarySet
    have h𝒞fin : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet) 𝒞 < ⊤ :=
      (Dynamics.subcoverMincard_mono_subset Set.inter_subset_left 𝒞).trans_lt
        (h𝒞cov.subcoverMincard_lt_top isCompact_univ)
    have hℬfin : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf g g.boundarySet) ℬ < ⊤ :=
      (Dynamics.subcoverMincard_mono_subset Set.inter_subset_left ℬ).trans_lt
        (hℬ.subcoverMincard_lt_top isCompact_univ)
    refine le_of_tendsto_of_tendsto (tendsto_coverEntropyOf hgne hgmap hℬfin)
      (tendsto_coverEntropyOf hfne hfmap h𝒞fin) (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have href : Dynamics.IsCoverRefinement (pcDynCover f f.boundarySet 𝒞 (m + 1))
        (Dynamics.coverPreimage φ (pcDynCover g g.boundarySet ℬ (m + 1))) := by
      intro E hE
      rw [pcDynCover_succ_eq_pcBigJoin, mem_pcBigJoin_iff] at hE
      rcases hE with ⟨⟨x₀, hx₀⟩, C, hC, rfl⟩
      choose B₀ hB₀mem hB₀eq using fun j : Fin (m + 1) ↦ (mem_pcPreimage_iff.mp (hC j)).2
      choose A₀ hA₀𝒞 hA₀eq using fun j : Fin (m + 1) ↦ (mem_pcSdiff_iff.mp (hB₀mem j)).2
      choose D₀ hD₀ℬ hD₀eq using fun j : Fin (m + 1) ↦ hA₀𝒞 j
      have hx₀_not : ∀ j < m + 1, f^[j] x₀ ∉ f.boundarySet := fun j hj ↦ by
        have hmem := Set.mem_iInter.mp hx₀ ⟨j, hj⟩
        rw [← hB₀eq ⟨j, hj⟩, ← hA₀eq ⟨j, hj⟩] at hmem
        exact hmem.2
      have hcomm : ∀ x : Set.Icc a b, (∀ j < m + 1, f^[j] x ∉ f.boundarySet) →
          ∀ j < m + 1, φ (f^[j] x) = g^[j] (φ x) ∧ g^[j] (φ x) ∉ g.boundarySet := by
        intro x hx j hj
        have heq : φ (f^[j] x) = g^[j] (φ x) := by
          clear hB₀eq hA₀eq hD₀eq hC hB₀mem hA₀𝒞 hD₀ℬ
          induction j with
          | zero => rfl
          | succ k ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
              hφ.2.2.2 _ (hx k (Nat.lt_of_succ_lt hj)), ih (Nat.lt_of_succ_lt hj)]
        refine ⟨heq, ?_⟩
        rw [← heq]
        intro hbd
        have hmem : f^[j] x ∈ φ ⁻¹' g.boundarySet := hbd
        rw [hφ.2.2.1] at hmem
        exact hx j hj hmem
      let F : Set (Set.Icc c d) :=
        ⋂ j : Fin (m + 1), (g^[j.1]) ⁻¹' (D₀ j \ g.boundarySet)
      have hFmem : F ∈ pcDynCover g g.boundarySet ℬ (m + 1) := by
        rw [pcDynCover_succ_eq_pcBigJoin, mem_pcBigJoin_iff]
        have hFne : F.Nonempty := by
          refine ⟨φ x₀, Set.mem_iInter.mpr fun j ↦ ?_⟩
          have hmem := Set.mem_iInter.mp hx₀ j
          rw [← hB₀eq j, ← hA₀eq j, ← hD₀eq j] at hmem
          obtain ⟨h1, h2⟩ := hcomm x₀ hx₀_not j.1 j.isLt
          exact ⟨by rw [← h1]; exact hmem.1, h2⟩
        refine ⟨hFne, fun j ↦ (g^[j.1]) ⁻¹' (D₀ j \ g.boundarySet), fun j ↦ ?_, rfl⟩
        obtain ⟨y, hy⟩ := hFne
        have hyj : g^[j.1] y ∈ D₀ j \ g.boundarySet := Set.mem_iInter.mp hy j
        exact mem_pcPreimage_iff.mpr ⟨⟨y, hyj⟩, D₀ j \ g.boundarySet,
          mem_pcSdiff_iff.mpr ⟨⟨g^[j.1] y, hyj⟩, D₀ j, hD₀ℬ j, rfl⟩, rfl⟩
      refine ⟨φ ⁻¹' F, ⟨F, hFmem, rfl⟩, fun x hx ↦ Set.mem_iInter.mpr fun j ↦ ?_⟩
      have hx_not : ∀ k < m + 1, f^[k] x ∉ f.boundarySet := fun k hk ↦ by
        have hmem := Set.mem_iInter.mp hx ⟨k, hk⟩
        rw [← hB₀eq ⟨k, hk⟩, ← hA₀eq ⟨k, hk⟩] at hmem
        exact hmem.2
      have hmem := Set.mem_iInter.mp hx j
      rw [← hB₀eq j, ← hA₀eq j, ← hD₀eq j] at hmem
      obtain ⟨h1, h2⟩ := hcomm x hx_not j.1 j.isLt
      exact ⟨by rw [← h1]; exact hmem.1, h2⟩
    have hcard_le :
        Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf g g.boundarySet)
            (pcDynCover g g.boundarySet ℬ (m + 1)) ≤
          Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet)
            (pcDynCover f f.boundarySet 𝒞 (m + 1)) := by
      have himg : φ '' (Set.univ ∩ regularPointsOf f f.boundarySet) =
          Set.univ ∩ regularPointsOf g g.boundarySet := by
        simpa only [Set.univ_inter, f.regularPoints_eq, g.regularPoints_eq] using
          hφ'.image_regularPoints
      rw [← himg, ← Dynamics.subcoverMincard_coverPreimage]
      exact href.subcoverMincard_le _
    have hf_lt : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet)
        (pcDynCover f f.boundarySet 𝒞 (m + 1)) < ⊤ :=
      subcoverMincard_pcDynCover_lt_top_inter hfmap h𝒞fin (m + 1)
    have hg_lt : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf g g.boundarySet)
        (pcDynCover g g.boundarySet ℬ (m + 1)) < ⊤ :=
      hcard_le.trans_lt hf_lt
    have hg_pos : (0 : ℝ) < ((Dynamics.subcoverMincard
        (Set.univ ∩ regularPointsOf g g.boundarySet)
        (pcDynCover g g.boundarySet ℬ (m + 1))).toNat : ℝ) := by
      refine Nat.cast_pos.mpr (ENat.toNat_pos ?_ hg_lt.ne)
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one (Dynamics.one_le_subcoverMincard_iff.mpr hgne))
    exact Real.log_le_log hg_pos (Nat.cast_le.mpr (ENat.toNat_le_toNat hcard_le hf_lt.ne))
  exact (EReal.coe_le_coe_iff.mpr hle).trans (coe_coverEntropyOf_le_entropyOf f _ _ h𝒞cov)

/-- `Lemma \ref{CONJ}` / `Theorem \ref{ENTROPY}(3)` (`main.tex:584-586`), conjugacy part:
if `f` is topologically conjugate to `g` via `φ`, then
`pcEntropy f Set.univ = pcEntropy g Set.univ`. -/
theorem IsTopConj.pcEntropy_eq {a b c d : ℝ} {hab : a < b} {hcd : c < d}
    {f : PcMap hab} {g : PcMap hcd} {φ : Set.Icc a b ≃ₜ Set.Icc c d}
    (hφ : IsTopConj f g φ) :
    pcEntropy f Set.univ = pcEntropy g Set.univ := by
  have hφ_semi : IsTopSemiConj f g φ := (isTopConj_iff).mp hφ
  have hφ_raw := hφ_semi
  rw [isTopSemiConj_iff] at hφ_raw
  have hsymm : IsTopSemiConj g f φ.symm := by
    refine isTopSemiConj_iff.mpr ⟨φ.symm.continuous, φ.symm.surjective, ?_, ?_⟩
    · ext y
      simp only [Set.mem_preimage]
      have h := congrArg (fun S ↦ φ.symm y ∈ S) hφ_raw.2.2.1
      simpa using h.symm
    · intro y hy
      have hx : φ.symm y ∉ f.boundarySet := by
        intro hmem
        have hmem' : φ (φ.symm y) ∈ g.boundarySet := by
          rw [← hφ_raw.2.2.1] at hmem
          exact hmem
        exact hy (by simpa using hmem')
      have heq := hφ_raw.2.2.2 (φ.symm y) hx
      simp only [Homeomorph.apply_symm_apply] at heq
      rw [← heq, φ.symm_apply_apply]
  exact le_antisymm hsymm.pcEntropy_le hφ_semi.pcEntropy_le

/-- `Lemma \ref{ELEMENTARY}` (`main.tex:672-681`): if `p ≥ 1`, `a i n ≥ 1`, and
`log (a i n) / n → L i` for each `i : Fin p`, then `log (∑ i, a i n) / n → max_i L i`. -/
theorem tendsto_log_sum_div {p : ℕ} (hp : 1 ≤ p) (a : Fin p → ℕ → ℝ) (L : Fin p → ℝ)
    (ha : ∀ i n, 1 ≤ a i n)
    (hlim : ∀ i, Tendsto (fun n : ℕ ↦ Real.log (a i n) / (n : ℝ)) atTop (𝓝 (L i))) :
    have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
    Tendsto (fun n : ℕ ↦ Real.log (∑ i : Fin p, a i n) / (n : ℝ)) atTop
      (𝓝 (Finset.univ.sup' Finset.univ_nonempty L)) := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  let M : ℕ → ℝ := fun n ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ a i n
  have hM_le : ∀ n, M n ≤ ∑ i : Fin p, a i n := fun n ↦
    Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
      Finset.single_le_sum (fun j _ ↦ zero_le_one.trans (ha j n)) (Finset.mem_univ i)
  have hsum_le : ∀ n, ∑ i : Fin p, a i n ≤ (p : ℝ) * M n := fun n ↦ by
    calc
      ∑ i : Fin p, a i n ≤ ∑ _i : Fin p, M n :=
        Finset.sum_le_sum fun i _ ↦ Finset.le_sup' (fun j ↦ a j n) (Finset.mem_univ i)
      _ = (p : ℝ) * M n := by simp
  have hM_ge_one : ∀ n, 1 ≤ M n := fun n ↦
    (ha ⟨0, hp⟩ n).trans (Finset.le_sup' (fun j ↦ a j n) (Finset.mem_univ ⟨0, hp⟩))
  have hM_pos : ∀ n, 0 < M n := fun n ↦ zero_lt_one.trans_le (hM_ge_one n)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  let Lmax : ℝ := Finset.univ.sup' Finset.univ_nonempty L
  have hlower_tend :
      Tendsto (fun n : ℕ ↦ Real.log (M n) / (n : ℝ)) atTop (𝓝 Lmax) := by
    refine tendsto_order.2 ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty L
      dsimp only [Lmax] at hr
      rw [hi₀] at hr
      filter_upwards [(tendsto_order.1 (hlim i₀)).1 r hr, eventually_ge_atTop 1] with n hn _
      have hlog : Real.log (a i₀ n) ≤ Real.log (M n) :=
        Real.log_le_log (zero_lt_one.trans_le (ha i₀ n))
          (Finset.le_sup' (fun j ↦ a j n) (Finset.mem_univ i₀))
      exact lt_of_lt_of_le hn (div_le_div_of_nonneg_right hlog (Nat.cast_nonneg n))
    · have hall : ∀ i : Fin p, ∀ᶠ n : ℕ in atTop,
          Real.log (a i n) / (n : ℝ) < r := fun i ↦
        (tendsto_order.1 (hlim i)).2 r (lt_of_le_of_lt
          (Finset.le_sup' L (Finset.mem_univ i)) hr)
      filter_upwards [eventually_all.mpr hall, eventually_ge_atTop 1] with n hn _
      obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ a i n)
      dsimp only [M]
      rw [hi₀]
      exact hn i₀
  have hlogp_zero : Tendsto (fun n : ℕ ↦ Real.log (p : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hupper_tend :
      Tendsto (fun n : ℕ ↦ (Real.log (p : ℝ) + Real.log (M n)) / (n : ℝ)) atTop (𝓝 Lmax) := by
    have hsum := hlogp_zero.add hlower_tend
    rw [zero_add] at hsum
    refine hsum.congr fun n ↦ ?_
    rw [add_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tend hupper_tend ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n _
    exact div_le_div_of_nonneg_right (Real.log_le_log (hM_pos n) (hM_le n)) (Nat.cast_nonneg n)
  · filter_upwards [eventually_ge_atTop 1] with n _
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    rw [← Real.log_mul hp_pos.ne' (hM_pos n).ne']
    exact Real.log_le_log (Finset.sum_pos (fun i _ ↦ zero_lt_one.trans_le (ha i n))
      Finset.univ_nonempty) (hsum_le n)

/-- `Lemma \ref{QUEQUE}` / `Theorem \ref{ENTROPY}(5)` (`main.tex:686-691`): if `[a, b]` is a
finite union of compact `(pseudo-)invariant` sets `A_i` each meeting `f.regularPoints`, then
`pcEntropy f Set.univ = sup_i pcEntropy f (A_i)`. -/
theorem pcEntropy_eq_sup_of_iUnion {a b : ℝ} {hab : a < b} {f : PcMap hab}
    {p : ℕ} (hp : 1 ≤ p) {A : Fin p → Set (Set.Icc a b)}
    (huniv : (⋃ i : Fin p, A i) = Set.univ)
    (hAc : ∀ i, IsCompact (A i))
    (hA : ∀ i, IsInvariantOrPseudoInvariant f (A i))
    (hne : ∀ i, (A i ∩ f.regularPoints).Nonempty) :
    pcEntropy f Set.univ = ⨆ i : Fin p, pcEntropy f (A i) := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  refine le_antisymm ?_ (iSup_le fun i ↦ pcEntropy_le_univ (hAc i) (hA i) (hne i))
  refine iSup₂_le fun 𝒞 h𝒞 ↦ ?_
  have h𝒞' := isRelOpenCover_iff.mp h𝒞
  have h𝒞pc := isPcCover_iff.mp h𝒞'.1
  let aSeq : Fin p → ℕ → ℝ := fun i n ↦
    ((Dynamics.subcoverMincard (A i ∩ f.regularPoints)
      (pcDynCover f f.boundarySet (pcCap 𝒞 (A i)) n)).toNat : ℝ)
  have hAi_cov : ∀ i, IsRelOpenCover (A i) (A i) (pcCap 𝒞 (A i)) := fun i ↦ by
    have hAi_univ : IsRelOpenCover (A i) Set.univ 𝒞 := by
      rw [isRelOpenCover_iff, isPcCover_iff]
      exact ⟨⟨h𝒞pc.1, h𝒞pc.2.1, h𝒞pc.2.2.mono_left (Set.subset_univ (A i))⟩, h𝒞'.2⟩
    exact hAi_univ.pcCap (Set.subset_univ _) ((hne i).mono Set.inter_subset_left)
  have ha_ge : ∀ i n, 1 ≤ aSeq i n := fun i n ↦ by
    have hlt : Dynamics.subcoverMincard (A i ∩ f.regularPoints)
        (pcDynCover f f.boundarySet (pcCap 𝒞 (A i)) n) < ⊤ :=
      subcoverMincard_pcDynCover_lt_top (hAc i) (hA i) (hAi_cov i) n
    exact Nat.one_le_cast.mpr (ENat.toNat_pos
      (ne_of_gt (lt_of_lt_of_le zero_lt_one (Dynamics.one_le_subcoverMincard_iff.mpr (hne i))))
      hlt.ne)
  have hlim : ∀ i, Tendsto (fun n : ℕ ↦ Real.log (aSeq i n) / (n : ℝ)) atTop
      (𝓝 (pcCoverEntropy f (A i) (pcCap 𝒞 (A i)))) := fun i ↦
    tendsto_pcCoverEntropy (hAc i) (hA i) (hne i) (hAi_cov i)
  have hsum_lim := tendsto_log_sum_div hp aSeq (fun i ↦ pcCoverEntropy f (A i) (pcCap 𝒞 (A i)))
    ha_ge hlim
  have hXne : (Set.univ ∩ regularPointsOf f f.boundarySet).Nonempty := by
    simpa [f.regularPoints_eq] using f.nonempty_regularPoints
  have hXmap : MapsTo f (Set.univ ∩ regularPointsOf f f.boundarySet)
      (Set.univ ∩ regularPointsOf f f.boundarySet) := by
    simpa using mapsTo_regularPointsOf f f.boundarySet
  have h𝒞fin : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet) 𝒞 < ⊤ :=
    (Dynamics.subcoverMincard_mono_subset Set.inter_subset_left 𝒞).trans_lt
      (h𝒞.subcoverMincard_lt_top isCompact_univ)
  have hXlim : Tendsto (fun n : ℕ ↦
      Real.log ((Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet)
        (pcDynCover f f.boundarySet 𝒞 n)).toNat : ℝ) / (n : ℝ)) atTop
      (𝓝 (pcCoverEntropy f Set.univ 𝒞)) :=
    tendsto_coverEntropyOf hXne hXmap h𝒞fin
  have hcard_le : ∀ n : ℕ,
      ((Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet)
          (pcDynCover f f.boundarySet 𝒞 n)).toNat : ℝ) ≤
        ∑ i : Fin p, aSeq i n := by
    classical
    intro n
    have hlt_i : ∀ i : Fin p, Dynamics.subcoverMincard (A i ∩ f.regularPoints)
        (pcDynCover f f.boundarySet (pcCap 𝒞 (A i)) n) < ⊤ := fun i ↦
      subcoverMincard_pcDynCover_lt_top (hAc i) (hA i) (hAi_cov i) n
    have hcov_i : ∀ i : Fin p, ∃ G : Finset (Set (Set.Icc a b)),
        (G : Set (Set (Set.Icc a b))) ⊆ pcDynCover f f.boundarySet 𝒞 n ∧
          A i ∩ f.regularPoints ⊆ ⋃ E ∈ G, E ∧
          (G.card : ℝ) = aSeq i n := fun i ↦ by
      have hmap_i : MapsTo f (A i ∩ regularPointsOf f f.boundarySet)
          (A i ∩ regularPointsOf f f.boundarySet) :=
        f.regularPoints_eq ▸ (hA i).mapsTo_inter_regularPoints
      have heq := subcoverMincard_pcDynCover_pcCap hmap_i 𝒞 n
      rw [← f.regularPoints_eq] at heq
      have hlt' : Dynamics.subcoverMincard (A i ∩ f.regularPoints)
          (pcDynCover f f.boundarySet 𝒞 n) < ⊤ := heq ▸ hlt_i i
      obtain ⟨G, hGsub, hGA, hGcard⟩ := (Dynamics.subcoverMincard_finite_iff _ _).mp hlt'
      refine ⟨G, hGsub, hGA, ?_⟩
      have hcast : (G.card : ℕ∞) =
          Dynamics.subcoverMincard (A i ∩ f.regularPoints)
            (pcDynCover f f.boundarySet (pcCap 𝒞 (A i)) n) := hGcard.trans heq.symm
      have hnat : G.card = (Dynamics.subcoverMincard (A i ∩ f.regularPoints)
          (pcDynCover f f.boundarySet (pcCap 𝒞 (A i)) n)).toNat := by
        simpa using congrArg ENat.toNat hcast
      exact congrArg Nat.cast hnat
    choose G hGsub hGA hGcard using hcov_i
    let Gtot : Finset (Set (Set.Icc a b)) := Finset.univ.biUnion G
    have hGtot_sub : (Gtot : Set (Set (Set.Icc a b))) ⊆ pcDynCover f f.boundarySet 𝒞 n := by
      intro E hE
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hE) with ⟨i, _, hEi⟩
      exact hGsub i hEi
    have hGtot_cov : Set.univ ∩ regularPointsOf f f.boundarySet ⊆ ⋃ E ∈ Gtot, E := by
      intro x ⟨hxU, hxreg⟩
      have hxu : x ∈ ⋃ i : Fin p, A i := huniv.symm ▸ hxU
      rcases Set.mem_iUnion.mp hxu with ⟨i, hxAi⟩
      have hxreg' : x ∈ f.regularPoints := f.regularPoints_eq.symm ▸ hxreg
      obtain ⟨E, hEi, hxE⟩ := Set.mem_iUnion₂.mp (hGA i ⟨hxAi, hxreg'⟩)
      exact Set.mem_iUnion₂.mpr ⟨E, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hEi⟩, hxE⟩
    have hle_Gtot := Dynamics.subcoverMincard_le_card hGtot_sub hGtot_cov
    have hnat_le : (Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet)
        (pcDynCover f f.boundarySet 𝒞 n)).toNat ≤ Gtot.card :=
      ENat.toNat_le_of_le_natCast hle_Gtot
    calc
      ((Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet)
          (pcDynCover f f.boundarySet 𝒞 n)).toNat : ℝ) ≤ (Gtot.card : ℝ) :=
        Nat.cast_le.mpr hnat_le
      _ ≤ (∑ i : Fin p, (G i).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le : Gtot.card ≤ ∑ i : Fin p, (G i).card)
      _ = ∑ i : Fin p, aSeq i n := by simp [hGcard]
  have hle_sup : pcCoverEntropy f Set.univ 𝒞 ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ pcCoverEntropy f (A i) (pcCap 𝒞 (A i))) := by
    refine le_of_tendsto_of_tendsto hXlim hsum_lim (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    have hX_lt : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet)
        (pcDynCover f f.boundarySet 𝒞 n) < ⊤ :=
      subcoverMincard_pcDynCover_lt_top_inter hXmap h𝒞fin n
    have hpos : (0 : ℝ) < ((Dynamics.subcoverMincard
        (Set.univ ∩ regularPointsOf f f.boundarySet)
        (pcDynCover f f.boundarySet 𝒞 n)).toNat : ℝ) := by
      refine Nat.cast_pos.mpr (ENat.toNat_pos ?_ hX_lt.ne)
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one (Dynamics.one_le_subcoverMincard_iff.mpr hXne))
    exact Real.log_le_log hpos (hcard_le n)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i ↦ pcCoverEntropy f (A i) (pcCap 𝒞 (A i)))
  rw [hi₀] at hle_sup
  exact (EReal.coe_le_coe_iff.mpr hle_sup).trans
    ((coe_coverEntropyOf_le_entropyOf f f.boundarySet (A i₀) (hAi_cov i₀)).trans
      (le_iSup (fun i ↦ pcEntropy f (A i)) i₀))

/-- `Lemma \ref{LEBESGUE}` (`main.tex:711-713`): Lebesgue number lemma for a compact subset
`A ⊆ Set.Icc a b` and an `X`-open cover `𝒞` of `A`. -/
theorem exists_lebesgue_number_relOpenCover {α : Type*} [PseudoMetricSpace α] {A : Set α}
    (hAc : IsCompact A) {𝒞 : Set (Set α)} (h𝒞 : IsRelOpenCover A Set.univ 𝒞) :
    ∃ δ > 0, ∀ x ∈ A, ∃ C ∈ 𝒞, Metric.ball x δ ⊆ C := by
  have h𝒞' := isRelOpenCover_iff.mp h𝒞
  have h𝒞pc := isPcCover_iff.mp h𝒞'.1
  have hopen : ∀ C ∈ 𝒞, IsOpen C := (isRelOpenCover_univ_iff.mp h𝒞).2
  exact lebesgue_number_lemma_of_metric_sUnion hAc hopen h𝒞pc.2.2

/-- `Lemma \ref{CKCK}` / `Theorem \ref{ENTROPY}(6)` (`main.tex:717-723`): if `𝒞_k` is a sequence
of `X`-open covers with `coverDiam (𝒞_k) → 0`, then `pcCoverEntropy f Set.univ (𝒞_k)` converges
to `pcEntropy f Set.univ` in `EReal` (handling both finite entropy and `⊤`). -/
theorem tendsto_pcCoverEntropy_of_tendsto_coverDiam {a b : ℝ} {hab : a < b} (f : PcMap hab)
    {𝒞 : ℕ → Set (Set (Set.Icc a b))}
    (h𝒞 : ∀ k, IsRelOpenCover Set.univ Set.univ (𝒞 k))
    (hdiam : Tendsto (fun k ↦ coverDiam (𝒞 k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ((pcCoverEntropy f Set.univ (𝒞 k) : ℝ) : EReal)) atTop
      (𝓝 (pcEntropy f Set.univ)) := by
  have hle_all : ∀ k, ((pcCoverEntropy f Set.univ (𝒞 k) : ℝ) : EReal) ≤ pcEntropy f Set.univ :=
    fun k ↦ coe_coverEntropyOf_le_entropyOf f f.boundarySet Set.univ (h𝒞 k)
  have href_event : ∀ 𝒰 : Set (Set (Set.Icc a b)), IsRelOpenCover Set.univ Set.univ 𝒰 →
      ∀ᶠ k in atTop, pcCoverEntropy f Set.univ 𝒰 ≤ pcCoverEntropy f Set.univ (𝒞 k) := by
    intro 𝒰 h𝒰
    obtain ⟨δ, hδ, hleb⟩ := exists_lebesgue_number_relOpenCover isCompact_univ h𝒰
    have hsmall : ∀ᶠ k in atTop, coverDiam (𝒞 k) < δ :=
      (tendsto_order.1 hdiam).2 δ hδ
    have hne : (Set.univ ∩ regularPointsOf f f.boundarySet).Nonempty := by
      simpa [f.regularPoints_eq] using f.nonempty_regularPoints
    have hmap : MapsTo f (Set.univ ∩ regularPointsOf f f.boundarySet)
        (Set.univ ∩ regularPointsOf f f.boundarySet) := by
      simpa using mapsTo_regularPointsOf f f.boundarySet
    have h𝒰fin : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet) 𝒰 < ⊤ :=
      (Dynamics.subcoverMincard_mono_subset Set.inter_subset_left 𝒰).trans_lt
        (h𝒰.subcoverMincard_lt_top isCompact_univ)
    filter_upwards [hsmall] with k hk
    have href : Dynamics.IsCoverRefinement (𝒞 k) 𝒰 := by
      intro D hD
      have h𝒞kpc := isPcCover_iff.mp (isRelOpenCover_iff.mp (h𝒞 k)).1
      have hDne : D.Nonempty :=
        Set.nonempty_iff_ne_empty.mpr fun h0 ↦ (isCollection_iff.mp h𝒞kpc.1) (h0 ▸ hD)
      obtain ⟨x, hxD⟩ := hDne
      obtain ⟨U, hU𝒰, hball⟩ := hleb x (Set.mem_univ x)
      refine ⟨U, hU𝒰, fun y hyD ↦ hball ?_⟩
      rw [Metric.mem_ball]
      have hdist : dist y x ≤ Metric.diam D :=
        Metric.dist_le_diam_of_mem
          (Bornology.IsBounded.subset isCompact_univ.isBounded (Set.subset_univ D)) hyD hxD
      exact hdist.trans_lt ((diam_le_coverDiam hD).trans_lt hk)
    have h𝒞fin : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet)
        (𝒞 k) < ⊤ :=
      (Dynamics.subcoverMincard_mono_subset Set.inter_subset_left (𝒞 k)).trans_lt
        ((h𝒞 k).subcoverMincard_lt_top isCompact_univ)
    exact coverEntropyOf_le_of_isCoverRefinement hne hmap h𝒰fin h𝒞fin href
  refine tendsto_order.2 ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · obtain ⟨𝒰, h𝒰, h𝒰gt⟩ : ∃ 𝒰 : Set (Set (Set.Icc a b)),
        IsRelOpenCover Set.univ Set.univ 𝒰 ∧
          r < ((pcCoverEntropy f Set.univ 𝒰 : ℝ) : EReal) := by
      by_contra! hle
      exact absurd (iSup₂_le hle) hr.not_ge
    filter_upwards [href_event 𝒰 h𝒰] with k hk
    exact lt_of_lt_of_le h𝒰gt (EReal.coe_le_coe_iff.mpr hk)
  · exact Filter.Eventually.of_forall fun k ↦ lt_of_le_of_lt (hle_all k) hr

/-- `Lemma \ref{CKCK}(a)` (`main.tex:720`): when `pcEntropy f Set.univ < ⊤`,
`pcCoverEntropy f Set.univ (𝒞 k) → (pcEntropy f Set.univ).toReal`. -/
theorem tendsto_pcCoverEntropy_real_of_lt_top {a b : ℝ} {hab : a < b} (f : PcMap hab)
    (hfin : pcEntropy f Set.univ < ⊤) {𝒞 : ℕ → Set (Set (Set.Icc a b))}
    (h𝒞 : ∀ k, IsRelOpenCover Set.univ Set.univ (𝒞 k))
    (hdiam : Tendsto (fun k ↦ coverDiam (𝒞 k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ pcCoverEntropy f Set.univ (𝒞 k)) atTop
      (𝓝 (pcEntropy f Set.univ).toReal) := by
  have ht := tendsto_pcCoverEntropy_of_tendsto_coverDiam f h𝒞 hdiam
  have hneU : (Set.univ : Set (Set.Icc a b)).Nonempty :=
    ⟨PcMap.leftEnd (hab := hab), Set.mem_univ _⟩
  have hbot : ⊥ < pcEntropy f Set.univ :=
    lt_of_lt_of_le (by simp) (pcEntropy_nonneg f hneU)
  have hcoe : ((pcEntropy f Set.univ).toReal : EReal) = pcEntropy f Set.univ :=
    EReal.coe_toReal hfin.ne hbot.ne'
  rw [← hcoe] at ht
  exact EReal.tendsto_coe.mp ht

/-- `Lemma \ref{CKCK}(b)` (`main.tex:721`): when `pcEntropy f Set.univ = ⊤`,
`pcCoverEntropy f Set.univ (𝒞 k) → ∞`. -/
theorem tendsto_pcCoverEntropy_atTop_of_eq_top {a b : ℝ} {hab : a < b} (f : PcMap hab)
    (htop : pcEntropy f Set.univ = ⊤) {𝒞 : ℕ → Set (Set (Set.Icc a b))}
    (h𝒞 : ∀ k, IsRelOpenCover Set.univ Set.univ (𝒞 k))
    (hdiam : Tendsto (fun k ↦ coverDiam (𝒞 k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ pcCoverEntropy f Set.univ (𝒞 k)) atTop atTop := by
  have ht := tendsto_pcCoverEntropy_of_tendsto_coverDiam f h𝒞 hdiam
  rw [htop] at ht
  refine tendsto_atTop.mpr fun B ↦ ?_
  filter_upwards [(tendsto_order.1 ht).1 (B : EReal) (EReal.coe_lt_top B)] with k hk
  exact (EReal.coe_lt_coe_iff.mp hk).le

end EntropyPropertiesSection6

end Papers.arxiv_2404_10867
