module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Szewczak, Tomasz Weiss, Lyubomyr
   Zdomskyy, "Small Hurewicz and Menger sets which have large continuous images",
   arXiv:2406.12609, https://arxiv.org/abs/2406.12609, DOI:
   https://doi.org/10.1016/j.apal.2026.103746. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12609.CoveringFoundations

import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.Ordinal
import TauCeti.SetTheory.Descriptive.PerfectSet
import TauCeti.Topology.Baire.Perfect

/-!
# Menger Totally Imperfect Sets with Large Continuous Images

This module formalizes Section 3 ("Menger sets") of Piotr Szewczak, Tomasz Weiss, and Lyubomyr
Zdomskyy, *"Small Hurewicz and Menger sets which have large continuous images"*
(`arXiv:2406.12609`), proved in Lean with standard axioms.

Under the cardinal assumption $\mathrm{cov}(\mathcal{M}) = \mathfrak{c}$ (in particular under the
Continuum Hypothesis $\mathfrak{c} = \aleph_1$), we construct a Menger totally imperfect subset
$X \subseteq 2^\omega \times 2^\omega$ whose projection onto the first coordinate is all of
$2^\omega$. Transferring to Cantor space $2^\omega$, we obtain Menger totally imperfect subsets of
$2^\omega \times 2^\omega$ and $2^\omega$ that admit continuous surjections onto $2^\omega$ and
therefore fail the selection principle $\mathsf{S}_1(\Gamma, \mathcal{O})$.

## Main declarations

- `Papers.arxiv_2406_12609.covMeager_le_dominatingNumber`,
  `Papers.arxiv_2406_12609.covMeager_eq_continuum_of_continuum_eq_aleph_one`:
  Cichoń's inequality $\mathrm{cov}(\mathcal{M}) \le \mathfrak{d}$ on `ℕ → Bool` and consistency /
  non-vacuity of $\mathrm{cov}(\mathcal{M}) = \mathfrak{c}$ from $\mathfrak{c} = \aleph_1$.
- `Papers.arxiv_2406_12609.IsDenseFiberGdelta`:
  the class $\mathcal{G}$ of $G_\delta$-subsets $G \subseteq 2^\omega \times 2^\omega$ whose
  vertical fibers $G|_x$ are dense in $2^\omega$ for all $x \in 2^\omega$, together with residual
  vertical-fiber lemmas and benchmark witnesses.
- `Papers.arxiv_2406_12609.exists_isSigmaCompact_disjoint_iUnion_dense_verticalSlice`:
  for any sequence $(M_n)_{n \in \mathbb{N}}$ of closed subsets of $2^\omega \times 2^\omega$ with
  nowhere dense vertical fibers $M_n|_x$, existence of a $\sigma$-compact subset
  $D \subseteq 2^\omega \times 2^\omega$ disjoint from $\bigcup_{n \in \mathbb{N}} M_n$ with dense
  vertical fibers $D|_x$.
- `Papers.arxiv_2406_12609.exists_finite_subfamilies_isDenseFiberGdelta`:
  finite-selection lemma preserving membership in $\mathcal{G}$ for open-cover sequences of Menger
  subsets $X \subseteq 2^\omega \times 2^\omega$.
- `Papers.arxiv_2406_12609.exists_isMengerSet_isTotallyImperfect_fst_image_eq_univ`:
  assuming $\mathrm{cov}(\mathcal{M}) = \mathfrak{c}$, existence of a Menger totally imperfect set
  $X \subseteq 2^\omega \times 2^\omega$ with $\pi[X] = 2^\omega$.
- `Papers.arxiv_2406_12609.exists_cantorSquare_isMengerSet_isTotallyImperfect_not_isS1GammaO`,
  `Papers.arxiv_2406_12609.exists_cantor_isMengerSet_isTotallyImperfect_continuousOn_surjective`,
  `Papers.arxiv_2406_12609.exists_cantor_isMengerSet_isTotallyImperfect_not_isS1GammaO`,
  `Papers.arxiv_2406_12609.exists_isMengerSet_isTotallyImperfect_fst_image_eq_univ_of_ch`,
  `Papers.arxiv_2406_12609.exists_cantor_isMengerSet_isTotallyImperfect_not_isS1GammaO_of_ch`:
  separation of the Menger property from $\mathsf{S}_1(\Gamma, \mathcal{O})$ among totally
  imperfect subsets of $2^\omega \times 2^\omega$ and $2^\omega$ under
  $\mathrm{cov}(\mathcal{M}) = \mathfrak{c}$ and under $\mathfrak{c} = \aleph_1$.

## Source correspondence

- `SmallHM_final.tex`, lines 391–394 and lines 423–488:
  `exists_isMengerSet_isTotallyImperfect_fst_image_eq_univ`.
- `SmallHM_final.tex`, lines 396–406:
  `exists_isSigmaCompact_disjoint_iUnion_dense_verticalSlice` (generalizing by dropping the
  unneeded monotonicity assumption on $(M_n)$, matching its direct application in
  `\label{lem:men}`).
- `SmallHM_final.tex`, line 408 ($\mathcal{G}$): `IsDenseFiberGdelta`.
- `SmallHM_final.tex`, lines 410–419:
  `exists_finite_subfamilies_isDenseFiberGdelta`.
- `SmallHM_final.tex`, line 453 ($\mathrm{cov}(\mathcal{M}) \le \mathfrak{d}$):
  `covMeager_le_dominatingNumber`.
- `SmallHM_final.tex`, lines 490–493 (unlabelled Corollary) and line 47:
  `exists_cantorSquare_isMengerSet_isTotallyImperfect_not_isS1GammaO`,
  `exists_cantor_isMengerSet_isTotallyImperfect_continuousOn_surjective`,
  `exists_cantor_isMengerSet_isTotallyImperfect_not_isS1GammaO`,
  `covMeager_eq_continuum_of_continuum_eq_aleph_one`,
  `exists_isMengerSet_isTotallyImperfect_fst_image_eq_univ_of_ch`,
  `exists_cantor_isMengerSet_isTotallyImperfect_not_isS1GammaO_of_ch`.

## Formalization Notes

None.
-/

public section

open Filter Function Set TopologicalSpace
open scoped Cardinal Topology

namespace Papers.arxiv_2406_12609

/-! ### 1. Cichoń's inequality $\mathrm{cov}(\mathcal{M}) \le \mathfrak{d}$ and CH non-vacuity -/

private def eventuallyTrueCantor : Set (ℕ → Bool) :=
  {x : ℕ → Bool | ∃ k₀ : ℕ, ∀ m ≥ k₀, x m = true}

private lemma countable_eventuallyTrueCantor : eventuallyTrueCantor.Countable := by
  let padTrue : List Bool → ℕ → Bool := fun w ↦ PiNat.prependWord w (fun _ ↦ true)
  refine (countable_range padTrue).mono fun x ⟨k₀, hxk₀⟩ ↦ ?_
  let w : List Bool := List.ofFn fun i : Fin k₀ ↦ x i
  refine ⟨w, funext fun m ↦ ?_⟩
  have hlen : w.length = k₀ := List.length_ofFn
  rcases lt_or_ge m k₀ with hlt | hge
  · change PiNat.prependWord w (fun _ ↦ true) m = x m
    rw [PiNat.prependWord_apply_of_lt (hlen ▸ hlt)]
    simp [w]
  · change PiNat.prependWord w (fun _ ↦ true) m = x m
    rw [PiNat.prependWord_apply_of_le (hlen ▸ hge), hxk₀ m hge]

private def blockFalseClosed (N₀ : ℕ) (f : ℕ → ℕ) : Set (ℕ → Bool) :=
  {x : ℕ → Bool | ∀ n ≥ N₀, ∃ m ∈ Finset.Icc n (max n (f n)), x m = false}

private lemma isClosed_blockFalseClosed (N₀ : ℕ) (f : ℕ → ℕ) :
    IsClosed (blockFalseClosed N₀ f) := by
  have heq : blockFalseClosed N₀ f =
      ⋂ n : {n : ℕ // N₀ ≤ n},
        ⋃ m ∈ Finset.Icc n.1 (max n.1 (f n.1)), {x : ℕ → Bool | x m = false} := by
    ext x
    simp [blockFalseClosed]
  rw [heq]
  exact isClosed_iInter fun n ↦ (Finset.finite_toSet _).isClosed_biUnion fun m _ ↦
    isClosed_singleton.preimage (continuous_apply m)

private lemma isNowhereDense_blockFalseClosed (N₀ : ℕ) (f : ℕ → ℕ) :
    IsNowhereDense (blockFalseClosed N₀ f) := by
  refine (isClosed_blockFalseClosed N₀ f).isNowhereDense_iff.mpr ?_
  rw [eq_empty_iff_forall_notMem]
  intro x₀ hx₀
  obtain ⟨V, ⟨z, k, rfl⟩, hx₀V, hVsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders fun _ : ℕ ↦ Bool).exists_subset_of_mem_open
      hx₀ isOpen_interior
  have hcyl_eq : PiNat.cylinder z k = PiNat.cylinder x₀ k :=
    (PiNat.mem_cylinder_iff_eq.mp hx₀V).symm
  let y : ℕ → Bool := fun m ↦ if m < k then x₀ m else true
  have hy_cyl : y ∈ PiNat.cylinder z k := by
    rw [hcyl_eq, PiNat.mem_cylinder_iff]
    intro m hm
    simp [y, hm]
  have hy_mem : y ∈ blockFalseClosed N₀ f := interior_subset (hVsub hy_cyl)
  obtain ⟨m, hm_Icc, hym⟩ := hy_mem (max N₀ k) (le_max_left N₀ k)
  have hmk : k ≤ m := (le_max_right N₀ k).trans (Finset.mem_Icc.mp hm_Icc).1
  have hy_true : y m = true := by simp [y, Nat.not_lt.mpr hmk]
  exact Bool.false_ne_true (hym.symm.trans hy_true)

private lemma isMeagre_iUnion_blockFalseClosed (f : ℕ → ℕ) :
    IsMeagre (⋃ N₀ : ℕ, blockFalseClosed N₀ f) :=
  isMeagre_iUnion fun N₀ ↦ (isNowhereDense_blockFalseClosed N₀ f).isMeagre

/-- Cichoń's inequality $\mathrm{cov}(\mathcal{M}) \le \mathfrak{d}$: the covering number of the
meager ideal on Cantor space `ℕ → Bool` is at most the dominating number on `ℕ → ℕ`. -/
theorem covMeager_le_dominatingNumber : covMeager ≤ dominatingNumber := by
  classical
  obtain ⟨ℱ, hℱ_dom, hℱ_card⟩ := exists_isDominatingSeq_card_eq
  let C : (ℕ → ℕ) → Set (ℕ → Bool) := fun f ↦ ⋃ N₀ : ℕ, blockFalseClosed N₀ f
  let 𝒜 : Set (Set (ℕ → Bool)) := insert eventuallyTrueCantor (C '' ℱ)
  have hmeag : ∀ M ∈ 𝒜, IsMeagre M := by
    intro M hM
    rcases mem_insert_iff.mp hM with rfl | ⟨f, _, rfl⟩
    · exact countable_eventuallyTrueCantor.isMeagre
    · exact isMeagre_iUnion_blockFalseClosed f
  have hcov : ⋃₀ 𝒜 = Set.univ := by
    refine eq_univ_iff_forall.mpr fun x ↦ ?_
    by_cases hxZ : x ∈ eventuallyTrueCantor
    · exact mem_sUnion.mpr ⟨eventuallyTrueCantor, mem_insert _ _, hxZ⟩
    · have hex : ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧ x m = false := fun n ↦ by
        simp only [eventuallyTrueCantor, mem_ofPred_eq] at hxZ
        push Not at hxZ
        obtain ⟨m, hnm, hxm⟩ := hxZ n
        exact ⟨m, hnm, Bool.eq_false_iff.mpr hxm⟩
      let g : ℕ → ℕ := fun n ↦ Nat.find (hex n)
      obtain ⟨f, hfℱ, hfg⟩ := Topology.isDominatingSeq_iff.mp hℱ_dom g
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hfg
      refine mem_sUnion.mpr ⟨C f, mem_insert_of_mem _ ⟨f, hfℱ, rfl⟩,
        mem_iUnion.mpr ⟨N₀, fun n hn ↦ ?_⟩⟩
      have hspec := Nat.find_spec (hex n)
      have hlt : g n < f n := hN₀ n hn
      exact ⟨g n, Finset.mem_Icc.mpr ⟨hspec.1, hlt.le.trans (le_max_right n (f n))⟩, hspec.2⟩
  have hdom_inf : ℵ₀ ≤ dominatingNumber :=
    Cardinal.aleph0_lt_aleph_one.le.trans aleph_one_le_dominatingNumber
  calc
    covMeager ≤ #𝒜 := covMeager_le_of_sUnion_eq_univ hmeag hcov
    _ ≤ #(C '' ℱ) + 1 := Cardinal.mk_insert_le
    _ ≤ #ℱ + 1 := add_le_add Cardinal.mk_image_le le_rfl
    _ = dominatingNumber + 1 := by rw [hℱ_card]
    _ = dominatingNumber := Cardinal.add_one_of_aleph0_le hdom_inf

/-- Non-vacuity of $\mathrm{cov}(\mathcal{M}) = \mathfrak{c}$ under the Continuum Hypothesis
$\mathfrak{c} = \aleph_1$. -/
theorem covMeager_eq_continuum_of_continuum_eq_aleph_one
    (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    covMeager = 𝔠 :=
  le_antisymm covMeager_le_continuum (by rw [hCH]; exact aleph_one_le_covMeager)

/-! ### 2. Dense-fiber $\sigma$-compact avoidance and Menger selection in $\mathcal{G}$ -/

/-- A subset $G \subseteq 2^\omega \times 2^\omega$ belongs to the **dense-fiber $G_\delta$ class**
($\mathcal{G}$) if $G$ is a $G_\delta$-set and every vertical fiber $G|_x$ is dense in $2^\omega$.
-/
def IsDenseFiberGdelta (G : Set ((ℕ → Bool) × (ℕ → Bool))) : Prop :=
  IsGδ G ∧ ∀ x : ℕ → Bool, Dense (verticalSlice G x)

/-- Definitional unfolding of `IsDenseFiberGdelta`. -/
theorem isDenseFiberGdelta_def (G : Set ((ℕ → Bool) × (ℕ → Bool))) :
    IsDenseFiberGdelta G = (IsGδ G ∧ ∀ x : ℕ → Bool, Dense (verticalSlice G x)) := by
  rfl

/-- Logical characterization of `IsDenseFiberGdelta`. -/
@[simp, grind =]
theorem isDenseFiberGdelta_iff {G : Set ((ℕ → Bool) × (ℕ → Bool))} :
    IsDenseFiberGdelta G ↔ IsGδ G ∧ ∀ x : ℕ → Bool, Dense (verticalSlice G x) := by
  rfl

/-- Every set in `IsDenseFiberGdelta` is a $G_\delta$-set. -/
theorem IsDenseFiberGdelta.isGδ {G : Set ((ℕ → Bool) × (ℕ → Bool))}
    (hG : IsDenseFiberGdelta G) : IsGδ G := by
  exact hG.1

/-- Every vertical fiber of a set in `IsDenseFiberGdelta` is dense in `ℕ → Bool`. -/
theorem IsDenseFiberGdelta.dense_verticalSlice {G : Set ((ℕ → Bool) × (ℕ → Bool))}
    (hG : IsDenseFiberGdelta G) (x : ℕ → Bool) : Dense (verticalSlice G x) := by
  exact hG.2 x

/-- Every vertical fiber of a set in `IsDenseFiberGdelta` is residual (comeager) in `ℕ → Bool`. -/
theorem IsDenseFiberGdelta.verticalSlice_mem_residual {G : Set ((ℕ → Bool) × (ℕ → Bool))}
    (hG : IsDenseFiberGdelta G) (x : ℕ → Bool) :
    verticalSlice G x ∈ residual (ℕ → Bool) :=
  residual_of_dense_Gδ (isGδ_verticalSlice hG.isGδ x) (hG.dense_verticalSlice x)

/-- Full Cantor square `Set.univ` belongs to `IsDenseFiberGdelta`. -/
theorem isDenseFiberGdelta_univ :
    IsDenseFiberGdelta (Set.univ : Set ((ℕ → Bool) × (ℕ → Bool))) := by
  exact ⟨IsGδ.univ, fun x ↦ by rw [verticalSlice_univ]; exact dense_univ⟩

/-- The empty subset of `2^\omega × 2^\omega` does not belong to `IsDenseFiberGdelta`. -/
theorem not_isDenseFiberGdelta_empty :
    ¬ IsDenseFiberGdelta (∅ : Set ((ℕ → Bool) × (ℕ → Bool))) := fun h ↦ by
  have hd := h.dense_verticalSlice (fun _ ↦ false)
  rw [verticalSlice_empty] at hd
  exact (not_nonempty_empty : ¬ (∅ : Set (ℕ → Bool)).Nonempty) hd.nonempty

private lemma exists_wordCylinder_subset_open {O : Set (ℕ → Bool)} (hO : IsOpen O)
    {x : ℕ → Bool} (hx : x ∈ O) :
    ∃ w : List Bool, x ∈ PiNat.wordCylinder w ∧ PiNat.wordCylinder w ⊆ O := by
  obtain ⟨V, ⟨z, m, rfl⟩, hxV, hVO⟩ :=
    (PiNat.isTopologicalBasis_cylinders fun _ : ℕ ↦ Bool).exists_subset_of_mem_open hx hO
  refine ⟨(PiNat.res x m).reverse, ?_, ?_⟩
  · rw [PiNat.wordCylinder_reverse_res]
    exact PiNat.self_mem_cylinder x m
  · rw [PiNat.wordCylinder_reverse_res, PiNat.mem_cylinder_iff_eq.mp hxV]
    exact hVO

private lemma exists_clopen_subset_sdiff_verticalSlice_nonempty
    {A M : Set ((ℕ → Bool) × (ℕ → Bool))} (hA : IsClopen A)
    (hA_ne : ∀ x : ℕ → Bool, (verticalSlice A x).Nonempty) (hM_closed : IsClosed M)
    (hM_nd : ∀ x : ℕ → Bool, IsNowhereDense (verticalSlice M x)) :
    ∃ B : Set ((ℕ → Bool) × (ℕ → Bool)),
      IsClopen B ∧ B ⊆ A \ M ∧ ∀ x : ℕ → Bool, (verticalSlice B x).Nonempty := by
  classical
  have hex_rect : ∀ x : ℕ → Bool,
      ∃ u v : List Bool, x ∈ PiNat.wordCylinder u ∧
        PiNat.wordCylinder u ×ˢ PiNat.wordCylinder v ⊆ A \ M := fun x ↦ by
    have hMc_dense : Dense (verticalSlice M x)ᶜ := by
      rw [dense_iff_closure_eq, closure_compl,
        (isClosed_verticalSlice hM_closed x).isNowhereDense_iff.mp (hM_nd x), compl_empty]
    obtain ⟨y, hyA, hyMc⟩ := hMc_dense.inter_open_nonempty (verticalSlice A x)
      (isOpen_verticalSlice hA.isOpen x) (hA_ne x)
    have hxy : (x, y) ∈ A \ M := ⟨hyA, hyMc⟩
    obtain ⟨U₁, U₂, hU₁, hU₂, hxU₁, hyU₂, hprod⟩ :=
      isOpen_prod_iff.mp (hA.isOpen.sdiff hM_closed) x y hxy
    obtain ⟨u, hxu, huU₁⟩ := exists_wordCylinder_subset_open hU₁ hxU₁
    obtain ⟨v, _, hvU₂⟩ := exists_wordCylinder_subset_open hU₂ hyU₂
    exact ⟨u, v, hxu, (prod_mono huU₁ hvU₂).trans hprod⟩
  choose u v hxu huv_sub using hex_rect
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ PiNat.wordCylinder (u x))
    (fun x ↦ PiNat.isOpen_wordCylinder (u x)) fun x _ ↦ mem_iUnion.mpr ⟨x, hxu x⟩
  let B : Set ((ℕ → Bool) × (ℕ → Bool)) :=
    ⋃ x ∈ t, PiNat.wordCylinder (u x) ×ˢ PiNat.wordCylinder (v x)
  have hB_clopen : IsClopen B :=
    ⟨t.finite_toSet.isClosed_biUnion fun x _ ↦
      (PiNat.isClosed_wordCylinder (u x)).prod (PiNat.isClosed_wordCylinder (v x)),
     isOpen_biUnion fun x _ ↦
      (PiNat.isOpen_wordCylinder (u x)).prod (PiNat.isOpen_wordCylinder (v x))⟩
  refine ⟨B, hB_clopen, iUnion₂_subset fun x _ ↦ huv_sub x, fun z ↦ ?_⟩
  rcases mem_iUnion₂.mp (ht_cov (mem_univ z)) with ⟨x, hxt, hzu⟩
  obtain ⟨q, hqv⟩ := PiNat.wordCylinder_nonempty (v x)
  exact ⟨q, mem_biUnion hxt ⟨hzu, hqv⟩⟩

private lemma exists_isCompact_subset_univ_prod_wordCylinder (v : List Bool)
    {M : ℕ → Set ((ℕ → Bool) × (ℕ → Bool))} (hM_closed : ∀ n, IsClosed (M n))
    (hM_nd : ∀ (n : ℕ) (x : ℕ → Bool), IsNowhereDense (verticalSlice (M n) x)) :
    ∃ K : Set ((ℕ → Bool) × (ℕ → Bool)),
      IsCompact K ∧ K ⊆ Set.univ ×ˢ PiNat.wordCylinder v ∧ Disjoint K (⋃ n, M n) ∧
      ∀ x : ℕ → Bool, (verticalSlice K x).Nonempty := by
  classical
  let ClopProj := {A : Set ((ℕ → Bool) × (ℕ → Bool)) //
    IsClopen A ∧ ∀ x : ℕ → Bool, (verticalSlice A x).Nonempty}
  let init : ClopProj :=
    ⟨Set.univ ×ˢ PiNat.wordCylinder v, isClopen_univ.prod (PiNat.isClopen_wordCylinder v),
      fun _ ↦ by
        obtain ⟨q, hq⟩ := PiNat.wordCylinder_nonempty v
        exact ⟨q, trivial, hq⟩⟩
  let nextStep (n : ℕ) (prev : ClopProj) : ClopProj :=
    let h := exists_clopen_subset_sdiff_verticalSlice_nonempty prev.2.1 prev.2.2
      (hM_closed n) (hM_nd n)
    ⟨h.choose, h.choose_spec.1, h.choose_spec.2.2⟩
  let seq : ℕ → ClopProj := Nat.rec init nextStep
  have hseq_sub : ∀ n : ℕ, (seq (n + 1)).1 ⊆ (seq n).1 \ M n := fun n ↦
    (exists_clopen_subset_sdiff_verticalSlice_nonempty (seq n).2.1 (seq n).2.2
      (hM_closed n) (hM_nd n)).choose_spec.2.1
  let K : Set ((ℕ → Bool) × (ℕ → Bool)) := ⋂ n : ℕ, (seq n).1
  have hK_closed : IsClosed K := isClosed_iInter fun n ↦ (seq n).2.1.isClosed
  refine ⟨K, hK_closed.isCompact, iInter_subset (fun n ↦ (seq n).1) 0, ?_, fun x ↦ ?_⟩
  · refine disjoint_iUnion_right.mpr fun n ↦ disjoint_left.mpr fun p hpK hpMn ↦ ?_
    exact (hseq_sub n (mem_iInter.mp hpK (n + 1))).2 hpMn
  · rw [verticalSlice_iInter]
    exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ verticalSlice (seq n).1 x)
      (fun n y hy ↦ (hseq_sub n hy).1)
      (fun n ↦ (seq n).2.2 x)
      (isClosed_verticalSlice (seq 0).2.1.isClosed x).isCompact
      (fun n ↦ isClosed_verticalSlice (seq n).2.1.isClosed x)

/-- For any sequence $(M_n)_{n \in \mathbb{N}}$ of closed subsets of $2^\omega \times 2^\omega$
whose vertical fibers $M_n|_x$ are nowhere dense in $2^\omega$ for all $n \in \mathbb{N}$ and
$x \in 2^\omega$ (in particular for any increasing sequence of such closed sets), there exists a
$\sigma$-compact subset $D \subseteq 2^\omega \times 2^\omega$ disjoint from
$\bigcup_{n \in \mathbb{N}} M_n$ whose vertical fibers $D|_x$ are dense in $2^\omega$ for all
$x \in 2^\omega$. -/
theorem exists_isSigmaCompact_disjoint_iUnion_dense_verticalSlice
    {M : ℕ → Set ((ℕ → Bool) × (ℕ → Bool))} (hM_closed : ∀ n, IsClosed (M n))
    (hM_nd : ∀ (n : ℕ) (x : ℕ → Bool), IsNowhereDense (verticalSlice (M n) x)) :
    ∃ D : Set ((ℕ → Bool) × (ℕ → Bool)),
      IsSigmaCompact D ∧ Disjoint D (⋃ n, M n) ∧ ∀ x : ℕ → Bool, Dense (verticalSlice D x) := by
  classical
  obtain ⟨v, hv_surj⟩ := exists_surjective_nat (List Bool)
  choose K hK_comp hK_sub hK_disj hK_ne using fun m : ℕ ↦
    exists_isCompact_subset_univ_prod_wordCylinder (v m) hM_closed hM_nd
  refine ⟨⋃ m : ℕ, K m, ⟨K, hK_comp, rfl⟩, disjoint_iUnion_left.mpr hK_disj, fun x ↦ ?_⟩
  refine dense_iff_inter_open.mpr fun O hOo ⟨y₀, hy₀⟩ ↦ ?_
  obtain ⟨w, _, hwO⟩ := exists_wordCylinder_subset_open hOo hy₀
  obtain ⟨m, rfl⟩ := hv_surj w
  obtain ⟨y, hyK⟩ := hK_ne m x
  have hy_cyl : y ∈ PiNat.wordCylinder (v m) := (hK_sub m hyK).2
  exact ⟨y, hwO hy_cyl, by rw [verticalSlice_iUnion]; exact mem_iUnion.mpr ⟨m, hyK⟩⟩

/-- For any Menger subset $X \subseteq 2^\omega \times 2^\omega$ and any sequence
$(\mathcal{U}_n)_{n \in \mathbb{N}}$ of families of open subsets of $2^\omega \times 2^\omega$
covering $X$ such that $\bigcap_{n \in \mathbb{N}} \bigcup \mathcal{U}_n$ belongs to
`IsDenseFiberGdelta`, there exist finite subfamilies $\mathcal{F}_n \subseteq \mathcal{U}_n$ whose
union covers $X$ such that $\bigcup_{n \in \mathbb{N}} \bigcup \mathcal{F}_n$ also belongs to
`IsDenseFiberGdelta`. -/
theorem exists_finite_subfamilies_isDenseFiberGdelta
    {X : Set ((ℕ → Bool) × (ℕ → Bool))} (hX : IsMengerSet X)
    {𝒰 : ℕ → Set (Set ((ℕ → Bool) × (ℕ → Bool)))}
    (h𝒰_open : ∀ n, ∀ U ∈ 𝒰 n, IsOpen U) (h𝒰_cov : ∀ n, X ⊆ ⋃₀ (𝒰 n))
    (hG : IsDenseFiberGdelta (⋂ n, ⋃₀ (𝒰 n))) :
    ∃ ℱ : ℕ → Set (Set ((ℕ → Bool) × (ℕ → Bool))),
      (∀ n, ℱ n ⊆ 𝒰 n ∧ (ℱ n).Finite) ∧ X ⊆ (⋃ n, ⋃₀ (ℱ n)) ∧
      IsDenseFiberGdelta (⋃ n, ⋃₀ (ℱ n)) := by
  let M : ℕ → Set ((ℕ → Bool) × (ℕ → Bool)) := fun n ↦ (⋃₀ (𝒰 n))ᶜ
  have hM_closed : ∀ n, IsClosed (M n) := fun n ↦
    isClosed_compl_iff.mpr (isOpen_sUnion (h𝒰_open n))
  have hM_nd : ∀ (n : ℕ) (x : ℕ → Bool), IsNowhereDense (verticalSlice (M n) x) := fun n x ↦ by
    refine (isClosed_verticalSlice (hM_closed n) x).isNowhereDense_iff.mpr ?_
    have hd_n : Dense (verticalSlice (⋃₀ (𝒰 n)) x) :=
      (hG.dense_verticalSlice x).mono fun y hy ↦ iInter_subset (fun m ↦ ⋃₀ (𝒰 m)) n hy
    change interior (verticalSlice (⋃₀ (𝒰 n)) x)ᶜ = ∅
    rw [interior_compl, hd_n.closure_eq, compl_univ]
  obtain ⟨D, hD_sigma, hD_disj, hD_dense⟩ :=
    exists_isSigmaCompact_disjoint_iUnion_dense_verticalSlice hM_closed hM_nd
  have hD_cov : ∀ n, D ⊆ ⋃₀ (𝒰 n) := fun n p hpD ↦ by
    by_contra hpnot
    exact disjoint_left.mp hD_disj hpD (mem_iUnion.mpr ⟨n, hpnot⟩)
  have hXD_menger : IsMengerSet (X ∪ D) := hX.union (isMengerSet_of_isSigmaCompact hD_sigma)
  obtain ⟨ℱ, hℱ_sub, hXD_sub⟩ := (isMengerSet_iff_ambient.mp hXD_menger) 𝒰 fun n ↦
    ⟨h𝒰_open n, union_subset (h𝒰_cov n) (hD_cov n)⟩
  have hF_open : IsOpen (⋃ n, ⋃₀ (ℱ n)) :=
    isOpen_iUnion fun n ↦ isOpen_sUnion fun U hU ↦ h𝒰_open n U ((hℱ_sub n).1 hU)
  refine ⟨ℱ, hℱ_sub, subset_union_left.trans hXD_sub,
    isDenseFiberGdelta_iff.mpr ⟨hF_open.isGδ, fun x ↦ ?_⟩⟩
  exact (hD_dense x).mono fun y hyD ↦ hXD_sub (Or.inr hyD)

/-! ### 3. Basic clopen-rectangle reduction and transfinite Menger construction -/

private def basicRect (q : List Bool × List Bool) : Set ((ℕ → Bool) × (ℕ → Bool)) :=
  PiNat.wordCylinder q.1 ×ˢ PiNat.wordCylinder q.2

private def rectFamily (s : Set (List Bool × List Bool)) :
    Set (Set ((ℕ → Bool) × (ℕ → Bool))) :=
  basicRect '' s

private lemma isOpen_mem_rectFamily {s : Set (List Bool × List Bool)}
    {U : Set ((ℕ → Bool) × (ℕ → Bool))} (hU : U ∈ rectFamily s) : IsOpen U := by
  rcases hU with ⟨q, _, rfl⟩
  exact (PiNat.isOpen_wordCylinder q.1).prod (PiNat.isOpen_wordCylinder q.2)

private lemma exists_basicRect_subset_of_isOpen {U : Set ((ℕ → Bool) × (ℕ → Bool))}
    (hU : IsOpen U) {p : (ℕ → Bool) × (ℕ → Bool)} (hp : p ∈ U) :
    ∃ q : List Bool × List Bool, p ∈ basicRect q ∧ basicRect q ⊆ U := by
  obtain ⟨U₁, U₂, hU₁, hU₂, hp₁, hp₂, hprod⟩ := isOpen_prod_iff.mp hU p.1 p.2 hp
  obtain ⟨u, hpu, hu⟩ := exists_wordCylinder_subset_open hU₁ hp₁
  obtain ⟨v, hpv, hv⟩ := exists_wordCylinder_subset_open hU₂ hp₂
  exact ⟨(u, v), ⟨hpu, hpv⟩, (prod_mono hu hv).trans hprod⟩

private lemma isMengerSet_of_forall_rectFamily_covers {X : Set ((ℕ → Bool) × (ℕ → Bool))}
    (hrect : ∀ S : ℕ → Set (List Bool × List Bool),
      (∀ n, X ⊆ ⋃₀ (rectFamily (S n))) →
      ∃ 𝒢 : ℕ → Set (Set ((ℕ → Bool) × (ℕ → Bool))),
        (∀ n, 𝒢 n ⊆ rectFamily (S n) ∧ (𝒢 n).Finite) ∧ X ⊆ ⋃ n, ⋃₀ (𝒢 n)) :
    IsMengerSet X := by
  classical
  rw [isMengerSet_iff_ambient]
  intro 𝒰 h𝒰
  let S : ℕ → Set (List Bool × List Bool) := fun n ↦
    {q : List Bool × List Bool | ∃ U ∈ 𝒰 n, basicRect q ⊆ U}
  have hS_cov : ∀ n, X ⊆ ⋃₀ (rectFamily (S n)) := fun n p hpX ↦ by
    obtain ⟨U, hU_mem, hpU⟩ := mem_sUnion.mp ((h𝒰 n).2 hpX)
    obtain ⟨q, hpq, hqU⟩ := exists_basicRect_subset_of_isOpen ((h𝒰 n).1 U hU_mem) hpU
    exact mem_sUnion.mpr ⟨basicRect q, ⟨q, ⟨U, hU_mem, hqU⟩, rfl⟩, hpq⟩
  obtain ⟨𝒢, h𝒢, hX_cov⟩ := hrect S hS_cov
  have hex_lift : ∀ n (W : 𝒢 n), ∃ U ∈ 𝒰 n, W.1 ⊆ U := fun n W ↦ by
    rcases (h𝒢 n).1 W.2 with ⟨q, ⟨U, hU_mem, hqU⟩, hEq⟩
    exact ⟨U, hU_mem, hEq ▸ hqU⟩
  choose liftU hlift_mem hlift_sub using hex_lift
  refine ⟨fun n ↦ range (liftU n), fun n ↦ ⟨?_, ?_⟩, fun p hpX ↦ ?_⟩
  · rintro _ ⟨W, rfl⟩
    exact hlift_mem n W
  · have : Finite (𝒢 n) := (h𝒢 n).2.to_subtype
    exact finite_range (liftU n)
  · rcases mem_iUnion.mp (hX_cov hpX) with ⟨n, hpn⟩
    rcases mem_sUnion.mp hpn with ⟨W, hW, hpW⟩
    refine mem_iUnion.mpr ⟨n, ?_⟩
    let W' : 𝒢 n := ⟨W, hW⟩
    exact mem_sUnion.mpr ⟨liftU n W', mem_range_self W', hlift_sub n W' hpW⟩

private lemma mk_nat_set_listBool_prod_le_continuum :
    #(ℕ → Set (List Bool × List Bool)) ≤ 𝔠 := by
  have hset : #(Set (List Bool × List Bool)) ≤ 𝔠 := by
    rw [Cardinal.mk_set, ← Cardinal.two_power_aleph0]
    exact Cardinal.power_le_power_left two_ne_zero Cardinal.mk_le_aleph0
  calc
    #(ℕ → Set (List Bool × List Bool)) = #(Set (List Bool × List Bool)) ^ ℵ₀ := by
      rw [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_id']
    _ ≤ 𝔠 ^ ℵ₀ := Cardinal.power_le_power_right hset
    _ = 𝔠 := Cardinal.continuum_power_aleph0

private abbrev ContIdx : Type := (Cardinal.continuum.{0}).ord.ToType

private lemma exists_surjective_continuum_ord {α : Type} [Nonempty α] (hcard : #α ≤ 𝔠) :
    ∃ f : ContIdx → α, Surjective f := by
  have hord : #ContIdx = 𝔠 := by
    rw [Cardinal.mk_toType, Cardinal.card_ord]
  have hle : #α ≤ #ContIdx := hcard.trans_eq hord.symm
  obtain ⟨g⟩ := (Cardinal.le_def α ContIdx).mp hle
  exact ⟨invFun g, invFun_surjective g.injective⟩

private lemma singleton_compl_mem_residual_cantor (z : ℕ → Bool) :
    ({z}ᶜ : Set (ℕ → Bool)) ∈ residual (ℕ → Bool) :=
  (countable_singleton z).isMeagre

private lemma mk_Iio_contIdx_lt_continuum (α : ContIdx) :
    #{β : ContIdx // β < α} < 𝔠 :=
  (Cardinal.mk_Iio_lt α (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])).trans_eq
    (Cardinal.mk_ord_toType _)

private def cantorSquareHomeomorph : ((ℕ → Bool) × (ℕ → Bool)) ≃ₜ (ℕ → Bool) where
  toFun q := Descriptive.cantorFiberMap q.1 q.2
  invFun z := (fun n ↦ z (2 * n), fun n ↦ z (2 * n + 1))
  left_inv q := by
    ext n <;> simp [Descriptive.cantorFiberMap_two_mul, Descriptive.cantorFiberMap_two_mul_add_one]
  right_inv z := by
    ext k
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · have hk2 : 2 * (k / 2) = k := by omega
      have hval := Descriptive.cantorFiberMap_two_mul
        (fun n ↦ z (2 * n)) (fun n ↦ z (2 * n + 1)) (k / 2)
      rwa [hk2] at hval
    · have hk2 : 2 * (k / 2) + 1 = k := by omega
      have hval := Descriptive.cantorFiberMap_two_mul_add_one
        (fun n ↦ z (2 * n)) (fun n ↦ z (2 * n + 1)) (k / 2)
      rwa [hk2] at hval
  continuous_toFun := by
    refine continuous_pi fun k ↦ ?_
    by_cases hk : k % 2 = 0
    · have heq : (fun q : (ℕ → Bool) × (ℕ → Bool) ↦ Descriptive.cantorFiberMap q.1 q.2 k) =
          fun q ↦ q.1 (k / 2) := funext fun q ↦ by
        simp [Descriptive.cantorFiberMap_def, hk]
      rw [heq]
      exact (continuous_apply (k / 2)).comp continuous_fst
    · have heq : (fun q : (ℕ → Bool) × (ℕ → Bool) ↦ Descriptive.cantorFiberMap q.1 q.2 k) =
          fun q ↦ q.2 (k / 2) := funext fun q ↦ by
        simp [Descriptive.cantorFiberMap_def, hk]
      rw [heq]
      exact (continuous_apply (k / 2)).comp continuous_snd
  continuous_invFun :=
    (continuous_pi fun n ↦ continuous_apply (2 * n)).prodMk
      (continuous_pi fun n ↦ continuous_apply (2 * n + 1))

private abbrev GoodRectSeq : Type :=
  {S : ℕ → Set (List Bool × List Bool) //
    IsDenseFiberGdelta (⋂ n, ⋃₀ (rectFamily (S n)))}

private abbrev BadRectSeq : Type :=
  {S : ℕ → Set (List Bool × List Bool) //
    ¬ IsDenseFiberGdelta (⋂ n, ⋃₀ (rectFamily (S n)))}

private abbrev NonemptyPerfSquare : Type :=
  {P : Set ((ℕ → Bool) × (ℕ → Bool)) // Perfect P ∧ P.Nonempty}

private abbrev StageChoice (U_enum : ContIdx → GoodRectSeq) (α : ContIdx) : Type :=
  {ℱ : ℕ → Set (Set ((ℕ → Bool) × (ℕ → Bool))) //
    (∀ n, ℱ n ⊆ rectFamily ((U_enum α).1 n) ∧ (ℱ n).Finite) ∧
    IsDenseFiberGdelta (⋃ n, ⋃₀ (ℱ n))} ×
  ((ℕ → Bool) × (ℕ → Bool)) ×
  ((ℕ → Bool) × (ℕ → Bool)) ×
  ((ℕ → Bool) × (ℕ → Bool))

private def prevUW {U_enum : ContIdx → GoodRectSeq} {α : ContIdx}
    (prev : ∀ β : ContIdx, β < α → StageChoice U_enum β) :
    Set ((ℕ → Bool) × (ℕ → Bool)) :=
  (range fun j : {β : ContIdx // β < α} ↦ (prev j.1 j.2).2.1) ∪
  (range fun j : {β : ContIdx // β < α} ↦ (prev j.1 j.2).2.2.1)

private lemma mk_prevUW_lt_continuum {U_enum : ContIdx → GoodRectSeq} {α : ContIdx}
    (prev : ∀ β : ContIdx, β < α → StageChoice U_enum β) :
    #(prevUW prev) < 𝔠 := by
  have hlt := mk_Iio_contIdx_lt_continuum α
  exact (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum
    (Cardinal.mk_range_le.trans_lt hlt) (Cardinal.mk_range_le.trans_lt hlt))

private def StageSpec (U_enum : ContIdx → GoodRectSeq) (V_enum : ContIdx → BadRectSeq)
    (P_enum : ContIdx → NonemptyPerfSquare) (x_enum : ContIdx → (ℕ → Bool))
    (α : ContIdx) (prev : ∀ β : ContIdx, β < α → StageChoice U_enum β)
    (st : StageChoice U_enum α) : Prop :=
  prevUW prev ∩ (⋂ n, ⋃₀ (rectFamily ((U_enum α).1 n))) ⊆ (⋃ n, ⋃₀ (st.1.1 n)) ∧
  st.2.1 ∈ (⋃ n, ⋃₀ (st.1.1 n)) ∧ st.2.2.1 ∈ (⋃ n, ⋃₀ (st.1.1 n)) ∧
  (∀ (β : ContIdx) (hβ : β < α),
    st.2.1 ∈ (⋃ n, ⋃₀ ((prev β hβ).1.1 n)) ∧ st.2.2.1 ∈ (⋃ n, ⋃₀ ((prev β hβ).1.1 n))) ∧
  st.2.2.2 ∈ (P_enum α).1 ∧ st.2.2.2 ∉ prevUW prev ∧
  st.2.1 ≠ st.2.2.2 ∧ st.2.2.1 ≠ st.2.2.2 ∧
  (∀ (β : ContIdx) (hβ : β < α),
    st.2.1 ≠ (prev β hβ).2.2.2 ∧ st.2.2.1 ≠ (prev β hβ).2.2.2) ∧
  st.2.2.1 ∉ (⋂ n, ⋃₀ (rectFamily ((V_enum α).1 n))) ∧ st.2.1.1 = x_enum α

private lemma exists_stage_choice (hcov : covMeager = 𝔠)
    (U_enum : ContIdx → GoodRectSeq) (V_enum : ContIdx → BadRectSeq)
    (P_enum : ContIdx → NonemptyPerfSquare) (x_enum : ContIdx → (ℕ → Bool))
    (α : ContIdx) (prev : ∀ β : ContIdx, β < α → StageChoice U_enum β) :
    ∃ st : StageChoice U_enum α, StageSpec U_enum V_enum P_enum x_enum α prev st := by
  classical
  have hprev_lt : #(prevUW prev) < 𝔠 := mk_prevUW_lt_continuum prev
  -- 1. Choose `p_α ∈ P_α \ prevUW prev`
  have hP_diff_ne : ((P_enum α).1 \ prevUW prev).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    exact (Cardinal.mk_le_mk_of_subset hemp |>.trans_lt hprev_lt).not_ge
      ((P_enum α).2.1.continuum_le_mk (P_enum α).2.2)
  let p_α := hP_diff_ne.some
  have hp_mem : p_α ∈ (P_enum α).1 := hP_diff_ne.some_mem.1
  have hp_not_prev : p_α ∉ prevUW prev := hP_diff_ne.some_mem.2
  -- 2. Apply `exists_finite_subfamilies_isDenseFiberGdelta` to `prevUW prev ∩ G_α`
  let G_α := ⋂ n, ⋃₀ (rectFamily ((U_enum α).1 n))
  have hcard_inter : #(prevUW prev ∩ G_α : Set ((ℕ → Bool) × (ℕ → Bool))) < dominatingNumber := by
    calc
      #(prevUW prev ∩ G_α : Set ((ℕ → Bool) × (ℕ → Bool))) ≤ #(prevUW prev) :=
        Cardinal.mk_le_mk_of_subset inter_subset_left
      _ < 𝔠 := hprev_lt
      _ = covMeager := hcov.symm
      _ ≤ dominatingNumber := covMeager_le_dominatingNumber
  have hM_inter : IsMengerSet (prevUW prev ∩ G_α) :=
    (isS1GammaO_of_card_lt_dominatingNumber hcard_inter).isMengerSet
  obtain ⟨ℱ_α, hℱ_sub, hℱ_cov_inter, hF_α_dense⟩ :=
    exists_finite_subfamilies_isDenseFiberGdelta hM_inter
      (fun _ _ hU ↦ isOpen_mem_rectFamily hU)
      (fun n _ hp ↦ iInter_subset (fun m ↦ ⋃₀ (rectFamily ((U_enum α).1 m))) n hp.2)
      (U_enum α).2
  let F_α := ⋃ n, ⋃₀ (ℱ_α n)
  -- 3. Set up the `< covMeager` residual family on any vertical fiber `x`
  let avoidP : Set ((ℕ → Bool) × (ℕ → Bool)) :=
    insert p_α (range fun j : {β : ContIdx // β < α} ↦ (prev j.1 j.2).2.2.2)
  have havoidP_lt : #avoidP < covMeager := by
    rw [hcov]
    have hlt := mk_Iio_contIdx_lt_continuum α
    calc
      #avoidP ≤ #(range fun j : {β : ContIdx // β < α} ↦ (prev j.1 j.2).2.2.2) + 1 :=
        Cardinal.mk_insert_le
      _ ≤ #{β : ContIdx // β < α} + 1 := add_le_add Cardinal.mk_range_le le_rfl
      _ < 𝔠 := Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hlt (Cardinal.nat_lt_continuum 1)
  let allF : Option {β : ContIdx // β < α} → Set ((ℕ → Bool) × (ℕ → Bool)) := fun o ↦
    match o with
    | none => F_α
    | some j => ⋃ n, ⋃₀ ((prev j.1 j.2).1.1 n)
  have hallF_dense : ∀ o, IsDenseFiberGdelta (allF o) := fun o ↦ by
    cases o with
    | none => exact hF_α_dense
    | some j => exact (prev j.1 j.2).1.2.2
  have hcov_inf : ℵ₀ < covMeager := Cardinal.aleph_one_le_iff.mp aleph_one_le_covMeager
  have hopt_lt : #(Option {β : ContIdx // β < α}) < covMeager := by
    rw [hcov, Cardinal.mk_option]
    exact Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum (mk_Iio_contIdx_lt_continuum α)
      (Cardinal.nat_lt_continuum 1)
  let fiberIdx (x : ℕ → Bool) : Type :=
    Option {β : ContIdx // β < α} ⊕ verticalSlice avoidP x
  have hfiber_lt : ∀ x : ℕ → Bool, #(fiberIdx x) < covMeager := fun x ↦ by
    have hinj : Injective (fun q : verticalSlice avoidP x ↦ (⟨(x, q.1), q.2⟩ : avoidP)) :=
      fun q₁ q₂ h ↦ Subtype.ext (Prod.mk.inj (Subtype.ext_iff.mp h)).2
    have hslice_lt : #(verticalSlice avoidP x) < covMeager :=
      (Cardinal.mk_le_of_injective hinj).trans_lt havoidP_lt
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hcov_inf.le hopt_lt hslice_lt
  let fiberRes (x : ℕ → Bool) : fiberIdx x → Set (ℕ → Bool) := fun i ↦
    match i with
    | Sum.inl o => verticalSlice (allF o) x
    | Sum.inr q => {q.1}ᶜ
  have hfiber_res : ∀ (x : ℕ → Bool) (i : fiberIdx x), fiberRes x i ∈ residual (ℕ → Bool) :=
    fun x i ↦ by
      cases i with
      | inl o => exact (hallF_dense o).verticalSlice_mem_residual x
      | inr q => exact singleton_compl_mem_residual_cantor q.1
  have hmem_fiberInter : ∀ {x y : ℕ → Bool},
      y ∈ (⋂ i : fiberIdx x, fiberRes x i) →
      (∀ o, (x, y) ∈ allF o) ∧ (x, y) ∉ avoidP := fun {x y} hy ↦ by
    refine ⟨fun o ↦ mem_iInter.mp hy (Sum.inl o), fun hmem ↦ ?_⟩
    exact mem_iInter.mp hy (Sum.inr ⟨y, hmem⟩) rfl
  -- 4. Pick `u_α` above `x_enum α`
  obtain ⟨y_u, hy_u⟩ :=
    nonempty_iInter_of_card_lt_covMeager (hfiber_lt (x_enum α)) (hfiber_res (x_enum α))
  obtain ⟨hu_allF, hu_avoid⟩ := hmem_fiberInter hy_u
  let u_α : (ℕ → Bool) × (ℕ → Bool) := (x_enum α, y_u)
  -- 5. Pick `w_α` missing `H_α`
  let H_α := ⋂ n, ⋃₀ (rectFamily ((V_enum α).1 n))
  have hH_α_Gδ : IsGδ H_α := IsGδ.iInter_of_isOpen fun n ↦
    isOpen_sUnion fun _ hU ↦ isOpen_mem_rectFamily hU
  have hnot_all_dense : ¬ ∀ x : ℕ → Bool, Dense (verticalSlice H_α x) :=
    fun hd ↦ (V_enum α).2 (isDenseFiberGdelta_iff.mpr ⟨hH_α_Gδ, hd⟩)
  push Not at hnot_all_dense
  obtain ⟨x_w, hx_w_not_dense⟩ := hnot_all_dense
  have hint_ne : (interior (verticalSlice H_α x_w)ᶜ).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, interior_compl, compl_empty_iff] at hemp
    exact hx_w_not_dense (dense_iff_closure_eq.mpr hemp)
  obtain ⟨y_w, hy_w_inter, hy_w_compl⟩ :=
    nonempty_iInter_inter_of_interior_nonempty_of_card_lt_covMeager
      (hfiber_lt x_w) (hfiber_res x_w) hint_ne
  obtain ⟨hw_allF, hw_avoid⟩ := hmem_fiberInter hy_w_inter
  let w_α : (ℕ → Bool) × (ℕ → Bool) := (x_w, y_w)
  -- 6. Assemble `StageChoice U_enum α` and verify `StageSpec`
  refine ⟨(⟨ℱ_α, hℱ_sub, hF_α_dense⟩, u_α, w_α, p_α), hℱ_cov_inter,
    hu_allF none, hw_allF none,
    fun β hβ ↦ ⟨hu_allF (some ⟨β, hβ⟩), hw_allF (some ⟨β, hβ⟩)⟩,
    hp_mem, hp_not_prev,
    fun hEq ↦ hu_avoid (Or.inl hEq), fun hEq ↦ hw_avoid (Or.inl hEq),
    fun β hβ ↦ ⟨fun hEq ↦ hu_avoid (Or.inr ⟨⟨β, hβ⟩, hEq.symm⟩),
      fun hEq ↦ hw_avoid (Or.inr ⟨⟨β, hβ⟩, hEq.symm⟩)⟩,
    hy_w_compl, rfl⟩

/-- Assuming $\mathrm{cov}(\mathcal{M}) = \mathfrak{c}$, there exists a Menger totally imperfect
subset $X \subseteq 2^\omega \times 2^\omega$ whose projection onto the first coordinate covers
all of $2^\omega$ ($\pi[X] = 2^\omega$). -/
theorem exists_isMengerSet_isTotallyImperfect_fst_image_eq_univ (hcov : covMeager = 𝔠) :
    ∃ X : Set ((ℕ → Bool) × (ℕ → Bool)),
      IsMengerSet X ∧ Descriptive.IsTotallyImperfect X ∧ Prod.fst '' X = Set.univ := by
  classical
  have hGood_ne : Nonempty GoodRectSeq := by
    refine ⟨⟨fun _ ↦ {([], [])}, ?_⟩⟩
    have huniv : (⋂ _ : ℕ, ⋃₀ (rectFamily {([], [])})) = Set.univ := by
      ext p
      simp [rectFamily, basicRect]
    rw [huniv]
    exact isDenseFiberGdelta_univ
  have hBad_ne : Nonempty BadRectSeq := by
    refine ⟨⟨fun _ ↦ ∅, ?_⟩⟩
    have hemp : (⋂ _ : ℕ, ⋃₀ (rectFamily ∅)) = ∅ := by
      ext p
      simp [rectFamily]
    rw [hemp]
    exact not_isDenseFiberGdelta_empty
  have hPerf_ne : Nonempty NonemptyPerfSquare := by
    have hperf : Perfect (cantorSquareHomeomorph.symm '' (Set.univ : Set (ℕ → Bool))) :=
      cantorSquareHomeomorph.symm.perfect_image.mpr (PerfectSpace.univ_perfect (ℕ → Bool))
    rw [image_univ, cantorSquareHomeomorph.symm.surjective.range_eq] at hperf
    exact ⟨⟨Set.univ, hperf, univ_nonempty⟩⟩
  have hGood_card : #GoodRectSeq ≤ 𝔠 :=
    (Cardinal.mk_le_of_injective Subtype.val_injective).trans mk_nat_set_listBool_prod_le_continuum
  have hBad_card : #BadRectSeq ≤ 𝔠 :=
    (Cardinal.mk_le_of_injective Subtype.val_injective).trans mk_nat_set_listBool_prod_le_continuum
  have hPerf_card : #NonemptyPerfSquare ≤ 𝔠 := by
    let toClosed : NonemptyPerfSquare → {C : Set ((ℕ → Bool) × (ℕ → Bool)) | IsClosed C} :=
      fun P ↦ ⟨P.1, P.2.1.closed⟩
    have hinj : Injective toClosed := fun P₁ P₂ h ↦
      Subtype.ext (congr_arg (fun s : {C : Set ((ℕ → Bool) × (ℕ → Bool)) | IsClosed C} ↦ s.1) h)
    exact (Cardinal.mk_le_of_injective hinj).trans
      (Descriptive.card_isClosed_le_continuum ((ℕ → Bool) × (ℕ → Bool)))
  have hCantor_card : #(ℕ → Bool) ≤ 𝔠 := by
    rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_aleph0,
      Cardinal.lift_id', Cardinal.two_power_aleph0]
  obtain ⟨U_enum, hU_surj⟩ := exists_surjective_continuum_ord hGood_card
  obtain ⟨V_enum, hV_surj⟩ := exists_surjective_continuum_ord hBad_card
  obtain ⟨P_enum, hP_surj⟩ := exists_surjective_continuum_ord hPerf_card
  obtain ⟨x_enum, hx_surj⟩ := exists_surjective_continuum_ord hCantor_card
  let stepFn (α : ContIdx) (prev : ∀ β : ContIdx, β < α → StageChoice U_enum β) :
      StageChoice U_enum α :=
    (exists_stage_choice hcov U_enum V_enum P_enum x_enum α prev).choose
  let seq : ∀ α : ContIdx, StageChoice U_enum α := WellFounded.fix wellFounded_lt stepFn
  have hspec (α : ContIdx) :
      StageSpec U_enum V_enum P_enum x_enum α (fun β _ ↦ seq β) (seq α) := by
    dsimp only [seq]
    rw [WellFounded.fix_eq wellFounded_lt stepFn α]
    exact (exists_stage_choice hcov U_enum V_enum P_enum x_enum α (fun β _ ↦ seq β)).choose_spec
  let u : ContIdx → (ℕ → Bool) × (ℕ → Bool) := fun α ↦ (seq α).2.1
  let w : ContIdx → (ℕ → Bool) × (ℕ → Bool) := fun α ↦ (seq α).2.2.1
  let p : ContIdx → (ℕ → Bool) × (ℕ → Bool) := fun α ↦ (seq α).2.2.2
  let X : Set ((ℕ → Bool) × (ℕ → Bool)) := range u ∪ range w
  refine ⟨X, ?_, ?_, ?_⟩
  · -- (1) `X` is Menger
    refine isMengerSet_of_forall_rectFamily_covers fun S hS_cov ↦ ?_
    have hS_good : IsDenseFiberGdelta (⋂ n, ⋃₀ (rectFamily (S n))) := by
      by_contra hnot
      obtain ⟨α, hα⟩ := hV_surj ⟨S, hnot⟩
      have hS_eq : (V_enum α).1 = S := congr_arg Subtype.val hα
      have hw_mem : w α ∈ ⋂ n, ⋃₀ (rectFamily ((V_enum α).1 n)) := by
        rw [hS_eq]
        exact mem_iInter.mpr fun n ↦ hS_cov n (Or.inr ⟨α, rfl⟩)
      exact (hspec α).2.2.2.2.2.2.2.2.2.1 hw_mem
    obtain ⟨α, hα⟩ := hU_surj ⟨S, hS_good⟩
    have hS_eq : (U_enum α).1 = S := congr_arg Subtype.val hα
    refine ⟨(seq α).1.1, fun n ↦ ?_, fun z hzX ↦ ?_⟩
    · rw [← hS_eq]
      exact (seq α).1.2.1 n
    · have hz_G : z ∈ ⋂ n, ⋃₀ (rectFamily ((U_enum α).1 n)) := by
        rw [hS_eq]
        exact mem_iInter.mpr fun n ↦ hS_cov n hzX
      rcases hzX with ⟨β, rfl⟩ | ⟨β, rfl⟩
      · rcases lt_trichotomy β α with hlt | rfl | hgt
        · exact (hspec α).1 ⟨Or.inl ⟨⟨β, hlt⟩, rfl⟩, hz_G⟩
        · exact (hspec β).2.1
        · exact ((hspec β).2.2.2.1 α hgt).1
      · rcases lt_trichotomy β α with hlt | rfl | hgt
        · exact (hspec α).1 ⟨Or.inr ⟨⟨β, hlt⟩, rfl⟩, hz_G⟩
        · exact (hspec β).2.2.1
        · exact ((hspec β).2.2.2.1 α hgt).2
  · -- (2) `X` is totally imperfect
    rw [Descriptive.isTotallyImperfect_iff]
    intro P hP hne hPX
    obtain ⟨α, hα⟩ := hP_surj ⟨P, hP, hne⟩
    have hP_eq : (P_enum α).1 = P := congr_arg Subtype.val hα
    have hpX : p α ∈ X := hPX (hP_eq ▸ (hspec α).2.2.2.2.1)
    rcases hpX with ⟨β, hp_eq⟩ | ⟨β, hp_eq⟩
    · rcases lt_trichotomy β α with hlt | rfl | hgt
      · exact (hspec α).2.2.2.2.2.1 (Or.inl ⟨⟨β, hlt⟩, hp_eq⟩)
      · exact (hspec β).2.2.2.2.2.2.1 hp_eq
      · exact ((hspec β).2.2.2.2.2.2.2.2.1 α hgt).1 hp_eq
    · rcases lt_trichotomy β α with hlt | rfl | hgt
      · exact (hspec α).2.2.2.2.2.1 (Or.inr ⟨⟨β, hlt⟩, hp_eq⟩)
      · exact (hspec β).2.2.2.2.2.2.2.1 hp_eq
      · exact ((hspec β).2.2.2.2.2.2.2.2.1 α hgt).2 hp_eq
  · -- (3) `Prod.fst '' X = Set.univ`
    refine eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨α, rfl⟩ := hx_surj x
    exact ⟨u α, Or.inl ⟨α, rfl⟩, (hspec α).2.2.2.2.2.2.2.2.2.2⟩

/-! ### 4. Separation of Menger from $\mathsf{S}_1(\Gamma, \mathcal{O})$ and CH corollaries -/

/-- Assuming $\mathrm{cov}(\mathcal{M}) = \mathfrak{c}$, there exists a Menger totally imperfect
subset $X \subseteq 2^\omega \times 2^\omega$ that does not satisfy
$\mathsf{S}_1(\Gamma, \mathcal{O})$. -/
theorem exists_cantorSquare_isMengerSet_isTotallyImperfect_not_isS1GammaO
    (hcov : covMeager = 𝔠) :
    ∃ X : Set ((ℕ → Bool) × (ℕ → Bool)),
      IsMengerSet X ∧ Descriptive.IsTotallyImperfect X ∧ ¬ IsS1GammaO X := by
  obtain ⟨X, hM, hTI, hproj⟩ := exists_isMengerSet_isTotallyImperfect_fst_image_eq_univ hcov
  exact ⟨X, hM, hTI,
    not_isS1GammaO_of_continuousOn_surjective_cantor continuous_fst.continuousOn hproj⟩

/-- Assuming $\mathrm{cov}(\mathcal{M}) = \mathfrak{c}$, there exists a Menger totally imperfect
subset $X \subseteq 2^\omega$ together with a continuous map $f : 2^\omega \to 2^\omega$ satisfying
$f[X] = 2^\omega$. -/
theorem exists_cantor_isMengerSet_isTotallyImperfect_continuousOn_surjective
    (hcov : covMeager = 𝔠) :
    ∃ (X : Set (ℕ → Bool)) (f : (ℕ → Bool) → (ℕ → Bool)),
      IsMengerSet X ∧ Descriptive.IsTotallyImperfect X ∧ Continuous f ∧ f '' X = Set.univ := by
  obtain ⟨X₀, hM, hTI, hproj⟩ := exists_isMengerSet_isTotallyImperfect_fst_image_eq_univ hcov
  let e := cantorSquareHomeomorph
  refine ⟨e '' X₀, Prod.fst ∘ e.symm, (isMengerSet_image_homeomorph_iff e).mpr hM,
    e.isTotallyImperfect_image_iff.mpr hTI, continuous_fst.comp e.symm.continuous, ?_⟩
  rw [← image_comp]
  have hcomp : (Prod.fst ∘ e.symm) ∘ e = Prod.fst := funext fun q ↦ by simp
  rw [hcomp, hproj]

/-- Assuming $\mathrm{cov}(\mathcal{M}) = \mathfrak{c}$, there exists a Menger totally imperfect
subset $X \subseteq 2^\omega$ that does not satisfy $\mathsf{S}_1(\Gamma, \mathcal{O})$. -/
theorem exists_cantor_isMengerSet_isTotallyImperfect_not_isS1GammaO
    (hcov : covMeager = 𝔠) :
    ∃ X : Set (ℕ → Bool),
      IsMengerSet X ∧ Descriptive.IsTotallyImperfect X ∧ ¬ IsS1GammaO X := by
  obtain ⟨X, f, hM, hTI, hf, hsurj⟩ :=
    exists_cantor_isMengerSet_isTotallyImperfect_continuousOn_surjective hcov
  exact ⟨X, hM, hTI, not_isS1GammaO_of_continuousOn_surjective_cantor hf.continuousOn hsurj⟩

/-- Assuming the Continuum Hypothesis $\mathfrak{c} = \aleph_1$, there exists a Menger totally
imperfect subset $X \subseteq 2^\omega \times 2^\omega$ with $\pi[X] = 2^\omega$. -/
theorem exists_isMengerSet_isTotallyImperfect_fst_image_eq_univ_of_ch
    (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ∃ X : Set ((ℕ → Bool) × (ℕ → Bool)),
      IsMengerSet X ∧ Descriptive.IsTotallyImperfect X ∧ Prod.fst '' X = Set.univ :=
  exists_isMengerSet_isTotallyImperfect_fst_image_eq_univ
    (covMeager_eq_continuum_of_continuum_eq_aleph_one hCH)

/-- Assuming the Continuum Hypothesis $\mathfrak{c} = \aleph_1$, there exists a Menger totally
imperfect subset $X \subseteq 2^\omega$ that does not satisfy
$\mathsf{S}_1(\Gamma, \mathcal{O})$. -/
theorem exists_cantor_isMengerSet_isTotallyImperfect_not_isS1GammaO_of_ch
    (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ∃ X : Set (ℕ → Bool),
      IsMengerSet X ∧ Descriptive.IsTotallyImperfect X ∧ ¬ IsS1GammaO X :=
  exists_cantor_isMengerSet_isTotallyImperfect_not_isS1GammaO
    (covMeager_eq_continuum_of_continuum_eq_aleph_one hCH)

end Papers.arxiv_2406_12609
