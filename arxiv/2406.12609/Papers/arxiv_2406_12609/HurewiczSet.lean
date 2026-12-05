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

import PaperLib.SetTheory.Descriptive.BaireCantorEmbedding
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Small Hurewicz Sets with Large Continuous Images

This module formalizes Section 2 and the negative resolutions of Problems 1.2 and 5.1 of Piotr
Szewczak, Tomasz Weiss, and Lyubomyr Zdomskyy, *"Small Hurewicz and Menger sets which have large
continuous images"* (`arXiv:2406.12609`), proved in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2406_12609.exists_isClopen_subset_sdiff_fst_image_eq_univ`,
  `Papers.arxiv_2406_12609.exists_isCompact_disjoint_iUnion_fst_image_eq_univ`,
  `Papers.arxiv_2406_12609.exists_isCompact_disjoint_iUnion_fst_image_eq_univ_of_forall`:
  clopen and compact vertical-avoidance lemmas for closed sets with nowhere-dense vertical slices in
  `(ℕ → Bool) × (ℕ → Bool)`.
- `Papers.arxiv_2406_12609.cantorEvenEmbed`, `Papers.arxiv_2406_12609.cantorOddEmbed`,
  `Papers.arxiv_2406_12609.cantorSquareAddHomeomorph`,
  `Papers.arxiv_2406_12609.not_isPMT_image_cantorSquareAddHomeomorph`,
  `Papers.arxiv_2406_12609.exists_homeomorph_not_isPMT`:
  explicit Cantor-group coordinate-interleaving homeomorphism
  `(ℕ → Bool) × (ℕ → Bool) ≃ₜ (ℕ → Bool)` and criterion for a homeomorphic copy in `ℕ → Bool`
  failing `IsPMT`.
- `Papers.arxiv_2406_12609.exists_isCompact_subset_of_isOpen_slice_measure_one`,
  `Papers.arxiv_2406_12609.exists_isCompact_subset_of_isGδ_slice_measure_one`,
  `Papers.arxiv_2406_12609.exists_isSigmaCompact_subset_of_isGδ_slice_measure_one`,
  `Papers.arxiv_2406_12609.exists_isSigmaCompact_subset_of_isGδ_full_slice_measure_one`:
  compact and $\sigma$-compact approximations inside open and $G_\delta$-subsets of
  `(ℕ → Bool) × (ℕ → Bool)` whose vertical slices have `cantorMeasure` $1$.
- `Papers.arxiv_2406_12609.IsHurewiczSet.isTotallyImperfect_of_isLambdaPrimeSet`,
  `Papers.arxiv_2406_12609.exists_hurewicz_master_cantorSquare`,
  `Papers.arxiv_2406_12609.exists_hurewicz_lambdaPrime_totallyImperfect_proj_not_isPMT`,
  `Papers.arxiv_2406_12609.exists_hurewicz_lambdaPrime_totallyImperfect_proj_not_isPMT_image`,
  `Papers.arxiv_2406_12609.two_power_le_continuum_of_forall_card_lt_nonFsigmaNull_isGδ`,
  `Papers.arxiv_2406_12609.not_exists_proj_univ_forall_card_lt_nonFsigmaNull_isGδ`,
  `Papers.arxiv_2406_12609.exists_hurewicz_forall_card_lt_nonFsigmaNull_isGδ`,
  `Papers.arxiv_2406_12609.exists_hurewicz_totallyImperfect_not_isS1GammaO`,
  `Papers.arxiv_2406_12609.exists_hurewicz_totallyImperfect_not_isPMT`,
  `Papers.arxiv_2406_12609.exists_hurewicz_totallyImperfect_not_isUidGammaGamma`,
  `Papers.arxiv_2406_12609.covNull_eq_boundingNumber_and_continuum_of_ch`,
  `Papers.arxiv_2406_12609.exists_hurewicz_lambdaPrime_totallyImperfect_of_ch`:
  transfinite construction under $\mathrm{cov}(\mathcal{N}) = \mathfrak{b} = \mathfrak{c}$ of a
  Hurewicz, $\lambda'$, totally imperfect subset of `(ℕ → Bool) × (ℕ → Bool)` projecting onto
  `ℕ → Bool` whose homeomorphic copy in `ℕ → Bool` is not PMT, cardinal obstruction and repaired
  Q-set statement for subsets below `nonFsigmaNull`, separations from
  $\mathsf{S}_1(\Gamma, \mathcal{O})$, PMT, and $\mathsf{U}_{\mathrm{id}}(\Gamma, \Gamma)$, and
  Continuum Hypothesis instantiation.

## Source correspondence

- Section 2 (`SmallHM_final.tex`, lines 128–386): Lemma 2.4 (`lem:step1`), Lemma 2.5 (`lem:step2`),
  Lemma 2.6 (`lem:nonPMT`), Lemma 2.7 (`l1`), Corollary 2.8 (`c1`), Corollary 2.9 (`cor:c2`),
  Theorem 2.1 (`thm:main`), unlabelled Corollary (line 379), and Remark 2.12 (line 384).
- Section 4.1 (`SmallHM_final.tex`, lines 114–116, 499): negative solution to Problem 1.2
  (`prb:pmt`) under $\mathrm{cov}(\mathcal{N}) = \mathfrak{b} = \mathfrak{c}$.
- Section 5.2 (`SmallHM_final.tex`, lines 596–600): negative solution to Problem 5.1 under
  $\mathrm{cov}(\mathcal{N}) = \mathfrak{b} = \mathfrak{c}$.

## Formalization Notes

- Remark 2.12 (`SmallHM_final.tex`, lines 384–386) asserts without additional hypotheses that for
  the minimal cardinality $\kappa$ (`nonFsigmaNull`) of a subset of $2^\omega$ not covered by an
  $F_\sigma$ measure-zero set, every subset $Y \subseteq 2^\omega \times 2^\omega$ with
  $|Y| < \kappa$ is a $G_\delta$-subset of $Y \cup X$. Because $\pi[X] = 2^\omega$ forces
  $|X| = \mathfrak{c}$ and a second-countable space $X$ has at most $\mathfrak{c}$
  $G_\delta$-subsets, this conclusion implies $2^\mu \le \mathfrak{c}$ for every $\mu < \kappa$
  (`two_power_le_continuum_of_forall_card_lt_nonFsigmaNull_isGδ`), which is independent of
  $\mathrm{cov}(\mathcal{N}) = \mathfrak{b} = \mathfrak{c}$. We prove both the unconditional
  $F_\sigma$-separation property yielded by the construction and the relative-$G_\delta$ conclusion
  under the local Q-set hypothesis below $\mathfrak{c}$ (automatic when $\mathfrak{c} = \aleph_1$).
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Cardinal ENNReal Topology

namespace Papers.arxiv_2406_12609

/-! ### 1. Nowhere-dense slice avoidance (`lem:step1`, `lem:step2`) -/

private lemma exists_clopen_box_subset_of_mem_open {O : Set ((ℕ → Bool) × (ℕ → Bool))}
    (hO : IsOpen O) {p : (ℕ → Bool) × (ℕ → Bool)} (hp : p ∈ O) :
    ∃ U V : Set (ℕ → Bool), IsClopen U ∧ IsClopen V ∧ p ∈ U ×ˢ V ∧ U ×ˢ V ⊆ O := by
  obtain ⟨U₀, V₀, hU₀, hV₀, hxU₀, hyV₀, hsub⟩ := isOpen_prod_iff.mp hO p.1 p.2 hp
  obtain ⟨U, hU, hxU, hUU₀⟩ := exists_isClopen_mem_of_isOpen hU₀ hxU₀
  obtain ⟨V, hV, hyV, hVV₀⟩ := exists_isClopen_mem_of_isOpen hV₀ hyV₀
  exact ⟨U, V, hU, hV, ⟨hxU, hyV⟩, (prod_mono hUU₀ hVV₀).trans hsub⟩

private lemma isNowhereDense_biUnion_finset {E ι : Type*} [TopologicalSpace E]
    (s : Finset ι) {f : ι → Set E} (hf : ∀ i ∈ s, IsNowhereDense (f i)) :
    IsNowhereDense (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isNowhereDense_empty]
  | insert a t _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hf a (Finset.mem_insert_self a t)).union
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Clopen vertical-avoidance step: if `A ⊆ (ℕ → Bool) × (ℕ → Bool)` is clopen with
`Prod.fst '' A = Set.univ` and `M ⊆ (ℕ → Bool) × (ℕ → Bool)` is closed with nowhere-dense vertical
slices, then there exists a clopen `B ⊆ A \ M` with `Prod.fst '' B = Set.univ`. -/
theorem exists_isClopen_subset_sdiff_fst_image_eq_univ
    {A M : Set ((ℕ → Bool) × (ℕ → Bool))} (hA : IsClopen A) (hA_proj : Prod.fst '' A = Set.univ)
    (hM : IsClosed M) (hM_nd : ∀ x : ℕ → Bool, IsNowhereDense (verticalSlice M x)) :
    ∃ B : Set ((ℕ → Bool) × (ℕ → Bool)),
      B ⊆ A \ M ∧ IsClopen B ∧ Prod.fst '' B = Set.univ := by
  have hex : ∀ x : ℕ → Bool, ∃ U V : Set (ℕ → Bool),
      IsClopen U ∧ IsClopen V ∧ x ∈ U ∧ V.Nonempty ∧ U ×ˢ V ⊆ A \ M := fun x ↦ by
    have hx_mem : x ∈ Prod.fst '' A := hA_proj.symm ▸ mem_univ x
    rcases hx_mem with ⟨⟨x', y₀⟩, hpA, rfl⟩
    have hne_diff : (verticalSlice A x' \ verticalSlice M x').Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hempty
      have hint : y₀ ∈ interior (verticalSlice M x') :=
        ((isOpen_verticalSlice hA.isOpen x').subset_interior_iff.mpr hempty) hpA
      rw [(isClosed_verticalSlice hM x').isNowhereDense_iff.mp (hM_nd x')] at hint
      exact hint
    rcases hne_diff with ⟨y, hyA, hyM⟩
    obtain ⟨U, V, hU, hV, ⟨hxU, hyV⟩, hUV⟩ :=
      exists_clopen_box_subset_of_mem_open (hA.isOpen.sdiff hM) (p := (x', y)) ⟨hyA, hyM⟩
    exact ⟨U, V, hU, hV, hxU, ⟨y, hyV⟩, hUV⟩
  choose U V hU hV hxU hVne hUV using hex
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U (fun x ↦ (hU x).isOpen)
    fun x _ ↦ mem_iUnion.mpr ⟨x, hxU x⟩
  refine ⟨⋃ x ∈ s, U x ×ˢ V x, iUnion₂_subset fun x _ ↦ hUV x,
    s.finite_toSet.isClopen_biUnion fun x _ ↦ (hU x).prod (hV x),
    eq_univ_iff_forall.mpr fun z ↦ ?_⟩
  rcases mem_iUnion₂.mp (hs (mem_univ z)) with ⟨x, hxs, hzU⟩
  rcases hVne x with ⟨y, hyV⟩
  exact ⟨(z, y), mem_biUnion hxs ⟨hzU, hyV⟩, rfl⟩

/-- Countable nowhere-dense slice avoidance for an increasing sequence `M` of closed sets in
`(ℕ → Bool) × (ℕ → Bool)`: there exists a compact set `D` disjoint from `⋃ n, M n` with
`Prod.fst '' D = Set.univ`. -/
theorem exists_isCompact_disjoint_iUnion_fst_image_eq_univ
    {M : ℕ → Set ((ℕ → Bool) × (ℕ → Bool))} (hmono : Monotone M) (hM : ∀ n, IsClosed (M n))
    (hM_nd : ∀ (n : ℕ) (x : ℕ → Bool), IsNowhereDense (verticalSlice (M n) x)) :
    ∃ D : Set ((ℕ → Bool) × (ℕ → Bool)),
      IsCompact D ∧ Disjoint D (⋃ n, M n) ∧ Prod.fst '' D = Set.univ := by
  classical
  let State := {S : Set ((ℕ → Bool) × (ℕ → Bool)) // IsClopen S ∧ Prod.fst '' S = Set.univ}
  let step : ∀ (n : ℕ) (st : State),
      {B : Set ((ℕ → Bool) × (ℕ → Bool)) //
        B ⊆ st.1 \ M n ∧ IsClopen B ∧ Prod.fst '' B = Set.univ} := fun n st ↦
    ⟨(exists_isClopen_subset_sdiff_fst_image_eq_univ st.2.1 st.2.2 (hM n) (hM_nd n)).choose,
     (exists_isClopen_subset_sdiff_fst_image_eq_univ st.2.1 st.2.2 (hM n) (hM_nd n)).choose_spec⟩
  let seq : ℕ → State := Nat.rec
    ⟨Set.univ, isClopen_univ, by ext x; simp⟩
    fun n st ↦ ⟨(step n st).1, (step n st).2.2.1, (step n st).2.2.2⟩
  have hsub_step : ∀ n, (seq (n + 1)).1 ⊆ (seq n).1 \ M n := fun n ↦ (step n (seq n)).2.1
  have hdisj_le : ∀ {k n : ℕ}, k ≤ n → Disjoint (seq (n + 1)).1 (M k) := fun {k n} hkn ↦
    disjoint_left.mpr fun p hp hpM ↦ ((hsub_step n) hp).2 (hmono hkn hpM)
  let D : Set ((ℕ → Bool) × (ℕ → Bool)) := ⋂ n, (seq n).1
  refine ⟨D, (isClosed_iInter fun n ↦ (seq n).2.1.isClosed).isCompact,
    disjoint_iUnion_right.mpr fun n ↦
      (hdisj_le (le_rfl : n ≤ n)).mono_left (iInter_subset _ (n + 1)),
    eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  have hne_slice : ∀ n, (verticalSlice (seq n).1 x).Nonempty := fun n ↦ by
    have hx_mem : x ∈ Prod.fst '' (seq n).1 := (seq n).2.2.symm ▸ mem_univ x
    rcases hx_mem with ⟨⟨x', y⟩, hp, rfl⟩
    exact ⟨y, hp⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n ↦ verticalSlice (seq n).1 x)
    (fun n z hz ↦ ((hsub_step n) hz).1)
    hne_slice
    (isClosed_verticalSlice (seq 0).2.1.isClosed x).isCompact
    (fun n ↦ isClosed_verticalSlice (seq n).2.1.isClosed x)
  exact ⟨(x, y), mem_iInter.mpr fun n ↦ mem_iInter.mp hy n, rfl⟩

/-- Unmonotone countable nowhere-dense slice avoidance: for any sequence `M` of closed sets in
`(ℕ → Bool) × (ℕ → Bool)` whose vertical slices are nowhere dense, there exists a compact set `D`
disjoint from `⋃ n, M n` with `Prod.fst '' D = Set.univ`. -/
theorem exists_isCompact_disjoint_iUnion_fst_image_eq_univ_of_forall
    {M : ℕ → Set ((ℕ → Bool) × (ℕ → Bool))} (hM : ∀ n, IsClosed (M n))
    (hM_nd : ∀ (n : ℕ) (x : ℕ → Bool), IsNowhereDense (verticalSlice (M n) x)) :
    ∃ D : Set ((ℕ → Bool) × (ℕ → Bool)),
      IsCompact D ∧ Disjoint D (⋃ n, M n) ∧ Prod.fst '' D = Set.univ := by
  let M' : ℕ → Set ((ℕ → Bool) × (ℕ → Bool)) := fun n ↦ ⋃ i ∈ Finset.Iic n, M i
  obtain ⟨D, hDc, hD_disj, hD_proj⟩ := exists_isCompact_disjoint_iUnion_fst_image_eq_univ
    (M := M') (fun _ _ hle ↦ biUnion_mono (Finset.Iic_subset_Iic.mpr hle) fun _ _ ↦ Subset.rfl)
    (fun n ↦ (Finset.finite_toSet _).isClosed_biUnion fun i _ ↦ hM i)
    (fun n x ↦ by
      rw [show verticalSlice (M' n) x = ⋃ i ∈ Finset.Iic n, verticalSlice (M i) x by
        ext y; simp [M']]
      exact isNowhereDense_biUnion_finset (Finset.Iic n) fun i _ ↦ hM_nd i x)
  refine ⟨D, hDc, hD_disj.mono_right (iUnion_mono fun n ↦ ?_), hD_proj⟩
  exact subset_biUnion_of_mem (u := M) (Finset.mem_Iic.mpr le_rfl)

/-! ### 2. Non-PMT homeomorphic copy in Cantor space (`lem:nonPMT`) -/

/-- Embedding of `ℕ → Bool` onto sequences supported on even indices (`2 * n`). -/
def cantorEvenEmbed (x : ℕ → Bool) (k : ℕ) : Bool :=
  if k % 2 = 0 then x (k / 2) else false

/-- Definitional unfolding of `cantorEvenEmbed`. -/
theorem cantorEvenEmbed_def (x : ℕ → Bool) (k : ℕ) :
    cantorEvenEmbed x k = if k % 2 = 0 then x (k / 2) else false := by rfl

@[simp, grind =] theorem cantorEvenEmbed_two_mul (x : ℕ → Bool) (n : ℕ) :
    cantorEvenEmbed x (2 * n) = x n := by simp [cantorEvenEmbed]

@[simp, grind =] theorem cantorEvenEmbed_two_mul_add_one (x : ℕ → Bool) (n : ℕ) :
    cantorEvenEmbed x (2 * n + 1) = false := by simp [cantorEvenEmbed, Nat.add_mod]

/-- Embedding of `ℕ → Bool` onto sequences supported on odd indices (`2 * n + 1`). -/
def cantorOddEmbed (y : ℕ → Bool) (k : ℕ) : Bool :=
  if k % 2 = 0 then false else y (k / 2)

/-- Definitional unfolding of `cantorOddEmbed`. -/
theorem cantorOddEmbed_def (y : ℕ → Bool) (k : ℕ) :
    cantorOddEmbed y k = if k % 2 = 0 then false else y (k / 2) := by rfl

@[simp, grind =] theorem cantorOddEmbed_two_mul (y : ℕ → Bool) (n : ℕ) :
    cantorOddEmbed y (2 * n) = false := by simp [cantorOddEmbed]

@[simp, grind =] theorem cantorOddEmbed_two_mul_add_one (y : ℕ → Bool) (n : ℕ) :
    cantorOddEmbed y (2 * n + 1) = y n := by
  simp [cantorOddEmbed, Nat.add_mod, Nat.mul_add_div]

private lemma continuous_cantorEvenEmbed : Continuous cantorEvenEmbed :=
  continuous_pi fun k ↦ by
    dsimp only [cantorEvenEmbed]; split_ifs
    exacts [continuous_apply (k / 2), continuous_const]

private lemma continuous_cantorOddEmbed : Continuous cantorOddEmbed :=
  continuous_pi fun k ↦ by
    dsimp only [cantorOddEmbed]; split_ifs
    exacts [continuous_const, continuous_apply (k / 2)]

private lemma cantorOddEmbed_injective : Injective cantorOddEmbed := fun y₁ y₂ h ↦
  funext fun n ↦ by simpa using congr_fun h (2 * n + 1)

/-- Explicit ambient homeomorphism `Φ : (ℕ → Bool) × (ℕ → Bool) ≃ₜ (ℕ → Bool)` given by
`Φ(x, y) = φ₀(x) ⊕ φ₁(y)`, where `φ₀ = cantorEvenEmbed` and `φ₁ = cantorOddEmbed`. -/
def cantorSquareAddHomeomorph : ((ℕ → Bool) × (ℕ → Bool)) ≃ₜ (ℕ → Bool) where
  toFun p := cantorXor (cantorEvenEmbed p.1) (cantorOddEmbed p.2)
  invFun z := (fun n ↦ z (2 * n), fun n ↦ z (2 * n + 1))
  left_inv := fun ⟨x, y⟩ ↦ Prod.ext (funext fun n ↦ by simp) (funext fun n ↦ by simp)
  right_inv z := funext fun k ↦ by
    simp only [cantorXor_apply, cantorEvenEmbed, cantorOddEmbed]
    by_cases hk : k % 2 = 0
    · simp only [hk, ↓reduceIte, Bool.xor_false]; congr 1; omega
    · simp only [hk, ↓reduceIte, Bool.false_xor]; congr 1; omega
  continuous_toFun := continuous_cantorXor.comp
    ((continuous_cantorEvenEmbed.comp continuous_fst).prodMk
      (continuous_cantorOddEmbed.comp continuous_snd))
  continuous_invFun := (continuous_pi fun n ↦ continuous_apply (2 * n)).prodMk
    (continuous_pi fun n ↦ continuous_apply (2 * n + 1))

/-- Definitional unfolding of `cantorSquareAddHomeomorph`. -/
theorem cantorSquareAddHomeomorph_apply (p : (ℕ → Bool) × (ℕ → Bool)) :
    cantorSquareAddHomeomorph p = cantorXor (cantorEvenEmbed p.1) (cantorOddEmbed p.2) := by rfl

/-- If every open neighborhood `G` of `X ⊆ (ℕ → Bool) × (ℕ → Bool)` admits a full vertical fiber
`verticalSlice G x = Set.univ`, then the image `cantorSquareAddHomeomorph '' X ⊆ (ℕ → Bool)` is not
perfectly meager in the transitive sense (`IsPMT`). -/
theorem not_isPMT_image_cantorSquareAddHomeomorph {X : Set ((ℕ → Bool) × (ℕ → Bool))}
    (hX : ∀ G : Set ((ℕ → Bool) × (ℕ → Bool)), IsOpen G → X ⊆ G →
      ∃ x : ℕ → Bool, verticalSlice G x = Set.univ) :
    ¬ IsPMT (cantorSquareAddHomeomorph '' X) := by
  intro hPMT
  let f : List Bool → (ℕ → Bool) → (ℕ → Bool) := fun u z ↦ cantorOddEmbed (PiNat.prependWord u z)
  have hf_perf : ∀ u : List Bool, (range (f u)).Nonempty ∧ Perfect (range (f u)) := fun u ↦ by
    have hce : Topology.IsClosedEmbedding (f u) :=
      (continuous_cantorOddEmbed.comp (PiNat.continuous_prependWord u)).isClosedEmbedding
        (cantorOddEmbed_injective.comp (PiNat.prependWord_injective u))
    exact nonempty_homeomorph_cantorSpace_iff_nonempty_perfect.mp
      ⟨hce.isEmbedding.toHomeomorph.symm⟩
  obtain ⟨w, hw_surj⟩ := exists_surjective_nat (List Bool)
  obtain ⟨F, hF_comp, hX_sub, havoid⟩ :=
    (isPMT_iff_forall_seq_perfect.mp hPMT) (fun k ↦ range (f (w k))) fun k ↦ hf_perf (w k)
  have hslice_nd : ∀ (m : ℕ) (x : ℕ → Bool),
      IsNowhereDense (verticalSlice (cantorSquareAddHomeomorph ⁻¹' F m) x) := fun m x ↦ by
    let S : Set (ℕ → Bool) := verticalSlice (cantorSquareAddHomeomorph ⁻¹' F m) x
    have hS_closed : IsClosed S :=
      isClosed_verticalSlice ((hF_comp m).isClosed.preimage cantorSquareAddHomeomorph.continuous) x
    refine hS_closed.isNowhereDense_iff.mpr (eq_empty_iff_forall_notMem.mpr fun y₀ hy₀ ↦ ?_)
    obtain ⟨V, ⟨_, d, rfl⟩, hy₀V, hVS⟩ :=
      (PiNat.isTopologicalBasis_cylinders fun _ : ℕ ↦ Bool).exists_subset_of_mem_open
        hy₀ isOpen_interior
    let u : List Bool := (PiNat.res y₀ d).reverse
    have hcyl_sub : PiNat.wordCylinder u ⊆ S := by
      rw [show u = (PiNat.res y₀ d).reverse from rfl, PiNat.wordCylinder_reverse_res,
        PiNat.mem_cylinder_iff_eq.mp hy₀V]
      exact hVS.trans interior_subset
    obtain ⟨k, hk⟩ := hw_surj u
    refine havoid k m (cantorEvenEmbed x) ?_
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact hcyl_sub (hk ▸ PiNat.prependWord_mem_wordCylinder (w k) z)
  let M : ℕ → Set ((ℕ → Bool) × (ℕ → Bool)) :=
    fun n ↦ cantorSquareAddHomeomorph ⁻¹' (⋃ i ∈ Finset.Iic n, F i)
  obtain ⟨D, hD_comp, hD_disj, hD_proj⟩ := exists_isCompact_disjoint_iUnion_fst_image_eq_univ
    (M := M)
    (fun _ _ hle ↦
      preimage_mono (biUnion_mono (Finset.Iic_subset_Iic.mpr hle) fun _ _ ↦ Subset.rfl))
    (fun n ↦ ((Finset.finite_toSet _).isClosed_biUnion fun i _ ↦ (hF_comp i).isClosed).preimage
      cantorSquareAddHomeomorph.continuous)
    (fun n x ↦ by
      rw [show verticalSlice (M n) x =
          ⋃ i ∈ Finset.Iic n, verticalSlice (cantorSquareAddHomeomorph ⁻¹' F i) x by
        ext y; simp [M]]
      exact isNowhereDense_biUnion_finset (Finset.Iic n) fun i _ ↦ hslice_nd i x)
  have hX_sub_M : X ⊆ ⋃ n, M n := fun p hp ↦ by
    rcases mem_iUnion.mp (hX_sub (mem_image_of_mem cantorSquareAddHomeomorph hp)) with ⟨n, hpn⟩
    exact mem_iUnion.mpr ⟨n, mem_biUnion (Finset.mem_Iic.mpr le_rfl) hpn⟩
  obtain ⟨x, hx_univ⟩ := hX Dᶜ hD_comp.isClosed.isOpen_compl
    (hX_sub_M.trans (disjoint_left.mp hD_disj.symm))
  have hx_mem : x ∈ Prod.fst '' D := hD_proj.symm ▸ mem_univ x
  rcases hx_mem with ⟨⟨x', y⟩, hpD, rfl⟩
  exact (show y ∈ verticalSlice Dᶜ x' from hx_univ.symm ▸ mem_univ y) hpD

/-- If every open neighborhood `G` of `X ⊆ (ℕ → Bool) × (ℕ → Bool)` admits a full vertical fiber
`verticalSlice G x = Set.univ`, then `X` has a homeomorphic copy `Y ⊆ (ℕ → Bool)` that is not PMT.
-/
theorem exists_homeomorph_not_isPMT {X : Set ((ℕ → Bool) × (ℕ → Bool))}
    (hX : ∀ G : Set ((ℕ → Bool) × (ℕ → Bool)), IsOpen G → X ⊆ G →
      ∃ x : ℕ → Bool, verticalSlice G x = Set.univ) :
    ∃ Y : Set (ℕ → Bool), Nonempty (X ≃ₜ Y) ∧ ¬ IsPMT Y :=
  ⟨cantorSquareAddHomeomorph '' X,
   ⟨cantorSquareAddHomeomorph.image X⟩,
   not_isPMT_image_cantorSquareAddHomeomorph hX⟩

/-! ### 3. Measure-one vertical slice approximations (`l1`, `c1`, `cor:c2`) -/

private lemma isOpen_setOf_verticalSlice_eq_univ {O : Set ((ℕ → Bool) × (ℕ → Bool))}
    (hO : IsOpen O) : IsOpen {x : ℕ → Bool | verticalSlice O x = Set.univ} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  have hsub : ({x} : Set (ℕ → Bool)) ×ˢ (Set.univ : Set (ℕ → Bool)) ⊆ O := by
    rintro ⟨x', y⟩ ⟨rfl, -⟩
    exact show y ∈ verticalSlice O x' from hx.symm ▸ mem_univ y
  obtain ⟨U, V, hUo, _, hxU, hVuniv, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hO hsub
  refine ⟨U, fun x' hx' ↦ eq_univ_iff_forall.mpr fun y ↦ ?_, hUo, hxU rfl⟩
  exact hUV ⟨hx', hVuniv (mem_univ y)⟩

private lemma isGδ_setOf_verticalSlice_eq_univ {G : Set ((ℕ → Bool) × (ℕ → Bool))}
    (hG : IsGδ G) : IsGδ {x : ℕ → Bool | verticalSlice G x = Set.univ} := by
  obtain ⟨O, hO, rfl⟩ := isGδ_iff_eq_iInter_nat.mp hG
  have heq : {x : ℕ → Bool | verticalSlice (⋂ n, O n) x = Set.univ} =
      ⋂ n, {x : ℕ → Bool | verticalSlice (O n) x = Set.univ} := by
    ext x
    simp only [Set.mem_ofPred_eq, verticalSlice_iInter, eq_univ_iff_forall, mem_iInter]
    exact forall_comm
  rw [heq]
  exact IsGδ.iInter_of_isOpen fun n ↦ isOpen_setOf_verticalSlice_eq_univ (hO n)

private lemma le_one_of_forall_ofReal_one_sub_inv_lt {s : ℝ≥0∞}
    (h : ∀ m : ℕ, ENNReal.ofReal (1 - 1 / ((m : ℝ) + 2)) ≤ s) : 1 ≤ s := by
  have htend_real : Tendsto (fun m : ℕ ↦ (1 : ℝ) - 1 / ((m : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1) |>.congr
        fun m ↦ by simp [add_assoc]; norm_num)
  rw [sub_zero] at htend_real
  have htend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (1 - 1 / ((m : ℝ) + 2))) atTop (𝓝 1) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.continuous_ofReal.tendsto 1).comp htend_real
  exact le_of_tendsto htend (Eventually.of_forall h)

/-- Compact approximation inside an open set with measure-one vertical slices: if
`O ⊆ (ℕ → Bool) × (ℕ → Bool)` is open with `cantorMeasure (verticalSlice O x) = 1` for all `x` and
`0 < a < 1`, then there exists a compact `K ⊆ O` such that
`ENNReal.ofReal (1 - a) < cantorMeasure (verticalSlice K x)` for all `x`. -/
theorem exists_isCompact_subset_of_isOpen_slice_measure_one
    {O : Set ((ℕ → Bool) × (ℕ → Bool))} (hO : IsOpen O)
    (hslice : ∀ x : ℕ → Bool, cantorMeasure (verticalSlice O x) = 1)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ K : Set ((ℕ → Bool) × (ℕ → Bool)), IsCompact K ∧ K ⊆ O ∧
      ∀ x : ℕ → Bool, ENNReal.ofReal (1 - a) < cantorMeasure (verticalSlice K x) := by
  classical
  have ha_pos : (0 : ℝ≥0∞) < ENNReal.ofReal a := ENNReal.ofReal_pos.mpr ha0
  have hex : ∀ x : ℕ → Bool, ∃ U V : Set (ℕ → Bool),
      IsOpen U ∧ cantorMeasure U < ENNReal.ofReal a ∧ IsClopen V ∧ x ∈ V ∧
      ∀ x' ∈ V, (verticalSlice O x')ᶜ ⊆ U := fun x ↦ by
    have h0 : cantorMeasure (verticalSlice O x)ᶜ = 0 :=
      (cantorMeasure_compl_eq_zero_iff
        (isOpen_verticalSlice hO x).measurableSet.nullMeasurableSet).mpr (hslice x)
    obtain ⟨U, hUx, hUo, hμU⟩ :=
      exists_isOpen_lt_of_lt (verticalSlice O x)ᶜ (ENNReal.ofReal a) (h0 ▸ ha_pos)
    let O' : Set ((ℕ → Bool) × (ℕ → Bool)) := O ∪ (Set.univ ×ˢ U)
    have hO'_open : IsOpen O' := hO.union (isOpen_univ.prod hUo)
    have hx_O' : x ∈ {x' : ℕ → Bool | verticalSlice O' x' = Set.univ} := by
      refine eq_univ_iff_forall.mpr fun y ↦ ?_
      by_cases hy : y ∈ verticalSlice O x
      · exact Or.inl hy
      · exact Or.inr ⟨trivial, hUx hy⟩
    obtain ⟨V, hVcl, hxV, hVsub⟩ :=
      exists_isClopen_mem_of_isOpen (isOpen_setOf_verticalSlice_eq_univ hO'_open) hx_O'
    refine ⟨U, V, hUo, hμU, hVcl, hxV, fun x' hx' y hy ↦ ?_⟩
    have hmem : y ∈ verticalSlice O' x' := (hVsub hx').symm ▸ mem_univ y
    exact hmem.elim (fun h ↦ False.elim (hy h)) And.right
  choose U V hUo hμU hVcl hxV hVU using hex
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V (fun x ↦ (hVcl x).isOpen)
    fun x _ ↦ mem_iUnion.mpr ⟨x, hxV x⟩
  let L : List (ℕ → Bool) := s.toList
  let m : ℕ := L.length
  let V' : Fin m → Set (ℕ → Bool) := fun i ↦
    V L[i.1] \ ⋃ j ∈ Finset.Iio i, V L[j.1]
  have hV'_clopen : ∀ i : Fin m, IsClopen (V' i) := fun i ↦
    (hVcl L[i.1]).diff ((Finset.finite_toSet _).isClopen_biUnion fun j _ ↦ hVcl L[j.1])
  have hV'_disj : Pairwise (Disjoint on V') := fun i₁ i₂ hne ↦ by
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact disjoint_left.mpr fun z hz₁ hz₂ ↦
        hz₂.2 (mem_biUnion (Finset.mem_Iio.mpr hlt) hz₁.1)
    · exact False.elim (hne rfl)
    · exact disjoint_left.mpr fun z hz₁ hz₂ ↦
        hz₁.2 (mem_biUnion (Finset.mem_Iio.mpr hgt) hz₂.1)
  have hV'_cov : ∀ z : ℕ → Bool, ∃ i : Fin m, z ∈ V' i := fun z ↦ by
    rcases mem_iUnion₂.mp (hs (mem_univ z)) with ⟨x, hxs, hzV⟩
    obtain ⟨k₀, hk₀_lt, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hxs)
    have hex_k : ∃ k : ℕ, ∃ hk : k < m, z ∈ V L[k] := ⟨k₀, hk₀_lt, hzV⟩
    let k := Nat.find hex_k
    obtain ⟨hk_lt, hzk⟩ := Nat.find_spec hex_k
    refine ⟨⟨k, hk_lt⟩, hzk, ?_⟩
    rintro hprev
    rcases mem_iUnion₂.mp hprev with ⟨j, hj, hzj⟩
    have hjlt : j < ⟨k, hk_lt⟩ := Finset.mem_Iio.mp hj
    exact Nat.find_min hex_k hjlt ⟨j.2, hzj⟩
  let W : Set ((ℕ → Bool) × (ℕ → Bool)) := ⋃ i : Fin m, V' i ×ˢ U L[i.1]
  have hW_open : IsOpen W := isOpen_iUnion fun i ↦ (hV'_clopen i).isOpen.prod (hUo L[i.1])
  have hOc_sub : Oᶜ ⊆ W := fun ⟨z, y⟩ hzy ↦ by
    obtain ⟨i, hzi⟩ := hV'_cov z
    exact mem_iUnion.mpr ⟨i, hzi, hVU L[i.1] z hzi.1 hzy⟩
  refine ⟨Wᶜ, hW_open.isClosed_compl.isCompact, compl_subset_comm.mp hOc_sub, fun z ↦ ?_⟩
  obtain ⟨i, hzi⟩ := hV'_cov z
  have hWz_eq : verticalSlice W z = U L[i.1] := by
    ext y; simp only [W, verticalSlice_iUnion, mem_iUnion]
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hy ↦ ⟨i, hzi, hy⟩⟩
    have hji : j = i := by_contra fun hne ↦ disjoint_left.mp (hV'_disj hne) hj.1 hzi
    subst hji; exact hj.2
  have hsum_meas :
      cantorMeasure (verticalSlice W z) + cantorMeasure (verticalSlice Wᶜ z) = 1 := by
    rw [verticalSlice_compl,
      measure_add_measure_compl (isOpen_verticalSlice hW_open z).measurableSet, cantorMeasure_univ]
  have hsum_real : ENNReal.ofReal a + ENNReal.ofReal (1 - a) = 1 := by
    rw [← ENNReal.ofReal_add ha0.le (sub_nonneg.mpr ha1.le), add_sub_cancel, ENNReal.ofReal_one]
  have hWz_lt : cantorMeasure (verticalSlice W z) < ENNReal.ofReal a := hWz_eq ▸ hμU L[i.1]
  by_contra hle
  have hlt_sum : cantorMeasure (verticalSlice W z) + cantorMeasure (verticalSlice Wᶜ z) <
      ENNReal.ofReal a + ENNReal.ofReal (1 - a) :=
    ENNReal.add_lt_add_of_lt_of_le (measure_ne_top _ _) hWz_lt (not_lt.mp hle)
  rw [hsum_meas, hsum_real] at hlt_sum
  exact lt_irrefl _ hlt_sum

/-- Compact approximation inside a $G_\delta$-set with measure-one vertical slices: if
`G ⊆ (ℕ → Bool) × (ℕ → Bool)` is $G_\delta$ with `cantorMeasure (verticalSlice G x) = 1` for all `x`
and `0 < a < 1`, then there exists a compact `K ⊆ G` such that
`ENNReal.ofReal (1 - a) < cantorMeasure (verticalSlice K x)` for all `x`. -/
theorem exists_isCompact_subset_of_isGδ_slice_measure_one
    {G : Set ((ℕ → Bool) × (ℕ → Bool))} (hG : IsGδ G)
    (hslice : ∀ x : ℕ → Bool, cantorMeasure (verticalSlice G x) = 1)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ K : Set ((ℕ → Bool) × (ℕ → Bool)), IsCompact K ∧ K ⊆ G ∧
      ∀ x : ℕ → Bool, ENNReal.ofReal (1 - a) < cantorMeasure (verticalSlice K x) := by
  obtain ⟨O, hO_open, rfl⟩ := isGδ_iff_eq_iInter_nat.mp hG
  have hO_slice : ∀ (n : ℕ) (x : ℕ → Bool), cantorMeasure (verticalSlice (O n) x) = 1 :=
    fun n x ↦ le_antisymm prob_le_one
      (hslice x ▸ measure_mono (verticalSlice_iInter O x ▸ iInter_subset _ n))
  have ha_step : ∀ n : ℕ, 0 < a / 2 ^ (n + 2) ∧ a / 2 ^ (n + 2) < 1 := fun n ↦ by
    have hpow : (1 : ℝ) ≤ 2 ^ (n + 2) := one_le_pow₀ (by norm_num)
    exact ⟨div_pos ha0 (by positivity), (div_le_self ha0.le hpow).trans_lt ha1⟩
  choose K hK_comp hK_sub hK_meas using fun n ↦
    exists_isCompact_subset_of_isOpen_slice_measure_one (hO_open n) (hO_slice n)
      (ha_step n).1 (ha_step n).2
  refine ⟨⋂ n, K n, (isClosed_iInter fun n ↦ (hK_comp n).isClosed).isCompact,
    iInter_mono hK_sub, fun x ↦ ?_⟩
  have hKc_le : ∀ n : ℕ,
      cantorMeasure (verticalSlice (K n) x)ᶜ ≤ ENNReal.ofReal (a / 2 ^ (n + 2)) := fun n ↦ by
    have hsum1 : cantorMeasure (verticalSlice (K n) x) +
        cantorMeasure (verticalSlice (K n) x)ᶜ = 1 := by
      rw [measure_add_measure_compl (isClosed_verticalSlice (hK_comp n).isClosed x).measurableSet,
        cantorMeasure_univ]
    have hsum2 : ENNReal.ofReal (1 - a / 2 ^ (n + 2)) +
        ENNReal.ofReal (a / 2 ^ (n + 2)) = 1 := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr (ha_step n).2.le) (ha_step n).1.le,
        sub_add_cancel, ENNReal.ofReal_one]
    by_contra hgt
    have hlt_sum := ENNReal.add_lt_add (hK_meas n x) (not_le.mp hgt)
    rw [hsum2, hsum1] at hlt_sum
    exact lt_irrefl _ hlt_sum
  have htsum_eq : (∑' n : ℕ, ENNReal.ofReal (a / 2 ^ (n + 2))) = ENNReal.ofReal (a / 2) := by
    have hterm : ∀ n : ℕ, ENNReal.ofReal (a / 2 ^ (n + 2)) =
        ENNReal.ofReal (a / 4) * ((2 : ℝ≥0∞)⁻¹ ^ n) := fun n ↦ by
      rw [show a / 2 ^ (n + 2) = (a / 4) * ((2 : ℝ)⁻¹ ^ n) by
        rw [pow_add, inv_pow]; field_simp; norm_num,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    simp_rw [hterm]
    have hsub_half : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ :=
      ENNReal.sub_eq_of_eq_add (by norm_num) ENNReal.inv_two_add_inv_two.symm
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, hsub_half, inv_inv,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hcompl_lt : cantorMeasure (verticalSlice (⋂ n, K n) x)ᶜ < ENNReal.ofReal a := by
    rw [verticalSlice_iInter, compl_iInter]
    calc
      cantorMeasure (⋃ n, (verticalSlice (K n) x)ᶜ)
        ≤ ∑' n : ℕ, cantorMeasure (verticalSlice (K n) x)ᶜ := measure_iUnion_le _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (a / 2 ^ (n + 2)) := tsum_le_tsum hKc_le
      _ = ENNReal.ofReal (a / 2) := htsum_eq
      _ < ENNReal.ofReal a := ENNReal.ofReal_lt_ofReal_iff ha0 |>.mpr (half_lt_self ha0)
  have hsum_meas : cantorMeasure (verticalSlice (⋂ n, K n) x)ᶜ +
      cantorMeasure (verticalSlice (⋂ n, K n) x) = 1 := by
    rw [add_comm, measure_add_measure_compl
      (isClosed_verticalSlice (isClosed_iInter fun n ↦ (hK_comp n).isClosed) x).measurableSet,
      cantorMeasure_univ]
  have hsum_real : ENNReal.ofReal a + ENNReal.ofReal (1 - a) = 1 := by
    rw [← ENNReal.ofReal_add ha0.le (sub_nonneg.mpr ha1.le), add_sub_cancel, ENNReal.ofReal_one]
  by_contra hle
  have hlt_sum := ENNReal.add_lt_add_of_lt_of_le (measure_ne_top _ _) hcompl_lt (not_lt.mp hle)
  rw [hsum_meas, hsum_real] at hlt_sum
  exact lt_irrefl _ hlt_sum

/-- $\sigma$-compact approximation inside a $G_\delta$-set with measure-one vertical slices: if
`G ⊆ (ℕ → Bool) × (ℕ → Bool)` is $G_\delta$ with `cantorMeasure (verticalSlice G x) = 1` for all
`x`, then there exists a $\sigma$-compact `F ⊆ G` with `cantorMeasure (verticalSlice F x) = 1` for
all `x`. -/
theorem exists_isSigmaCompact_subset_of_isGδ_slice_measure_one
    {G : Set ((ℕ → Bool) × (ℕ → Bool))} (hG : IsGδ G)
    (hslice : ∀ x : ℕ → Bool, cantorMeasure (verticalSlice G x) = 1) :
    ∃ F : Set ((ℕ → Bool) × (ℕ → Bool)), IsSigmaCompact F ∧ F ⊆ G ∧
      ∀ x : ℕ → Bool, cantorMeasure (verticalSlice F x) = 1 := by
  have ha_bounds : ∀ m : ℕ, 0 < (1 : ℝ) / (m + 2) ∧ (1 : ℝ) / (m + 2) < 1 := fun m ↦
    ⟨by positivity, div_lt_one (by positivity) |>.mpr (by linarith)⟩
  choose K hK_comp hK_sub hK_meas using fun m ↦
    exists_isCompact_subset_of_isGδ_slice_measure_one hG hslice (ha_bounds m).1 (ha_bounds m).2
  refine ⟨⋃ m, K m, ⟨K, hK_comp, rfl⟩, iUnion_subset hK_sub, fun x ↦ le_antisymm prob_le_one ?_⟩
  refine le_one_of_forall_ofReal_one_sub_inv_lt fun m ↦ (hK_meas m x).le.trans (measure_mono ?_)
  rw [verticalSlice_iUnion]
  exact subset_iUnion (fun i ↦ verticalSlice (K i) x) m

private lemma exists_isSigmaCompact_subset_full_slice_compl_null
    {G : Set ((ℕ → Bool) × (ℕ → Bool))} (hG : IsGδ G)
    (hslice : ∀ x : ℕ → Bool, cantorMeasure (verticalSlice G x) = 1)
    (hfull : cantorMeasure {x : ℕ → Bool | verticalSlice G x = Set.univ} = 1) :
    ∃ F : Set ((ℕ → Bool) × (ℕ → Bool)), IsSigmaCompact F ∧ F ⊆ G ∧
      (∀ x : ℕ → Bool, cantorMeasure (verticalSlice F x) = 1) ∧
      cantorMeasure {x : ℕ → Bool | verticalSlice F x = Set.univ}ᶜ = 0 := by
  obtain ⟨F', hF'_sig, hF'_sub, hF'_slice⟩ :=
    exists_isSigmaCompact_subset_of_isGδ_slice_measure_one hG hslice
  let S : Set (ℕ → Bool) := {x : ℕ → Bool | verticalSlice G x = Set.univ}
  have hS_meas : MeasurableSet S := (isGδ_setOf_verticalSlice_eq_univ hG).measurableSet
  have hK_ex : ∀ m : ℕ, ∃ A : Set (ℕ → Bool), A ⊆ S ∧ IsCompact A ∧
      ENNReal.ofReal (1 - 1 / ((m : ℝ) + 2)) < cantorMeasure A := fun m ↦ by
    have hlt : ENNReal.ofReal (1 - 1 / ((m : ℝ) + 2)) < cantorMeasure S := by
      rw [hfull, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff one_pos |>.mpr (by
        have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
        linarith)
    exact hS_meas.exists_lt_isCompact hlt
  choose A hA_sub hA_comp hA_meas using hK_ex
  let B : Set (ℕ → Bool) := ⋃ m, A m
  have hB_sig : IsSigmaCompact B := ⟨A, hA_comp, rfl⟩
  have hB_meas : MeasurableSet B := (isFsigma_iff_isSigmaCompact.mpr hB_sig).measurableSet
  have hB_one : cantorMeasure B = 1 := le_antisymm prob_le_one
    (le_one_of_forall_ofReal_one_sub_inv_lt fun m ↦
      (hA_meas m).le.trans (measure_mono (subset_iUnion A m)))
  let F : Set ((ℕ → Bool) × (ℕ → Bool)) := F' ∪ (B ×ˢ Set.univ)
  have hF_sig : IsSigmaCompact F := by
    obtain ⟨K', hK', rfl⟩ := hF'_sig
    refine isFsigma_iff_isSigmaCompact.mp ((isFsigma_iff_isSigmaCompact.mpr ⟨K', hK', rfl⟩).union
      (isFsigma_iff.mpr ⟨fun m ↦ A m ×ˢ Set.univ,
        fun m ↦ (hA_comp m).isClosed.prod isClosed_univ, ?_⟩))
    ext ⟨x, y⟩; simp [B]
  have hF_sub : F ⊆ G := union_subset hF'_sub fun ⟨x, y⟩ ⟨hxB, _⟩ ↦ by
    rcases mem_iUnion.mp hxB with ⟨m, hxm⟩
    have hxS : verticalSlice G x = Set.univ := hA_sub m hxm
    exact show y ∈ verticalSlice G x from hxS.symm ▸ mem_univ y
  have hB_sub_full : B ⊆ {x : ℕ → Bool | verticalSlice F x = Set.univ} := fun x hxB ↦
    eq_univ_iff_forall.mpr fun y ↦ Or.inr ⟨hxB, trivial⟩
  exact ⟨F, hF_sig, hF_sub,
    fun x ↦ le_antisymm prob_le_one
      (hF'_slice x ▸ measure_mono (verticalSlice_union F' (B ×ˢ Set.univ) x ▸ subset_union_left)),
    measure_mono_null (compl_subset_compl.mpr hB_sub_full)
      ((cantorMeasure_compl_eq_zero_iff hB_meas.nullMeasurableSet).mpr hB_one)⟩

/-- Simultaneous $\sigma$-compact approximation for measure-one and full vertical slices: if
`G ⊆ (ℕ → Bool) × (ℕ → Bool)` is $G_\delta$ with `cantorMeasure (verticalSlice G x) = 1` for all `x`
and `cantorMeasure {x | verticalSlice G x = Set.univ} = 1`, then there exists a $\sigma$-compact
`F ⊆ G` satisfying both slice conditions. -/
theorem exists_isSigmaCompact_subset_of_isGδ_full_slice_measure_one
    {G : Set ((ℕ → Bool) × (ℕ → Bool))} (hG : IsGδ G)
    (hslice : ∀ x : ℕ → Bool, cantorMeasure (verticalSlice G x) = 1)
    (hfull : cantorMeasure {x : ℕ → Bool | verticalSlice G x = Set.univ} = 1) :
    ∃ F : Set ((ℕ → Bool) × (ℕ → Bool)), IsSigmaCompact F ∧ F ⊆ G ∧
      (∀ x : ℕ → Bool, cantorMeasure (verticalSlice F x) = 1) ∧
      cantorMeasure {x : ℕ → Bool | verticalSlice F x = Set.univ} = 1 := by
  obtain ⟨F, hF_sig, hF_sub, hF_slice, hF_compl⟩ :=
    exists_isSigmaCompact_subset_full_slice_compl_null hG hslice hfull
  have hnm : NullMeasurableSet {x : ℕ → Bool | verticalSlice F x = Set.univ} cantorMeasure := by
    rw [← compl_compl {x : ℕ → Bool | verticalSlice F x = Set.univ}]
    exact (NullMeasurableSet.of_null hF_compl).compl
  exact ⟨F, hF_sig, hF_sub, hF_slice, (cantorMeasure_compl_eq_zero_iff hnm).mp hF_compl⟩

/-! ### 4. Transfinite construction of a Hurewicz $\lambda'$-set projecting onto $2^\omega$ -/

private lemma exists_isGδ_ambient_inter_eq {E : Type*} [TopologicalSpace E] {T : Set E}
    {S : Set T} (hS : IsGδ S) : ∃ G : Set E, IsGδ G ∧ ((↑) : T → E) ⁻¹' G = S := by
  obtain ⟨U, hUo, rfl⟩ := isGδ_iff_eq_iInter_nat.mp hS
  choose W hWo hW_eq using fun n ↦ isOpen_induced_iff.mp (hUo n)
  exact ⟨⋂ n, W n, IsGδ.iInter_of_isOpen hWo, by rw [preimage_iInter]; simp_rw [hW_eq]⟩

private lemma countable_compl_infinitelyManyTrue :
    (Descriptive.infinitelyManyTrue)ᶜ.Countable := by
  let pad : List Bool → (ℕ → Bool) := fun w ↦ PiNat.prependWord w (fun _ ↦ false)
  refine (countable_range pad).mono fun ω hω ↦ ?_
  rw [mem_compl_iff, Descriptive.mem_infinitelyManyTrue_iff] at hω
  push Not at hω
  rcases hω with ⟨m, hm⟩
  let w : List Bool := (PiNat.res ω m).reverse
  refine ⟨w, funext fun i ↦ ?_⟩
  have hwlen : w.length = m := by simp [w]
  rcases lt_or_ge i m with hi | hi
  · change PiNat.prependWord w (fun _ ↦ false) i = ω i
    rw [PiNat.prependWord_apply_of_lt (hwlen ▸ hi)]
    have hmem : ω ∈ PiNat.wordCylinder w := by
      rw [PiNat.wordCylinder_reverse_res]; exact PiNat.self_mem_cylinder ω m
    exact (PiNat.mem_wordCylinder_iff.mp hmem i (hwlen ▸ hi)).symm
  · change PiNat.prependWord w (fun _ ↦ false) i = ω i
    rw [PiNat.prependWord_apply_of_le (hwlen ▸ hi)]
    exact (Bool.eq_false_iff.mpr (hm i hi)).symm

/-- Every Hurewicz $\lambda'$-subset of a compact totally disconnected metrizable space is totally
imperfect. -/
theorem IsHurewiczSet.isTotallyImperfect_of_isLambdaPrimeSet {E : Type*} [TopologicalSpace E]
    [MetrizableSpace E] [CompactSpace E] [TotallyDisconnectedSpace E] {X : Set E}
    (hH : IsHurewiczSet X) (hL : IsLambdaPrimeSet X) :
    Descriptive.IsTotallyImperfect X := by
  rw [Descriptive.isTotallyImperfect_iff]
  intro P hP hne hPX
  obtain ⟨e⟩ := nonempty_homeomorph_cantorSpace_iff_nonempty_perfect.mpr ⟨hne, hP⟩
  let C₀ : Set P := e ⁻¹' (Descriptive.infinitelyManyTrue)ᶜ
  let A : Set E := ((↑) : P → E) '' C₀
  have hA_cnt : A.Countable :=
    (countable_compl_infinitelyManyTrue.preimage e.injective).image _
  have hAP : A ⊆ P := Subtype.coe_image_subset P C₀
  have hAX : A ⊆ X := hAP.trans hPX
  obtain ⟨G_A, hG_A, hG_A_pre⟩ :=
    exists_isGδ_ambient_inter_eq (isLambdaPrimeSet_iff.mp hL A hA_cnt)
  have hX_inter_GA : X ∩ G_A = A := by
    ext z; refine ⟨fun ⟨hzX, hzG⟩ ↦ ?_, fun hzA ↦ ⟨hAX hzA, ?_⟩⟩
    · have hmem : (⟨z, Or.inl hzX⟩ : ↑(X ∪ A)) ∈ ((↑) : ↑(X ∪ A) → E) ⁻¹' G_A := hzG
      rw [hG_A_pre] at hmem; exact hmem
    · have hmem : (⟨z, Or.inr hzA⟩ : ↑(X ∪ A)) ∈ ((↑) : ↑(X ∪ A) → E) ⁻¹' A := hzA
      rw [← hG_A_pre] at hmem; exact hmem
  have hF_PA : IsFsigma (G_Aᶜ ∩ P) :=
    (isFsigma_iff_isGδ_compl.mpr (by rw [compl_compl]; exact hG_A)).inter_isClosed hP.closed
  have hpre_eq : ((↑) : X → E) ⁻¹' (P \ A) = ((↑) : X → E) ⁻¹' (G_Aᶜ ∩ P) := by
    ext x; simp only [mem_preimage, Set.mem_sdiff, mem_inter_iff, mem_compl_iff]
    refine ⟨fun ⟨hxP, hxA⟩ ↦ ⟨fun hxG ↦ hxA (hX_inter_GA ▸ ⟨x.2, hxG⟩), hxP⟩,
      fun ⟨hxGc, hxP⟩ ↦ ⟨hxP, fun hxA ↦ hxGc (hX_inter_GA ▸ hxA).2⟩⟩
  have hH_PA : IsHurewiczSet (P \ A) := hH.of_isFsigma_subset (sdiff_subset.trans hPX)
    (hpre_eq ▸ hF_PA.preimage continuous_subtype_val)
  have hto_mem : ∀ y : ↑Descriptive.infinitelyManyTrue, (e.symm y.1).1 ∈ P \ A := fun y ↦
    ⟨(e.symm y.1).2, by
      rintro ⟨p, hpC₀, hpEq⟩
      have hpeq : p = e.symm y.1 := Subtype.val_injective hpEq
      have hy_not : e p ∈ (Descriptive.infinitelyManyTrue)ᶜ := hpC₀
      rw [hpeq, e.apply_symm_apply] at hy_not
      exact hy_not y.2⟩
  have hinv_mem : ∀ z : ↑(P \ A), e ⟨z.1, z.2.1⟩ ∈ Descriptive.infinitelyManyTrue := fun z ↦ by
    by_contra hnot
    exact z.2.2 ⟨⟨z.1, z.2.1⟩, hnot, rfl⟩
  let e_PA : ↑Descriptive.infinitelyManyTrue ≃ₜ ↑(P \ A) :=
    { toFun := fun y ↦ ⟨(e.symm y.1).1, hto_mem y⟩
      invFun := fun z ↦ ⟨e ⟨z.1, z.2.1⟩, hinv_mem z⟩
      left_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      right_inv := fun z ↦ Subtype.ext <| by
        dsimp only
        exact congr_arg Subtype.val (e.symm_apply_apply ⟨z.1, z.2.1⟩)
      continuous_toFun := Continuous.subtype_mk
        (continuous_subtype_val.comp (e.symm.continuous.comp continuous_subtype_val)) hto_mem
      continuous_invFun := Continuous.subtype_mk
        (e.continuous.comp (Continuous.subtype_mk continuous_subtype_val fun z ↦ z.2.1))
        hinv_mem }
  let ψ : ↑(Set.univ : Set (ℕ → ℕ)) ≃ₜ ↑(P \ A) :=
    (Homeomorph.Set.univ (ℕ → ℕ)).trans (Descriptive.baireHomeomorphInfinitelyManyTrue.trans e_PA)
  exact not_isHurewiczSet_univ_baire ((isHurewiczSet_of_homeomorph ψ).mpr hH_PA)

private lemma mk_cantorSpace_eq_c : #(ℕ → Bool) = 𝔠 := by
  rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_aleph0,
    Cardinal.lift_id', Cardinal.two_power_aleph0]

private lemma card_isGδ_le_c (Z : Type) [TopologicalSpace Z] [SecondCountableTopology Z] :
    #{G : Set Z | IsGδ G} ≤ 𝔠 := by
  let φ : (ℕ → {U : Set Z | IsOpen U}) → {G : Set Z | IsGδ G} :=
    fun U ↦ ⟨⋂ n, (U n).1, IsGδ.iInter_of_isOpen fun n ↦ (U n).2⟩
  have hφ : Surjective φ := fun ⟨G, hG⟩ ↦ by
    obtain ⟨U, hUo, rfl⟩ := isGδ_iff_eq_iInter_nat.mp hG
    exact ⟨fun n ↦ ⟨U n, hUo n⟩, Subtype.ext rfl⟩
  have hopen_le : #{U : Set Z | IsOpen U} ≤ 𝔠 := by
    let eqv : {U : Set Z | IsOpen U} ≃ {C : Set Z | IsClosed C} :=
      { toFun := fun U ↦ ⟨U.1ᶜ, U.2.isClosed_compl⟩
        invFun := fun C ↦ ⟨C.1ᶜ, C.2.isOpen_compl⟩
        left_inv := fun U ↦ Subtype.ext (compl_compl U.1)
        right_inv := fun C ↦ Subtype.ext (compl_compl C.1) }
    rw [Cardinal.mk_congr eqv]; exact Descriptive.card_isClosed_le_continuum Z
  calc
    #{G : Set Z | IsGδ G} ≤ #(ℕ → {U : Set Z | IsOpen U}) := Cardinal.mk_le_of_surjective hφ
    _ = #{U : Set Z | IsOpen U} ^ ℵ₀ := by
      rw [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_id']
    _ ≤ 𝔠 ^ ℵ₀ := Cardinal.power_le_power_right hopen_le
    _ = 𝔠 := Cardinal.continuum_power_aleph0

private def InGoodGdelta (G : Set ((ℕ → Bool) × (ℕ → Bool))) : Prop :=
  IsGδ G ∧ (∀ x : ℕ → Bool, cantorMeasure (verticalSlice G x) = 1) ∧
    cantorMeasure {x : ℕ → Bool | verticalSlice G x = Set.univ} = 1

private def InBadGdelta (H : Set ((ℕ → Bool) × (ℕ → Bool))) : Prop :=
  IsGδ H ∧ ¬ InGoodGdelta H

private def InGoodFsigma (F : Set ((ℕ → Bool) × (ℕ → Bool))) : Prop :=
  IsFsigma F ∧ (∀ x : ℕ → Bool, cantorMeasure (verticalSlice F x) = 1) ∧
    cantorMeasure {x : ℕ → Bool | verticalSlice F x = Set.univ}ᶜ = 0

private lemma inGoodGdelta_univ : InGoodGdelta Set.univ :=
  ⟨isOpen_univ.isGδ, fun _ ↦ cantorMeasure_univ, by simp⟩

private lemma inBadGdelta_empty : InBadGdelta ∅ :=
  ⟨isOpen_empty.isGδ, fun h ↦ one_ne_zero ((h.2.1 (fun _ ↦ false)).symm.trans (by simp))⟩

private lemma inGoodGdelta_compl_of_isFsigma_box {E₁ E₂ : Set (ℕ → Bool)}
    (hE₁ : IsFsigma E₁) (hE₁_null : cantorMeasure E₁ = 0)
    (hE₂ : IsFsigma E₂) (hE₂_null : cantorMeasure E₂ = 0) :
    IsFsigma (E₁ ×ˢ E₂) ∧ InGoodGdelta (E₁ ×ˢ E₂)ᶜ := by
  obtain ⟨C₁, hC₁, rfl⟩ := isFsigma_iff.mp hE₁
  obtain ⟨C₂, hC₂, rfl⟩ := isFsigma_iff.mp hE₂
  have hprod_fsig : IsFsigma ((⋃ m, C₁ m) ×ˢ (⋃ n, C₂ n)) := by
    obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ × ℕ)
    refine isFsigma_iff.mpr ⟨fun k ↦ C₁ (g k).1 ×ˢ C₂ (g k).2,
      fun k ↦ (hC₁ (g k).1).prod (hC₂ (g k).2), ?_⟩
    ext ⟨x, y⟩
    simp only [mem_prod, mem_iUnion]
    exact ⟨fun ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ ↦ let ⟨k, hk⟩ := hg (m, n); ⟨k, hk ▸ ⟨hm, hn⟩⟩,
      fun ⟨k, hxk, hyk⟩ ↦ ⟨⟨(g k).1, hxk⟩, ⟨(g k).2, hyk⟩⟩⟩
  have hG : IsGδ ((⋃ m, C₁ m) ×ˢ (⋃ n, C₂ n))ᶜ := isFsigma_iff_isGδ_compl.mp hprod_fsig
  have hE₂c_one : cantorMeasure (⋃ n, C₂ n)ᶜ = 1 :=
    (cantorMeasure_compl_eq_zero_iff
      (hE₂.measurableSet.nullMeasurableSet.compl)).mp (by rwa [compl_compl])
  have hE₁c_one : cantorMeasure (⋃ m, C₁ m)ᶜ = 1 :=
    (cantorMeasure_compl_eq_zero_iff
      (hE₁.measurableSet.nullMeasurableSet.compl)).mp (by rwa [compl_compl])
  refine ⟨hprod_fsig, hG, fun x ↦ ?_, le_antisymm prob_le_one ?_⟩
  · by_cases hx : x ∈ ⋃ m, C₁ m
    · have hsl : verticalSlice ((⋃ m, C₁ m) ×ˢ (⋃ n, C₂ n))ᶜ x = (⋃ n, C₂ n)ᶜ := by
        ext y; simp [hx]
      rw [hsl]; exact hE₂c_one
    · have hsl : verticalSlice ((⋃ m, C₁ m) ×ˢ (⋃ n, C₂ n))ᶜ x = Set.univ := by
        ext y; simp [hx]
      rw [hsl, cantorMeasure_univ]
  · rw [← hE₁c_one]
    refine measure_mono fun x hx ↦ eq_univ_iff_forall.mpr fun y ↦ ?_
    simp only [mem_verticalSlice_iff, mem_compl_iff, mem_prod, not_and]
    exact fun hx₁ ↦ False.elim (hx hx₁)

private abbrev HurStage :=
  {F : Set ((ℕ → Bool) × (ℕ → Bool)) // InGoodFsigma F} ×
    (((ℕ → Bool) × (ℕ → Bool)) × ((ℕ → Bool) × (ℕ → Bool)))

private def hurPrevPts {Idx : Type} [LT Idx] {α : Idx}
    (prev : ∀ β : Idx, β < α → HurStage) : Set ((ℕ → Bool) × (ℕ → Bool)) :=
  (range fun β : {β : Idx // β < α} ↦ (prev β.1 β.2).2.1) ∪
    (range fun β : {β : Idx // β < α} ↦ (prev β.1 β.2).2.2)

private lemma exists_hurStage_step
    (hcov : covNull = Cardinal.boundingNumber) (hb : Cardinal.boundingNumber = 𝔠)
    {α : (Cardinal.continuum.{0}).ord.ToType}
    (Gα : {G : Set ((ℕ → Bool) × (ℕ → Bool)) // InGoodGdelta G})
    (Hα : {H : Set ((ℕ → Bool) × (ℕ → Bool)) // InBadGdelta H})
    (xα : ℕ → Bool)
    (prev : ∀ β : (Cardinal.continuum.{0}).ord.ToType, β < α → HurStage) :
    ∃ st : HurStage,
      hurPrevPts prev ∩ Gα.1 ⊆ st.1.1 ∧ st.1.1 ⊆ Gα.1 ∧
      st.2.1 ∈ st.1.1 ∧ (∀ β (hβ : β < α), st.2.1 ∈ (prev β hβ).1.1) ∧
      st.2.2 ∈ st.1.1 ∧ (∀ β (hβ : β < α), st.2.2 ∈ (prev β hβ).1.1) ∧
      st.2.2 ∉ Hα.1 ∧ st.2.1.1 = xα := by
  have hlt : #{β : (Cardinal.continuum.{0}).ord.ToType // β < α} < 𝔠 :=
    (Cardinal.mk_Iio_lt α (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])).trans_eq
      (Cardinal.mk_ord_toType _)
  have hprev_lt : #(hurPrevPts prev) < 𝔠 :=
    (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum
      (Cardinal.mk_range_le.trans_lt hlt) (Cardinal.mk_range_le.trans_lt hlt))
  have hS_hur : IsHurewiczSet (hurPrevPts prev ∩ Gα.1) :=
    isHurewiczSet_of_card_lt_boundingNumber
      ((Cardinal.mk_le_mk_of_subset inter_subset_left).trans_lt (hb.symm ▸ hprev_lt))
  obtain ⟨E₀, hE₀_fsig, hsub_E₀, hE₀_sub⟩ :=
    isHurewiczSet_iff_forall_isGδ_exists_isFsigma.mp hS_hur Gα.1 Gα.2.1 inter_subset_right
  obtain ⟨F₀, hF₀_sig, hF₀_sub, hF₀_slice, hF₀_compl⟩ :=
    exists_isSigmaCompact_subset_full_slice_compl_null Gα.2.1 Gα.2.2.1 Gα.2.2.2
  let Fα : Set ((ℕ → Bool) × (ℕ → Bool)) := E₀ ∪ F₀
  have hsub_full : {x : ℕ → Bool | verticalSlice F₀ x = Set.univ} ⊆
      {x : ℕ → Bool | verticalSlice Fα x = Set.univ} := fun x hx ↦
    eq_univ_iff_forall.mpr fun y ↦ Or.inr
      (show y ∈ verticalSlice F₀ x from (hx : verticalSlice F₀ x = Set.univ).symm ▸ mem_univ y)
  have hFα_good : InGoodFsigma Fα :=
    ⟨hE₀_fsig.union (isFsigma_iff_isSigmaCompact.mpr hF₀_sig),
     fun x ↦ le_antisymm prob_le_one
       (hF₀_slice x ▸ measure_mono (verticalSlice_union E₀ F₀ x ▸ subset_union_right)),
     measure_mono_null (compl_subset_compl.mpr hsub_full) hF₀_compl⟩
  let Fle : Option {β : (Cardinal.continuum.{0}).ord.ToType // β < α} →
      Set ((ℕ → Bool) × (ℕ → Bool)) :=
    fun o ↦ match o with | none => Fα | some β => (prev β.1 β.2).1.1
  have hFle_good : ∀ o, InGoodFsigma (Fle o) := fun o ↦ by
    cases o with | none => exact hFα_good | some β => exact (prev β.1 β.2).1.2
  have hcard_opt : #(Option {β : (Cardinal.continuum.{0}).ord.ToType // β < α}) < covNull := by
    rw [hcov, hb, Cardinal.mk_option]
    exact Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hlt (Cardinal.nat_lt_continuum 1)
  obtain ⟨yu, hyu⟩ := nonempty_iInter_of_card_lt_covNull hcard_opt
    (F := fun o ↦ verticalSlice (Fle o) xα)
    (fun o ↦ ((hFle_good o).1.verticalSlice xα).measurableSet.nullMeasurableSet)
    (fun o ↦ (hFle_good o).2.1 xα)
  have hex_w : ∃ w : (ℕ → Bool) × (ℕ → Bool), (∀ o, w ∈ Fle o) ∧ w ∉ Hα.1 := by
    by_cases hall_slice : ∀ x : ℕ → Bool, cantorMeasure (verticalSlice Hα.1 x) = 1
    · have hnot_full : cantorMeasure {x : ℕ → Bool | verticalSlice Hα.1 x = Set.univ} ≠ 1 :=
        fun hfull ↦ Hα.2.2 ⟨Hα.2.1, hall_slice, hfull⟩
      let SH : Set (ℕ → Bool) := {x : ℕ → Bool | verticalSlice Hα.1 x = Set.univ}
      have hSH_meas : MeasurableSet SH := (isGδ_setOf_verticalSlice_eq_univ Hα.2.1).measurableSet
      have hSHc_pos : cantorMeasure SHᶜ ≠ 0 :=
        fun h0 ↦ hnot_full ((cantorMeasure_compl_eq_zero_iff hSH_meas.nullMeasurableSet).mp h0)
      have hFull_nm : ∀ o,
          NullMeasurableSet {x : ℕ → Bool | verticalSlice (Fle o) x = Set.univ} cantorMeasure :=
        fun o ↦ by
          rw [← compl_compl {x : ℕ → Bool | verticalSlice (Fle o) x = Set.univ}]
          exact (NullMeasurableSet.of_null (hFle_good o).2.2).compl
      obtain ⟨xw, hxw_inter, hxw_notSH⟩ :=
        nonempty_iInter_inter_of_card_lt_covNull_of_measurableSet hcard_opt hFull_nm
          (fun o ↦ (cantorMeasure_compl_eq_zero_iff (hFull_nm o)).mp (hFle_good o).2.2)
          hSH_meas.compl hSHc_pos
      obtain ⟨yw, hyw_notH⟩ : ∃ yw : ℕ → Bool, yw ∉ verticalSlice Hα.1 xw := by
        by_contra hall_y; push Not at hall_y
        exact hxw_notSH (eq_univ_iff_forall.mpr hall_y)
      refine ⟨(xw, yw), fun o ↦ ?_, hyw_notH⟩
      have hfull_o : verticalSlice (Fle o) xw = Set.univ := mem_iInter.mp hxw_inter o
      exact show yw ∈ verticalSlice (Fle o) xw from hfull_o.symm ▸ mem_univ yw
    · push Not at hall_slice
      rcases hall_slice with ⟨xw, hxw_ne1⟩
      have hHx_meas : MeasurableSet (verticalSlice Hα.1 xw) :=
        (isGδ_verticalSlice Hα.2.1 xw).measurableSet
      have hHxc_pos : cantorMeasure (verticalSlice Hα.1 xw)ᶜ ≠ 0 :=
        fun h0 ↦ hxw_ne1 ((cantorMeasure_compl_eq_zero_iff hHx_meas.nullMeasurableSet).mp h0)
      obtain ⟨yw, hyw_inter, hyw_notH⟩ :=
        nonempty_iInter_inter_of_card_lt_covNull_of_measurableSet hcard_opt
          (F := fun o ↦ verticalSlice (Fle o) xw)
          (fun o ↦ ((hFle_good o).1.verticalSlice xw).measurableSet.nullMeasurableSet)
          (fun o ↦ (hFle_good o).2.1 xw) hHx_meas.compl hHxc_pos
      exact ⟨(xw, yw), fun o ↦ mem_iInter.mp hyw_inter o, hyw_notH⟩
  rcases hex_w with ⟨w, hw_mem, hw_notH⟩
  refine ⟨(⟨Fα, hFα_good⟩, ((xα, yu), w)), hsub_E₀.trans subset_union_left,
    union_subset hE₀_sub hF₀_sub, mem_iInter.mp hyu none,
    fun β hβ ↦ mem_iInter.mp hyu (some ⟨β, hβ⟩), hw_mem none,
    fun β hβ ↦ hw_mem (some ⟨β, hβ⟩), hw_notH, rfl⟩

/-- Transfinite construction on `(ℕ → Bool) × (ℕ → Bool)`: under
$\mathrm{cov}(\mathcal{N}) = \mathfrak{b} = \mathfrak{c}$, there exists a subset
`X ⊆ (ℕ → Bool) × (ℕ → Bool)` that is Hurewicz, $\lambda'$, and totally imperfect, satisfies
`Prod.fst '' X = Set.univ`, admits full vertical fibers inside every open superset (hence its image
under `cantorSquareAddHomeomorph` is not PMT), and separates `X \ E` from any `Y` of cardinality
`< nonFsigmaNull` via an $F_\sigma$-set `E = E₁ ×ˢ E₂` meeting `X` in cardinality `< 𝔠`. -/
theorem exists_hurewicz_master_cantorSquare
    (hcov : covNull = Cardinal.boundingNumber) (hb : Cardinal.boundingNumber = 𝔠) :
    ∃ X : Set ((ℕ → Bool) × (ℕ → Bool)),
      IsHurewiczSet X ∧
      IsLambdaPrimeSet X ∧
      Descriptive.IsTotallyImperfect X ∧
      Prod.fst '' X = Set.univ ∧
      (∀ G : Set ((ℕ → Bool) × (ℕ → Bool)), IsOpen G → X ⊆ G →
        ∃ x : ℕ → Bool, verticalSlice G x = Set.univ) ∧
      ¬ IsPMT (cantorSquareAddHomeomorph '' X) ∧
      ∀ Y : Set ((ℕ → Bool) × (ℕ → Bool)), #Y < nonFsigmaNull →
        ∃ E F : Set ((ℕ → Bool) × (ℕ → Bool)),
          IsFsigma E ∧ IsFsigma F ∧ Y ⊆ E ∧ X \ E ⊆ F ∧ Disjoint F E ∧ #(X ∩ E : Set _) < 𝔠 := by
  classical
  let Idx := (Cardinal.continuum.{0}).ord.ToType
  have hIdx_card : #Idx = 𝔠 := Cardinal.mk_ord_toType _
  let GoodG := {G : Set ((ℕ → Bool) × (ℕ → Bool)) | InGoodGdelta G}
  let BadG := {H : Set ((ℕ → Bool) × (ℕ → Bool)) | InBadGdelta H}
  have : Nonempty (GoodG × BadG) := ⟨(⟨Set.univ, inGoodGdelta_univ⟩, ⟨∅, inBadGdelta_empty⟩)⟩
  have hGH_card : #(GoodG × BadG) ≤ #Idx := by
    rw [hIdx_card, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    have hGood_sub : GoodG ⊆ {G : Set ((ℕ → Bool) × (ℕ → Bool)) | IsGδ G} := fun _ h ↦ h.1
    have hBad_sub : BadG ⊆ {G : Set ((ℕ → Bool) × (ℕ → Bool)) | IsGδ G} := fun _ h ↦ h.1
    have hGood : #GoodG ≤ 𝔠 :=
      (Cardinal.mk_le_mk_of_subset hGood_sub).trans (card_isGδ_le_c ((ℕ → Bool) × (ℕ → Bool)))
    have hBad : #BadG ≤ 𝔠 :=
      (Cardinal.mk_le_mk_of_subset hBad_sub).trans (card_isGδ_le_c ((ℕ → Bool) × (ℕ → Bool)))
    exact (mul_le_mul' hGood hBad).trans_eq (Cardinal.mul_eq_self Cardinal.aleph0_le_continuum)
  obtain ⟨embGH⟩ := (Cardinal.le_def (GoodG × BadG) Idx).mp hGH_card
  let enumGH : Idx → GoodG × BadG := Function.invFun embGH
  have henumGH_surj : Surjective enumGH := Function.invFun_surjective embGH.injective
  obtain ⟨embX⟩ := (Cardinal.le_def (ℕ → Bool) Idx).mp (by rw [mk_cantorSpace_eq_c, hIdx_card])
  let enumX : Idx → (ℕ → Bool) := Function.invFun embX
  have henumX_surj : Surjective enumX := Function.invFun_surjective embX.injective
  let stepFn (α : Idx) (prev : ∀ β : Idx, β < α → HurStage) : HurStage :=
    (exists_hurStage_step hcov hb (enumGH α).1 (enumGH α).2 (enumX α) prev).choose
  let seq : Idx → HurStage := WellFounded.fix wellFounded_lt stepFn
  have hseq_spec : ∀ α : Idx,
      hurPrevPts (fun β (_ : β < α) ↦ seq β) ∩ (enumGH α).1.1 ⊆ (seq α).1.1 ∧
      (seq α).1.1 ⊆ (enumGH α).1.1 ∧
      (seq α).2.1 ∈ (seq α).1.1 ∧ (∀ β : Idx, β < α → (seq α).2.1 ∈ (seq β).1.1) ∧
      (seq α).2.2 ∈ (seq α).1.1 ∧ (∀ β : Idx, β < α → (seq α).2.2 ∈ (seq β).1.1) ∧
      (seq α).2.2 ∉ (enumGH α).2.1 ∧ (seq α).2.1.1 = enumX α := fun α ↦ by
    dsimp only [seq]
    rw [WellFounded.fix_eq wellFounded_lt stepFn α]
    exact (exists_hurStage_step hcov hb (enumGH α).1 (enumGH α).2 (enumX α)
      (fun β (_ : β < α) ↦ WellFounded.fix wellFounded_lt stepFn β)).choose_spec
  let X : Set ((ℕ → Bool) × (ℕ → Bool)) :=
    (range fun α : Idx ↦ (seq α).2.1) ∪ (range fun α : Idx ↦ (seq α).2.2)
  have hX_sep : ∀ α : Idx, X ∩ (enumGH α).1.1 ⊆ (seq α).1.1 := by
    rintro α _ ⟨(⟨β, rfl⟩ | ⟨β, rfl⟩), hzG⟩
    · rcases lt_trichotomy β α with hlt | rfl | hgt
      · exact (hseq_spec α).1 ⟨Or.inl ⟨⟨β, hlt⟩, rfl⟩, hzG⟩
      · exact (hseq_spec β).2.2.1
      · exact (hseq_spec β).2.2.2.1 α hgt
    · rcases lt_trichotomy β α with hlt | rfl | hgt
      · exact (hseq_spec α).1 ⟨Or.inr ⟨⟨β, hlt⟩, rfl⟩, hzG⟩
      · exact (hseq_spec β).2.2.2.2.1
      · exact (hseq_spec β).2.2.2.2.2.1 α hgt
  have hX_good_of_sub : ∀ G : Set ((ℕ → Bool) × (ℕ → Bool)), IsGδ G → X ⊆ G → InGoodGdelta G := by
    intro G hG hXG; by_contra hnot
    obtain ⟨α, hα⟩ := henumGH_surj (⟨Set.univ, inGoodGdelta_univ⟩, ⟨G, hG, hnot⟩)
    have hHα : (enumGH α).2.1 = G := congr_arg (fun p ↦ p.2.1) hα
    exact (hseq_spec α).2.2.2.2.2.2.1 (hHα ▸ hXG (Or.inr ⟨α, rfl⟩))
  have hX_hur : IsHurewiczSet X := isHurewiczSet_iff_forall_isGδ_exists_isFsigma.mpr
    fun G hG hXG ↦ by
      obtain ⟨α, hα⟩ := henumGH_surj (⟨G, hX_good_of_sub G hG hXG⟩, ⟨∅, inBadGdelta_empty⟩)
      have hGα : (enumGH α).1.1 = G := congr_arg (fun p ↦ p.1.1) hα
      refine ⟨(seq α).1.1, (seq α).1.2.1, ?_, hGα ▸ (hseq_spec α).2.1⟩
      exact (subset_inter Subset.rfl (hGα.symm ▸ hXG)).trans (hX_sep α)
  have hX_lam : IsLambdaPrimeSet X := isLambdaPrimeSet_iff.mpr fun A hA_cnt ↦ by
    have hA_fsig : IsFsigma A := isFsigma_of_countable hA_cnt
    have hAc_good : InGoodGdelta Aᶜ := by
      refine ⟨isFsigma_iff_isGδ_compl.mp hA_fsig, fun x ↦ ?_, ?_⟩
      · have hAx_cnt : (verticalSlice A x).Countable :=
          hA_cnt.preimage (Prod.mk_right_injective x)
        have hAx_meas : MeasurableSet (verticalSlice A x) :=
          (hA_fsig.verticalSlice x).measurableSet
        rw [verticalSlice_compl]
        exact (cantorMeasure_compl_eq_zero_iff hAx_meas.nullMeasurableSet.compl).mp
          (by rw [compl_compl]; exact cantorMeasure_countable hAx_cnt)
      · have hsub_fst : {x : ℕ → Bool | verticalSlice Aᶜ x = Set.univ}ᶜ ⊆ Prod.fst '' A := by
          intro x hx; rw [mem_compl_iff] at hx
          by_contra hno
          refine hx (eq_univ_iff_forall.mpr fun y ↦ ?_)
          change (x, y) ∉ A; exact fun hxy ↦ hno ⟨(x, y), hxy, rfl⟩
        have hcompl0 : cantorMeasure {x : ℕ → Bool | verticalSlice Aᶜ x = Set.univ}ᶜ = 0 :=
          measure_mono_null hsub_fst (cantorMeasure_countable (hA_cnt.image Prod.fst))
        have hnm : NullMeasurableSet {x : ℕ → Bool | verticalSlice Aᶜ x = Set.univ}
            cantorMeasure := by
          rw [← compl_compl {x : ℕ → Bool | verticalSlice Aᶜ x = Set.univ}]
          exact (NullMeasurableSet.of_null hcompl0).compl
        exact (cantorMeasure_compl_eq_zero_iff hnm).mp hcompl0
    obtain ⟨ξ, hξ⟩ := henumGH_surj (⟨Aᶜ, hAc_good⟩, ⟨∅, inBadGdelta_empty⟩)
    have hGξ : (enumGH ξ).1.1 = Aᶜ := congr_arg (fun p ↦ p.1.1) hξ
    have hX_diff : X \ A ⊆ (seq ξ).1.1 := by
      change X ∩ Aᶜ ⊆ (seq ξ).1.1; rw [← hGξ]; exact hX_sep ξ
    have hFξ_sub : (seq ξ).1.1 ⊆ Aᶜ := hGξ ▸ (hseq_spec ξ).2.1
    have hpre_eq : ((↑) : ↑(X ∪ A) → _) ⁻¹' A = ((↑) : ↑(X ∪ A) → _) ⁻¹' ((seq ξ).1.1)ᶜ := by
      ext z; simp only [mem_preimage, mem_compl_iff]
      refine ⟨fun hzA hzF ↦ hFξ_sub hzF hzA, fun hzFc ↦ ?_⟩
      rcases z.2 with hzX | hzA
      · exact by_contra fun hznotA ↦ hzFc (hX_diff ⟨hzX, hznotA⟩)
      · exact hzA
    rw [hpre_eq]
    exact (isFsigma_iff_isGδ_compl.mp (seq ξ).1.2.1).preimage continuous_subtype_val
  have hX_ti : Descriptive.IsTotallyImperfect X :=
    hX_hur.isTotallyImperfect_of_isLambdaPrimeSet hX_lam
  have hX_proj : Prod.fst '' X = Set.univ := eq_univ_iff_forall.mpr fun x ↦ by
    obtain ⟨α, rfl⟩ := henumX_surj x
    exact ⟨(seq α).2.1, Or.inl ⟨α, rfl⟩, (hseq_spec α).2.2.2.2.2.2.2⟩
  have hX_open_full : ∀ G : Set ((ℕ → Bool) × (ℕ → Bool)), IsOpen G → X ⊆ G →
      ∃ x : ℕ → Bool, verticalSlice G x = Set.univ := fun G hGo hXG ↦ by
    have hgood := hX_good_of_sub G hGo.isGδ hXG
    exact nonempty_of_measure_ne_zero (hgood.2.2 ▸ one_ne_zero)
  refine ⟨X, hX_hur, hX_lam, hX_ti, hX_proj, hX_open_full,
    not_isPMT_image_cantorSquareAddHomeomorph hX_open_full, fun Y hY ↦ ?_⟩
  obtain ⟨E₁, hE₁_fsig, hE₁_null, hY₁_sub⟩ :=
    exists_isFsigma_measure_zero_superset_of_card_lt_nonFsigmaNull
      (Cardinal.mk_image_le.trans_lt hY) (Y := Prod.fst '' Y)
  obtain ⟨E₂, hE₂_fsig, hE₂_null, hY₂_sub⟩ :=
    exists_isFsigma_measure_zero_superset_of_card_lt_nonFsigmaNull
      (Cardinal.mk_image_le.trans_lt hY) (Y := Prod.snd '' Y)
  obtain ⟨hE_fsig, hEc_good⟩ :=
    inGoodGdelta_compl_of_isFsigma_box hE₁_fsig hE₁_null hE₂_fsig hE₂_null
  obtain ⟨ξ, hξ⟩ := henumGH_surj (⟨(E₁ ×ˢ E₂)ᶜ, hEc_good⟩, ⟨∅, inBadGdelta_empty⟩)
  have hGξ : (enumGH ξ).1.1 = (E₁ ×ˢ E₂)ᶜ := congr_arg (fun p ↦ p.1.1) hξ
  have hFξ_sub_Ec : (seq ξ).1.1 ⊆ (E₁ ×ˢ E₂)ᶜ := hGξ ▸ (hseq_spec ξ).2.1
  have hXE_sub_prev : X ∩ (E₁ ×ˢ E₂) ⊆ hurPrevPts (fun β (_ : β < ξ) ↦ seq β) := by
    rintro _ ⟨(⟨β, rfl⟩ | ⟨β, rfl⟩), hzE⟩
    · rcases lt_trichotomy β ξ with hlt | rfl | hgt
      · exact Or.inl ⟨⟨β, hlt⟩, rfl⟩
      · exact False.elim (hFξ_sub_Ec (hseq_spec β).2.2.1 hzE)
      · exact False.elim (hFξ_sub_Ec ((hseq_spec β).2.2.2.1 ξ hgt) hzE)
    · rcases lt_trichotomy β ξ with hlt | rfl | hgt
      · exact Or.inr ⟨⟨β, hlt⟩, rfl⟩
      · exact False.elim (hFξ_sub_Ec (hseq_spec β).2.2.2.2.1 hzE)
      · exact False.elim (hFξ_sub_Ec ((hseq_spec β).2.2.2.2.2.1 ξ hgt) hzE)
  have hlt_ξ : #{β : Idx // β < ξ} < 𝔠 :=
    (Cardinal.mk_Iio_lt ξ (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])).trans_eq hIdx_card
  have hcard_XE : #(X ∩ (E₁ ×ˢ E₂) : Set _) < 𝔠 :=
    (Cardinal.mk_le_mk_of_subset hXE_sub_prev).trans_lt
      ((Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum
        (Cardinal.mk_range_le.trans_lt hlt_ξ) (Cardinal.mk_range_le.trans_lt hlt_ξ)))
  exact ⟨E₁ ×ˢ E₂, (seq ξ).1.1, hE_fsig, (seq ξ).1.2.1,
    fun p hp ↦ ⟨hY₁_sub ⟨p, hp, rfl⟩, hY₂_sub ⟨p, hp, rfl⟩⟩,
    by change X ∩ (E₁ ×ˢ E₂)ᶜ ⊆ (seq ξ).1.1; rw [← hGξ]; exact hX_sep ξ,
    disjoint_left.mpr hFξ_sub_Ec, hcard_XE⟩

/-- Under $\mathrm{cov}(\mathcal{N}) = \mathfrak{b} = \mathfrak{c}$, there exists a subset
`X ⊆ (ℕ → Bool) × (ℕ → Bool)` that is Hurewicz, a $\lambda'$-set, and totally imperfect, projects
onto `ℕ → Bool` under `Prod.fst`, and has a homeomorphic copy in `ℕ → Bool` that is not PMT. -/
theorem exists_hurewicz_lambdaPrime_totallyImperfect_proj_not_isPMT
    (hcov : covNull = Cardinal.boundingNumber) (hb : Cardinal.boundingNumber = 𝔠) :
    ∃ X : Set ((ℕ → Bool) × (ℕ → Bool)),
      IsHurewiczSet X ∧ IsLambdaPrimeSet X ∧ Descriptive.IsTotallyImperfect X ∧
      Prod.fst '' X = Set.univ ∧
      ∃ Y : Set (ℕ → Bool), Nonempty (X ≃ₜ Y) ∧ ¬ IsPMT Y := by
  obtain ⟨X, hH, hL, hTI, hproj, hopen, -, -⟩ := exists_hurewicz_master_cantorSquare hcov hb
  exact ⟨X, hH, hL, hTI, hproj, exists_homeomorph_not_isPMT hopen⟩

/-- Ambient-homeomorphism companion to
`exists_hurewicz_lambdaPrime_totallyImperfect_proj_not_isPMT`: the non-PMT copy in `ℕ → Bool` is
realized as the image of `X` under `cantorSquareAddHomeomorph`. -/
theorem exists_hurewicz_lambdaPrime_totallyImperfect_proj_not_isPMT_image
    (hcov : covNull = Cardinal.boundingNumber) (hb : Cardinal.boundingNumber = 𝔠) :
    ∃ X : Set ((ℕ → Bool) × (ℕ → Bool)),
      IsHurewiczSet X ∧ IsLambdaPrimeSet X ∧ Descriptive.IsTotallyImperfect X ∧
      Prod.fst '' X = Set.univ ∧ ¬ IsPMT (cantorSquareAddHomeomorph '' X) := by
  obtain ⟨X, hH, hL, hTI, hproj, -, hnotPMT, -⟩ := exists_hurewicz_master_cantorSquare hcov hb
  exact ⟨X, hH, hL, hTI, hproj, hnotPMT⟩

/-- Necessary cardinal condition for the relative-$G_\delta$ strengthening on subsets of cardinality
`< nonFsigmaNull`: if `X ⊆ (ℕ → Bool) × (ℕ → Bool)` satisfies `Prod.fst '' X = Set.univ` and every
`Y` with `#Y < nonFsigmaNull` is a $G_\delta$-subset of `Y ∪ X`, then `(2 : Cardinal.{0}) ^ κ ≤ 𝔠`
for every `κ < nonFsigmaNull`. -/
theorem two_power_le_continuum_of_forall_card_lt_nonFsigmaNull_isGδ
    {X : Set ((ℕ → Bool) × (ℕ → Bool))} (hproj : Prod.fst '' X = Set.univ)
    (hrel : ∀ Y : Set ((ℕ → Bool) × (ℕ → Bool)), #Y < nonFsigmaNull →
      IsGδ (((↑) : ↑(Y ∪ X) → _) ⁻¹' Y))
    {κ : Cardinal.{0}} (hκ : κ < nonFsigmaNull) :
    (2 : Cardinal.{0}) ^ κ ≤ 𝔠 := by
  classical
  have hX_ge_c : 𝔠 ≤ #X := by
    calc
      𝔠 = #(ℕ → Bool) := mk_cantorSpace_eq_c.symm
      _ = #(Set.univ : Set (ℕ → Bool)) := Cardinal.mk_univ.symm
      _ = #(Prod.fst '' X) := by rw [hproj]
      _ ≤ #X := Cardinal.mk_image_le
  have hκ_le_X : #(κ.ord.ToType) ≤ #X := by
    rw [Cardinal.mk_ord_toType]
    exact (hκ.le.trans nonFsigmaNull_le_continuum).trans hX_ge_c
  obtain ⟨g⟩ := (Cardinal.le_def κ.ord.ToType X).mp hκ_le_X
  let Yof : Set κ.ord.ToType → Set ((ℕ → Bool) × (ℕ → Bool)) :=
    fun T ↦ (fun i ↦ (g i).1) '' T
  have hY_isGδ : ∀ T : Set κ.ord.ToType, IsGδ (((↑) : X → _) ⁻¹' Yof T) := fun T ↦ by
    have hcard_T : #(Yof T) < nonFsigmaNull := by
      calc
        #(Yof T) ≤ #T := Cardinal.mk_image_le
        _ ≤ #(κ.ord.ToType) := Cardinal.mk_set_le T
        _ = κ := Cardinal.mk_ord_toType κ
        _ < nonFsigmaNull := hκ
    obtain ⟨G_T, hG_T, hG_T_pre⟩ := exists_isGδ_ambient_inter_eq (hrel (Yof T) hcard_T)
    have hpre_eq : ((↑) : X → _) ⁻¹' Yof T = ((↑) : X → _) ⁻¹' G_T := by
      ext x; simp only [mem_preimage]
      refine ⟨fun hxY ↦ ?_, fun hxG ↦ ?_⟩
      · have hm : (⟨x.1, Or.inl hxY⟩ : ↑(Yof T ∪ X)) ∈ ((↑) : ↑(Yof T ∪ X) → _) ⁻¹' Yof T := hxY
        rw [← hG_T_pre] at hm; exact hm
      · have hm : (⟨x.1, Or.inr x.2⟩ : ↑(Yof T ∪ X)) ∈ ((↑) : ↑(Yof T ∪ X) → _) ⁻¹' G_T := hxG
        rw [hG_T_pre] at hm; exact hm
    rw [hpre_eq]
    exact hG_T.preimage continuous_subtype_val
  let ψ : Set κ.ord.ToType → {U : Set X | IsGδ U} :=
    fun T ↦ ⟨((↑) : X → _) ⁻¹' Yof T, hY_isGδ T⟩
  have hψ_inj : Injective ψ := fun T₁ T₂ hEq ↦ by
    have hpre : ((↑) : X → _) ⁻¹' Yof T₁ = ((↑) : X → _) ⁻¹' Yof T₂ :=
      congr_arg Subtype.val hEq
    ext i
    have hmem₁ : (g i : X) ∈ ((↑) : X → _) ⁻¹' Yof T₁ ↔ i ∈ T₁ :=
      ⟨by rintro ⟨j, hj, hjEq⟩; exact (g.injective (Subtype.ext hjEq)) ▸ hj,
       fun hi ↦ ⟨i, hi, rfl⟩⟩
    have hmem₂ : (g i : X) ∈ ((↑) : X → _) ⁻¹' Yof T₂ ↔ i ∈ T₂ :=
      ⟨by rintro ⟨j, hj, hjEq⟩; exact (g.injective (Subtype.ext hjEq)) ▸ hj,
       fun hi ↦ ⟨i, hi, rfl⟩⟩
    rw [← hmem₁, hpre, hmem₂]
  calc
    (2 : Cardinal.{0}) ^ κ = (2 : Cardinal.{0}) ^ #(κ.ord.ToType) := by
      rw [Cardinal.mk_ord_toType]
    _ = #(Set κ.ord.ToType) := Cardinal.mk_set.symm
    _ ≤ #{U : Set X | IsGδ U} := Cardinal.mk_le_of_injective hψ_inj
    _ ≤ 𝔠 := card_isGδ_le_c X

/-- Contrapositive refutation of the unqualified relative-$G_\delta$ claim below `nonFsigmaNull`:
whenever `κ < nonFsigmaNull` satisfies `𝔠 < (2 : Cardinal.{0}) ^ κ` (which is consistent with
`covNull = Cardinal.boundingNumber = 𝔠`), no subset `X ⊆ (ℕ → Bool) × (ℕ → Bool)` with
`Prod.fst '' X = Set.univ` can make every `Y` with `#Y < nonFsigmaNull` relatively $G_\delta$ in
`Y ∪ X`. -/
theorem not_exists_proj_univ_forall_card_lt_nonFsigmaNull_isGδ
    {κ : Cardinal.{0}} (hκ : κ < nonFsigmaNull)
    (hpow : Cardinal.continuum.{0} < (2 : Cardinal.{0}) ^ κ) :
    ¬ ∃ X : Set ((ℕ → Bool) × (ℕ → Bool)),
      Prod.fst '' X = Set.univ ∧
      ∀ Y : Set ((ℕ → Bool) × (ℕ → Bool)), #Y < nonFsigmaNull →
        IsGδ (((↑) : ↑(Y ∪ X) → _) ⁻¹' Y) := by
  rintro ⟨X, hproj, hrel⟩
  exact hpow.not_ge (two_power_le_continuum_of_forall_card_lt_nonFsigmaNull_isGδ hproj hrel hκ)

/-- Relative-$G_\delta$ strengthening for sets of cardinality `< nonFsigmaNull` when every subset
of `(ℕ → Bool) × (ℕ → Bool)` of cardinality `< 𝔠` is a Q-set (automatic when `𝔠 = ℵ₁` or under
Martin's Axiom). -/
theorem exists_hurewicz_forall_card_lt_nonFsigmaNull_isGδ
    (hcov : covNull = Cardinal.boundingNumber) (hb : Cardinal.boundingNumber = 𝔠)
    (hQ : ∀ S : Set ((ℕ → Bool) × (ℕ → Bool)), #S < 𝔠 →
      ∀ T ⊆ S, IsGδ (((↑) : S → _) ⁻¹' T)) :
    ∃ X : Set ((ℕ → Bool) × (ℕ → Bool)),
      IsHurewiczSet X ∧ IsLambdaPrimeSet X ∧ Descriptive.IsTotallyImperfect X ∧
      Prod.fst '' X = Set.univ ∧ ¬ IsPMT (cantorSquareAddHomeomorph '' X) ∧
      ∀ Y : Set ((ℕ → Bool) × (ℕ → Bool)), #Y < nonFsigmaNull →
        IsGδ (((↑) : ↑(Y ∪ X) → _) ⁻¹' Y) := by
  obtain ⟨X, hH, hL, hTI, hproj, -, hnotPMT, hsep⟩ := exists_hurewicz_master_cantorSquare hcov hb
  refine ⟨X, hH, hL, hTI, hproj, hnotPMT, fun Y hY ↦ ?_⟩
  obtain ⟨E, F, -, hF_fsig, hYE, hX_diff_F, hFE_disj, hcard_XE⟩ := hsep Y hY
  let S : Set ((ℕ → Bool) × (ℕ → Bool)) := Y ∪ (X ∩ E)
  have hS_lt_c : #S < 𝔠 :=
    (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum
      (hY.trans_le nonFsigmaNull_le_continuum) hcard_XE)
  obtain ⟨G₂, hG₂, hG₂_pre⟩ := exists_isGδ_ambient_inter_eq (hQ S hS_lt_c Y subset_union_left)
  have hFc_isGδ : IsGδ Fᶜ := isFsigma_iff_isGδ_compl.mp hF_fsig
  have hpre_eq : ((↑) : ↑(Y ∪ X) → _) ⁻¹' Y = ((↑) : ↑(Y ∪ X) → _) ⁻¹' (Fᶜ ∩ G₂) := by
    ext z; simp only [mem_preimage, mem_inter_iff, mem_compl_iff]
    refine ⟨fun hzY ↦ ⟨disjoint_right.mp hFE_disj (hYE hzY), ?_⟩, fun ⟨hzFc, hzG₂⟩ ↦ ?_⟩
    · have hm : (⟨z.1, Or.inl hzY⟩ : S) ∈ ((↑) : S → _) ⁻¹' Y := hzY
      rw [← hG₂_pre] at hm; exact hm
    · rcases z.2 with hzY | hzX
      · exact hzY
      · have hzE : z.1 ∈ E := by_contra fun hznotE ↦ hzFc (hX_diff_F ⟨hzX, hznotE⟩)
        have hm : (⟨z.1, Or.inr ⟨hzX, hzE⟩⟩ : S) ∈ ((↑) : S → _) ⁻¹' G₂ := hzG₂
        rw [hG₂_pre] at hm; exact hm
  rw [hpre_eq]
  exact (hFc_isGδ.inter hG₂).preimage continuous_subtype_val

/-! ### 5. Separation corollaries and Continuum Hypothesis instantiation -/

/-- Under $\mathrm{cov}(\mathcal{N}) = \mathfrak{b} = \mathfrak{c}$, there exists a totally
imperfect Hurewicz subset of `(ℕ → Bool) × (ℕ → Bool)` that does not satisfy
$\mathsf{S}_1(\Gamma, \mathcal{O})$. -/
theorem exists_hurewicz_totallyImperfect_not_isS1GammaO_cantorSquare
    (hcov : covNull = Cardinal.boundingNumber) (hb : Cardinal.boundingNumber = 𝔠) :
    ∃ X : Set ((ℕ → Bool) × (ℕ → Bool)),
      IsHurewiczSet X ∧ Descriptive.IsTotallyImperfect X ∧ ¬ IsS1GammaO X := by
  obtain ⟨X, hH, -, hTI, hproj, -, -, -⟩ := exists_hurewicz_master_cantorSquare hcov hb
  exact ⟨X, hH, hTI,
    not_isS1GammaO_of_continuousOn_surjective_cantor continuous_fst.continuousOn hproj⟩

/-- Under $\mathrm{cov}(\mathcal{N}) = \mathfrak{b} = \mathfrak{c}$, there exists a totally
imperfect Hurewicz subset of Cantor space `ℕ → Bool` that does not satisfy
$\mathsf{S}_1(\Gamma, \mathcal{O})$. -/
theorem exists_hurewicz_totallyImperfect_not_isS1GammaO
    (hcov : covNull = Cardinal.boundingNumber) (hb : Cardinal.boundingNumber = 𝔠) :
    ∃ Y : Set (ℕ → Bool),
      IsHurewiczSet Y ∧ Descriptive.IsTotallyImperfect Y ∧ ¬ IsS1GammaO Y := by
  obtain ⟨X, hH, hTI, hnotS⟩ := exists_hurewicz_totallyImperfect_not_isS1GammaO_cantorSquare hcov hb
  refine ⟨cantorSquareAddHomeomorph '' X,
    (isHurewiczSet_image_homeomorph_iff cantorSquareAddHomeomorph).mpr hH,
    (Homeomorph.isTotallyImperfect_image_iff cantorSquareAddHomeomorph).mpr hTI,
    fun hSY ↦ hnotS ((isS1GammaO_image_homeomorph_iff cantorSquareAddHomeomorph).mp hSY)⟩

/-- Under $\mathrm{cov}(\mathcal{N}) = \mathfrak{b} = \mathfrak{c}$, there exists a totally
imperfect Hurewicz subset of Cantor space `ℕ → Bool` that is not perfectly meager in the transitive
sense (`IsPMT`). -/
theorem exists_hurewicz_totallyImperfect_not_isPMT
    (hcov : covNull = Cardinal.boundingNumber) (hb : Cardinal.boundingNumber = 𝔠) :
    ∃ Y : Set (ℕ → Bool),
      IsHurewiczSet Y ∧ Descriptive.IsTotallyImperfect Y ∧ ¬ IsPMT Y := by
  obtain ⟨X, hH, -, hTI, -, -, hnotPMT, -⟩ := exists_hurewicz_master_cantorSquare hcov hb
  exact ⟨cantorSquareAddHomeomorph '' X,
    (isHurewiczSet_image_homeomorph_iff cantorSquareAddHomeomorph).mpr hH,
    (Homeomorph.isTotallyImperfect_image_iff cantorSquareAddHomeomorph).mpr hTI,
    hnotPMT⟩

/-- Under $\mathrm{cov}(\mathcal{N}) = \mathfrak{b} = \mathfrak{c}$, there exists a totally
imperfect Hurewicz subset of Cantor space `ℕ → Bool` that does not satisfy
$\mathsf{U}_{\mathrm{id}}(\Gamma, \Gamma)$. -/
theorem exists_hurewicz_totallyImperfect_not_isUidGammaGamma
    (hcov : covNull = Cardinal.boundingNumber) (hb : Cardinal.boundingNumber = 𝔠) :
    ∃ Y : Set (ℕ → Bool),
      IsHurewiczSet Y ∧ Descriptive.IsTotallyImperfect Y ∧ ¬ IsUidGammaGamma Y := by
  obtain ⟨Y, hH, hTI, hnotS⟩ := exists_hurewicz_totallyImperfect_not_isS1GammaO hcov hb
  exact ⟨Y, hH, hTI, fun hU ↦ hnotS hU.isS1GammaO⟩

/-- Square companion to `exists_hurewicz_totallyImperfect_not_isUidGammaGamma` in
`(ℕ → Bool) × (ℕ → Bool)`. -/
theorem exists_hurewicz_totallyImperfect_not_isUidGammaGamma_cantorSquare
    (hcov : covNull = Cardinal.boundingNumber) (hb : Cardinal.boundingNumber = 𝔠) :
    ∃ X : Set ((ℕ → Bool) × (ℕ → Bool)),
      IsHurewiczSet X ∧ Descriptive.IsTotallyImperfect X ∧ ¬ IsUidGammaGamma X := by
  obtain ⟨X, hH, hTI, hnotS⟩ := exists_hurewicz_totallyImperfect_not_isS1GammaO_cantorSquare hcov hb
  exact ⟨X, hH, hTI, fun hU ↦ hnotS hU.isS1GammaO⟩

/-- Under the Continuum Hypothesis `Cardinal.continuum.{0} = Cardinal.aleph 1`, the joint hypothesis
`covNull = Cardinal.boundingNumber ∧ Cardinal.boundingNumber = 𝔠` holds unconditionally. -/
theorem covNull_eq_boundingNumber_and_continuum_of_ch
    (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    covNull = Cardinal.boundingNumber ∧ Cardinal.boundingNumber = 𝔠 := by
  have hb : Cardinal.boundingNumber = 𝔠 :=
    le_antisymm Cardinal.boundingNumber_le_continuum
      (by rw [hCH]; exact Cardinal.aleph_one_le_boundingNumber)
  have hc : covNull = 𝔠 :=
    le_antisymm covNull_le_continuum (by rw [hCH]; exact aleph_one_le_covNull)
  exact ⟨hc.trans hb.symm, hb⟩

/-- Under the Continuum Hypothesis `Cardinal.continuum.{0} = Cardinal.aleph 1`, every subset of
cardinality `< 𝔠` is countable (hence a Q-set), yielding a Hurewicz $\lambda'$-set in
`(ℕ → Bool) × (ℕ → Bool)` whose Cantor image is not PMT and for which every `Y` of cardinality
`< nonFsigmaNull` is relatively $G_\delta$ in `Y ∪ X`. -/
theorem exists_hurewicz_lambdaPrime_totallyImperfect_of_ch
    (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ∃ X : Set ((ℕ → Bool) × (ℕ → Bool)),
      IsHurewiczSet X ∧ IsLambdaPrimeSet X ∧ Descriptive.IsTotallyImperfect X ∧
      Prod.fst '' X = Set.univ ∧ ¬ IsPMT (cantorSquareAddHomeomorph '' X) ∧
      ∀ Y : Set ((ℕ → Bool) × (ℕ → Bool)), #Y < nonFsigmaNull →
        IsGδ (((↑) : ↑(Y ∪ X) → _) ⁻¹' Y) := by
  obtain ⟨hcov, hb⟩ := covNull_eq_boundingNumber_and_continuum_of_ch hCH
  refine exists_hurewicz_forall_card_lt_nonFsigmaNull_isGδ hcov hb fun S hS T hTS ↦ ?_
  have hS_lt : #S < Cardinal.aleph 1 := hCH ▸ hS
  have hcnt_S : S.Countable :=
    Cardinal.le_aleph0_iff_set_countable.mp (Cardinal.lt_aleph_one_iff.mp hS_lt)
  have hdiff_fsig : IsFsigma (S \ T) := isFsigma_of_countable (hcnt_S.mono sdiff_subset)
  have heq_ST : S \ (S \ T) = T := sdiff_sdiff_eq_self hTS
  have hpre_eq : ((↑) : S → _) ⁻¹' T = ((↑) : S → _) ⁻¹' (S \ T)ᶜ := by
    rw [← heq_ST]
    ext x; simp [Set.mem_sdiff]
  rw [hpre_eq]
  exact (isFsigma_iff_isGδ_compl.mp hdiff_fsig).preimage continuous_subtype_val

end Papers.arxiv_2406_12609
