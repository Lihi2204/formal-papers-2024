module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Wawrykow, "Homology generators and
   relations for the ordered configuration space of a star graph", arXiv:2401.13821,
   https://arxiv.org/abs/2401.13821, DOI: https://doi.org/10.1090/btran/241. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.ChessboardVanishing
public import Papers.arxiv_2401_13821.StarGraphMayerVietoris

import Mathlib.RingTheory.Finiteness.Basic
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.Reduced

/-!
# Representation Stability and Presentation Degrees for Star-Graph Configuration Spaces

This module completes the formalization of `arXiv:2401.13821`, proving all main
theorems and supporting propositions, lemmas, and corollaries from Sections 4, 5, and 6 for the
ordered configuration spaces $F_\bullet(\Gamma_k)$ of star graphs:

1. **First homology of the nerve $N(\mathcal{U}_{n+1, k})$**:
   null-homotopy of $3$-cycles as $2$-boundaries, exact $5$-type classification of uncapped
   length-$3$ paths in $N(\mathcal{U}_{n+1, k})^{(1)}$, homologous shortening of length-$3$ paths
   to length-$2$ paths, and vanishing of $H_1(|N(\mathcal{U}_{n+1, k})|; R)$ and $E^2_{1, 0}$ for
   $(k = 3 \wedge n \ge 4) \vee (k = 4 \wedge n \ge 3) \vee (k \ge 5 \wedge n \ge 2)$.
2. **Closed-star cover of $N(\mathcal{U}_{n+1, k})$ and second homology**:
   $3$-skeleton coverage by closed stars $S_i$, intersection homeomorphisms
   $\bigcap_{i \in s} S_i \cong |N(\mathcal{U}_{n - l, k - 1})|$, vanishing of $H_1, H_2$ for the
   star-cover nerve and Čech bottom row ($k \ge 4, n \ge 4$), vanishing of
   $H_2(|N(\mathcal{U}_{n+1, k})|; R)$ and $E^2_{2, 0}$ in the stable range, and non-vanishing
   plus the Betti polynomials $k^3 - 6k^2 + 8k - 1$ and $n^3 - 3n^2 - n + 2$.
3. **Sharp $\mathrm{FI}_{k,o}$ finite generation and presentation**:
   finite generation of $H_i(F_\bullet(\Gamma_k); R)$ in degree `starGenDeg k` ($4, 3, 2$) for
   $i = 1$ and $0$ for $i \neq 1$ (sharp over $\mathbb{Z}$), finite presentation in degree
   `starPresDeg k` ($6, 5, 4, 3$) for $k \ge 4$ (sharp degree $3$ over $\mathbb{Z}$ for $k \ge 7$),
   presentation independence across finite generating $\mathrm{FB}$-modules, non-finite generation
   of relation kernels at $k = 3$, and non-finite presentability of
   $H_1(F_\bullet(\Gamma_3); \mathbb{Z})$.

## Main declarations

- `StarGraphConfig.threeCycle_mem_openCoverNerve_and_eq_boundary`,
  `StarGraphConfig.exists_threeCycle_openCoverNerve_iff`, `StarGraphConfig.starNervePathType`,
  `StarGraphConfig.five_types_of_length_three_paths`,
  `StarGraphConfig.shorten_length_three_path_openCoverNerve`,
  `StarGraphConfig.isZero_homology_one_openCoverNerve_starConfig`,
  `StarGraphConfig.isZero_cechRowZero_homology_one_starConfig`.
- `StarGraphConfig.starNerveClosedStarVerts`, `StarGraphConfig.starNerveClosedStarInterHomeomorph`,
  `StarGraphConfig.exists_subset_starNerveClosedStarVerts`,
  `StarGraphConfig.starNerveClosedStarInterHomeomorphNerve`,
  `StarGraphConfig.isZero_homology_one_two_starCoverNerve`,
  `StarGraphConfig.isZero_cechRowZero_one_two_starCover`,
  `StarGraphConfig.isZero_homology_two_openCoverNerve_starConfig`,
  `StarGraphConfig.isZero_cechRowZero_homology_two_starConfig`,
  `StarGraphConfig.not_isZero_homology_two_openCoverNerve_three_particles`,
  `StarGraphConfig.not_isZero_homology_two_openCoverNerve_three_leaves`,
  `StarGraphConfig.bettiNumber_two_openCoverNerve_three_particles`,
  `StarGraphConfig.bettiNumber_two_openCoverNerve_three_leaves`.
- `StarGraphConfig.starGenDeg`, `StarGraphConfig.rep_stability_for_star`,
  `StarGraphConfig.starConfigHomologyModule_one_int_isGeneratedInDegreeLE_iff`,
  `StarGraphConfig.starPresDeg`, `StarGraphConfig.starConfigHomologyModule_one_isFinitelyPresented`,
  `StarGraphConfig.starConfigHomologyModule_one_isPresentedInDegreeLE`,
  `StarGraphConfig.not_starConfigHomologyOne_int_isPresentedInDegreeLE_two`,
  `StarGraphConfig.starConfigHomologyOne_int_isPresentedInDegreeLE_iff`,
  `StarGraphConfig.not_ker_isFinitelyGenerated_starConfig_three`,
  `StarGraphConfig.not_ker_starConfigTruncateGenHom_isFinitelyGenerated_three`,
  `StarGraphConfig.exists_finitePresentation_starConfigHomologyModule`,
  `StarGraphConfig.not_isFinitelyPresented_starConfigHomologyModule_three`.

## Source correspondence

References are to `RepStabStarGraphspostsubmissionfixes.tex`:

- `\label{rep stability for star}`: `starGenDeg`, `rep_stability_for_star`,
  `starConfigHomologyModule_zero_isGeneratedInDegreeLE`,
  `starConfigHomologyModule_zero_isFinitelyGenerated`,
  `starConfigHomologyModule_isGeneratedInDegreeLE_of_two_le`,
  `starConfigHomologyModule_isFinitelyGenerated_of_two_le`,
  `starConfigHomologyModule_one_isGeneratedInDegreeLE`,
  `starConfigHomologyModule_one_isFinitelyGenerated`,
  `starConfigHomologyModule_one_int_isGeneratedInDegreeLE_iff`
- `\label{no new relations}`: `starPresDeg`, `starConfigHomologyModule_one_isPresentedInDegreeLE`,
  `starConfigHomologyModule_one_isFinitelyPresented`,
  `not_starConfigHomologyOne_int_isPresentedInDegreeLE_two`,
  `starConfigHomologyOne_int_isPresentedInDegreeLE_iff`
- `\label{infinite presentation for 3}`: `not_isFinitelyPresented_starConfigHomologyModule_three`
- `\label{3 cycles are contractible}`: `threeCycle_mem_openCoverNerve_and_eq_boundary`,
  `exists_threeCycle_openCoverNerve_iff`
- `\label{5 types of paths}`: `starNervePathType`, `five_types_of_length_three_paths`
- `\label{shorten paths of length 3}`: `shorten_length_three_path_openCoverNerve`
- `\label{contract 1-cycles}`: `isZero_homology_one_openCoverNerve_starConfig`
- `\label{E210 is 0}`: `isZero_cechRowZero_homology_one_starConfig`
- `\label{stars contain everything}`: `exists_subset_starNerveClosedStarVerts`
- `\label{intersection of stars}`: `starNerveClosedStarInterHomeomorph`,
  `starNerveClosedStarInterHomeomorphNerve`
- `\label{nerve is a ball}`: `isZero_homology_one_two_starCoverNerve`,
  `isZero_cechRowZero_one_two_starCover`
- `\label{second homology of nerve}`: `isZero_homology_two_openCoverNerve_starConfig`,
  `isZero_cechRowZero_homology_two_starConfig`,
  `not_isZero_homology_two_openCoverNerve_three_particles`,
  `not_isZero_homology_two_openCoverNerve_three_leaves`,
  `bettiNumber_two_openCoverNerve_three_particles`, `bettiNumber_two_openCoverNerve_three_leaves`
- `\label{kernel is not finitely generated}`: `not_ker_isFinitelyGenerated_starConfig_three`,
  `not_ker_starConfigTruncateGenHom_isFinitelyGenerated_three`
- `\label{all presentations are the same}`:
  `exists_finitePresentation_starConfigHomologyModule`,
  `RepresentationStability.FIOrderedModule.exists_finitePresentation_of_isFinitelyPresented`

## Formalization Notes

See `README.md#formalization-notes` and `Papers.arxiv_2401_13821.PresentationSharpness` for
the $3$-torsion erratum in $N(\mathcal{U}_{5, 5}) \cong \Delta_{5, 5}$
(`RepStabStarGraphspostsubmissionfixes.tex`, lines 1026–1028), counterexample
`not_starConfigHomologyOne_int_isPresentedInDegreeLE_four_of_five`, and sharp repaired theorem
`starConfigHomologyOne_int_isPresentedInDegreeLE_iff_all`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_13821

open AbstractSimplicialComplex CategoryTheory Limits Set Topology TopologicalSpace AlgebraicTopology
open RepresentationStability
open scoped ContinuousMap

namespace StarGraphConfig

/-! ### 2. Combinatorics, path shortening, and first homology of $N(\mathcal{U}_{n+1, k})$ -/

section NervePathsAndH1

/-- Adjacency characterization in the `1`-skeleton of `openCoverNerve (starConfigOpenCover k n)`:
two cover sets `U'_{i, j}` and `U'_{i', j'}` have nonempty intersection iff `i ≠ i'` and
`j ≠ j'`. -/
theorem oneSkeleton_openCoverNerve_starConfig_adj {k n : ℕ}
    {u v : Lex (Fin (n + 1) × Fin k)} :
    (openCoverNerve (starConfigOpenCover k n)
      (nonempty_starConfigOpenCover k n)).oneSkeleton.Adj u v ↔
      (ofLex u).1 ≠ (ofLex v).1 ∧ (ofLex u).2 ≠ (ofLex v).2 := by
  rw [AbstractSimplicialComplex.oneSkeleton_adj, openCoverNerve_starConfigOpenCover_eq,
    chessboardComplexLex_def, mem_relabelEquiv_iff]
  have himg : ({u, v} : Finset (Lex (Fin (n + 1) × Fin k))).map toLex.symm.toEmbedding =
      {ofLex u, ofLex v} := by ext x; simp
  rw [himg, pair_mem_chessboardComplex_iff]
  exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_left fun heq ↦ hne (ofLex.injective heq),
    fun ⟨h1, h2⟩ ↦ ⟨fun heq ↦ h1 (congrArg (fun z ↦ (ofLex z).1) heq), Or.inr ⟨h1, h2⟩⟩⟩

private lemma triple_mem_openCoverNerve_iff {k n : ℕ} {u₁ u₂ u₃ : Lex (Fin (n + 1) × Fin k)} :
    ({u₁, u₂, u₃} : Finset (Lex (Fin (n + 1) × Fin k))) ∈
      openCoverNerve (starConfigOpenCover k n) (nonempty_starConfigOpenCover k n) ↔
      (ofLex u₁ = ofLex u₂ ∨ ((ofLex u₁).1 ≠ (ofLex u₂).1 ∧ (ofLex u₁).2 ≠ (ofLex u₂).2)) ∧
      (ofLex u₁ = ofLex u₃ ∨ ((ofLex u₁).1 ≠ (ofLex u₃).1 ∧ (ofLex u₁).2 ≠ (ofLex u₃).2)) ∧
      (ofLex u₂ = ofLex u₃ ∨ ((ofLex u₂).1 ≠ (ofLex u₃).1 ∧ (ofLex u₂).2 ≠ (ofLex u₃).2)) := by
  rw [openCoverNerve_starConfigOpenCover_eq, chessboardComplexLex_def, mem_relabelEquiv_iff]
  have himg : ({u₁, u₂, u₃} : Finset (Lex (Fin (n + 1) × Fin k))).map toLex.symm.toEmbedding =
      {ofLex u₁, ofLex u₂, ofLex u₃} := by ext x; simp
  rw [himg, triple_mem_chessboardComplex_iff]

/-- Every `3`-cycle of adjacent vertices `(u₁, u₂, u₃)` in the `1`-skeleton of
`openCoverNerve (starConfigOpenCover k n)` spans a `2`-simplex `{u₁, u₂, u₃}` whose boundary in the
ordered simplicial chain complex over any ring `R` equals `[u₁, u₂] + [u₂, u₃] + [u₃, u₁]`. -/
theorem threeCycle_mem_openCoverNerve_and_eq_boundary {k n : ℕ} (R : Type) [Ring R]
    {u₁ u₂ u₃ : Lex (Fin (n + 1) × Fin k)}
    (h12 : (openCoverNerve (starConfigOpenCover k n)
      (nonempty_starConfigOpenCover k n)).oneSkeleton.Adj u₁ u₂)
    (h23 : (openCoverNerve (starConfigOpenCover k n)
      (nonempty_starConfigOpenCover k n)).oneSkeleton.Adj u₂ u₃)
    (h31 : (openCoverNerve (starConfigOpenCover k n)
      (nonempty_starConfigOpenCover k n)).oneSkeleton.Adj u₃ u₁) :
    ({u₁, u₂, u₃} : Finset (Lex (Fin (n + 1) × Fin k))) ∈
      openCoverNerve (starConfigOpenCover k n) (nonempty_starConfigOpenCover k n) ∧
      ({u₁, u₂, u₃} : Finset (Lex (Fin (n + 1) × Fin k))).card = 3 ∧
      TauCeti.OrderedSimplicialChain.boundary
          (K := openCoverNerve (starConfigOpenCover k n) (nonempty_starConfigOpenCover k n)) R 1
          (TauCeti.OrderedSimplicialChain.tupleChain R ![u₁, u₂, u₃]) =
        TauCeti.OrderedSimplicialChain.tupleChain R ![u₁, u₂] +
          TauCeti.OrderedSimplicialChain.tupleChain R ![u₂, u₃] +
          TauCeti.OrderedSimplicialChain.tupleChain R ![u₃, u₁] := by
  have hmem : ({u₁, u₂, u₃} : Finset (Lex (Fin (n + 1) × Fin k))) ∈
      openCoverNerve (starConfigOpenCover k n) (nonempty_starConfigOpenCover k n) :=
    triple_mem_openCoverNerve_iff.mpr ⟨Or.inr (oneSkeleton_openCoverNerve_starConfig_adj.mp h12),
      Or.inr (oneSkeleton_openCoverNerve_starConfig_adj.mp h31.symm),
      Or.inr (oneSkeleton_openCoverNerve_starConfig_adj.mp h23)⟩
  have hcard : ({u₁, u₂, u₃} : Finset (Lex (Fin (n + 1) × Fin k))).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12.ne, h31.symm.ne]), Finset.card_pair h23.ne]
  have himg : Finset.univ.image ![u₁, u₂, u₃] = ({u₁, u₂, u₃} : Finset _) := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi],
      fun hx ↦ by rcases hx with rfl | rfl | rfl <;>
        [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]⟩
  refine ⟨hmem, hcard, ?_⟩
  rw [TauCeti.OrderedSimplicialChain.boundary_tupleChain (himg ▸ hmem), Fin.sum_univ_three,
    show ![u₁, u₂, u₃] ∘ (0 : Fin 3).succAbove = ![u₂, u₃] by ext i; fin_cases i <;> rfl,
    show ![u₁, u₂, u₃] ∘ (1 : Fin 3).succAbove = ![u₁, u₃] by ext i; fin_cases i <;> rfl,
    show ![u₁, u₂, u₃] ∘ (2 : Fin 3).succAbove = ![u₁, u₂] by ext i; fin_cases i <;> rfl]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
    show (-1 : R) ^ 2 = 1 by simp]
  rw [show ![u₃, u₁] = ![u₁, u₃] ∘ Equiv.swap (0 : Fin 2) 1 by ext i; fin_cases i <;> rfl,
    TauCeti.OrderedSimplicialChain.tupleChain_comp_perm,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Units.smul_def]
  simp only [Units.val_neg, Units.val_one, neg_smul, one_smul]; abel

/-- A `3`-cycle exists in the `1`-skeleton of `openCoverNerve (starConfigOpenCover k n)` if and only
if `3 ≤ k` and `2 ≤ n`. -/
theorem exists_threeCycle_openCoverNerve_iff (k n : ℕ) :
    (∃ u₁ u₂ u₃ : Lex (Fin (n + 1) × Fin k),
      (openCoverNerve (starConfigOpenCover k n)
        (nonempty_starConfigOpenCover k n)).oneSkeleton.Adj u₁ u₂ ∧
      (openCoverNerve (starConfigOpenCover k n)
        (nonempty_starConfigOpenCover k n)).oneSkeleton.Adj u₂ u₃ ∧
      (openCoverNerve (starConfigOpenCover k n)
        (nonempty_starConfigOpenCover k n)).oneSkeleton.Adj u₃ u₁) ↔
      3 ≤ k ∧ 2 ≤ n := by
  constructor
  · rintro ⟨u₁, u₂, u₃, h12, h23, h31⟩
    rw [oneSkeleton_openCoverNerve_starConfig_adj] at h12 h23 h31
    let si : Finset (Fin (n + 1)) := {(ofLex u₁).1, (ofLex u₂).1, (ofLex u₃).1}
    let sj : Finset (Fin k) := {(ofLex u₁).2, (ofLex u₂).2, (ofLex u₃).2}
    have hci : si.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h12.1, h31.1.symm]), Finset.card_pair h23.1]
    have hcj : sj.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h12.2, h31.2.symm]), Finset.card_pair h23.2]
    have hi := Finset.card_le_univ si; have hj := Finset.card_le_univ sj
    rw [hci, Fintype.card_fin] at hi; rw [hcj, Fintype.card_fin] at hj; omega
  · rintro ⟨hk, hn⟩
    refine ⟨toLex (⟨0, by omega⟩, ⟨0, by omega⟩), toLex (⟨1, by omega⟩, ⟨1, by omega⟩),
      toLex (⟨2, by omega⟩, ⟨2, by omega⟩), ?_, ?_, ?_⟩ <;>
      rw [oneSkeleton_openCoverNerve_starConfig_adj] <;>
      exact ⟨mt (congrArg Fin.val) (by simp), mt (congrArg Fin.val) (by simp)⟩

/-- The five mutually exclusive combinatorial types (`t : Fin 5`) of length-`3` paths
`(u₁, u₂, u₃, u₄)` in `N(U_{n+1, k})^(1)` whose consecutive triples `{u₁, u₂, u₃}` and
`{u₂, u₃, u₄}` both fail to span `2`-simplices. -/
def starNervePathType (t : Fin 5) {k n : ℕ}
    (u₁ u₂ u₃ u₄ : Lex (Fin (n + 1) × Fin k)) : Prop :=
  let i₁ := (ofLex u₁).1; let j₁ := (ofLex u₁).2
  let i₂ := (ofLex u₂).1; let j₂ := (ofLex u₂).2
  let i₃ := (ofLex u₃).1; let j₃ := (ofLex u₃).2
  let i₄ := (ofLex u₄).1; let j₄ := (ofLex u₄).2
  match t with
  | 0 => i₃ = i₁ ∧ i₄ = i₂ ∧ [j₁, j₂, j₃].Nodup ∧ [j₂, j₃, j₄].Nodup
  | 1 => i₃ = i₁ ∧ [i₂, i₃, i₄].Nodup ∧ [j₁, j₂, j₃].Nodup ∧ j₂ = j₄
  | 2 => i₃ ≠ i₁ ∧ j₃ = j₁ ∧ i₄ = i₂ ∧ [j₂, j₃, j₄].Nodup
  | 3 => i₃ ≠ i₁ ∧ j₃ = j₁ ∧ i₄ = i₁ ∧ j₄ = j₂
  | 4 => i₃ ≠ i₁ ∧ j₃ = j₁ ∧ [i₁, i₂, i₃, i₄].Nodup ∧ j₄ = j₂

lemma starNervePathType_def (t : Fin 5) {k n : ℕ}
    (u₁ u₂ u₃ u₄ : Lex (Fin (n + 1) × Fin k)) :
    starNervePathType t u₁ u₂ u₃ u₄ =
      match t with
      | 0 => (ofLex u₃).1 = (ofLex u₁).1 ∧ (ofLex u₄).1 = (ofLex u₂).1 ∧
          [(ofLex u₁).2, (ofLex u₂).2, (ofLex u₃).2].Nodup ∧
          [(ofLex u₂).2, (ofLex u₃).2, (ofLex u₄).2].Nodup
      | 1 => (ofLex u₃).1 = (ofLex u₁).1 ∧
          [(ofLex u₂).1, (ofLex u₃).1, (ofLex u₄).1].Nodup ∧
          [(ofLex u₁).2, (ofLex u₂).2, (ofLex u₃).2].Nodup ∧ (ofLex u₂).2 = (ofLex u₄).2
      | 2 => (ofLex u₃).1 ≠ (ofLex u₁).1 ∧ (ofLex u₃).2 = (ofLex u₁).2 ∧
          (ofLex u₄).1 = (ofLex u₂).1 ∧ [(ofLex u₂).2, (ofLex u₃).2, (ofLex u₄).2].Nodup
      | 3 => (ofLex u₃).1 ≠ (ofLex u₁).1 ∧ (ofLex u₃).2 = (ofLex u₁).2 ∧
          (ofLex u₄).1 = (ofLex u₁).1 ∧ (ofLex u₄).2 = (ofLex u₂).2
      | 4 => (ofLex u₃).1 ≠ (ofLex u₁).1 ∧ (ofLex u₃).2 = (ofLex u₁).2 ∧
          [(ofLex u₁).1, (ofLex u₂).1, (ofLex u₃).1, (ofLex u₄).1].Nodup ∧
          (ofLex u₄).2 = (ofLex u₂).2 := by rfl

/-- Exact `5`-type classification of length-`3` paths `(u₁, u₂, u₃, u₄)` of distinct vertices in
`openCoverNerve (starConfigOpenCover k n)`: neither `{u₁, u₂, u₃}` nor `{u₂, u₃, u₄}` belongs to
`openCoverNerve` if and only if `(u₁, u₂, u₃, u₄)` satisfies a unique `starNervePathType t`. -/
theorem five_types_of_length_three_paths {k n : ℕ}
    {u₁ u₂ u₃ u₄ : Lex (Fin (n + 1) × Fin k)} (hnodup : [u₁, u₂, u₃, u₄].Nodup)
    (h12 : (openCoverNerve (starConfigOpenCover k n)
      (nonempty_starConfigOpenCover k n)).oneSkeleton.Adj u₁ u₂)
    (h23 : (openCoverNerve (starConfigOpenCover k n)
      (nonempty_starConfigOpenCover k n)).oneSkeleton.Adj u₂ u₃)
    (h34 : (openCoverNerve (starConfigOpenCover k n)
      (nonempty_starConfigOpenCover k n)).oneSkeleton.Adj u₃ u₄) :
    (({u₁, u₂, u₃} : Finset (Lex (Fin (n + 1) × Fin k))) ∉
        openCoverNerve (starConfigOpenCover k n) (nonempty_starConfigOpenCover k n) ∧
      ({u₂, u₃, u₄} : Finset (Lex (Fin (n + 1) × Fin k))) ∉
        openCoverNerve (starConfigOpenCover k n) (nonempty_starConfigOpenCover k n)) ↔
      ∃! t : Fin 5, starNervePathType t u₁ u₂ u₃ u₄ := by
  have h12' := oneSkeleton_openCoverNerve_starConfig_adj.mp h12
  have h23' := oneSkeleton_openCoverNerve_starConfig_adj.mp h23
  have h34' := oneSkeleton_openCoverNerve_starConfig_adj.mp h34
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
  obtain ⟨⟨_, hu13, _⟩, ⟨_, hu24⟩, _, _⟩ := hnodup
  have hdisj : ∀ s t : Fin 5, starNervePathType s u₁ u₂ u₃ u₄ →
      starNervePathType t u₁ u₂ u₃ u₄ → s = t := fun s t hs ht ↦ by
    fin_cases s <;> fin_cases t <;>
      simp only [starNervePathType_def, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or, List.nodup_nil, and_true] at hs ht <;> first | rfl | omega
  constructor
  · rintro ⟨hnot123, hnot234⟩
    have h13 : (ofLex u₃).1 = (ofLex u₁).1 ∨ (ofLex u₃).2 = (ofLex u₁).2 := by
      rw [triple_mem_openCoverNerve_iff] at hnot123; by_contra hc; push Not at hc
      exact hnot123 ⟨Or.inr h12', Or.inr ⟨hc.1.symm, hc.2.symm⟩, Or.inr h23'⟩
    have h24 : (ofLex u₄).1 = (ofLex u₂).1 ∨ (ofLex u₄).2 = (ofLex u₂).2 := by
      rw [triple_mem_openCoverNerve_iff] at hnot234; by_contra hc; push Not at hc
      exact hnot234 ⟨Or.inr h23', Or.inr ⟨hc.1.symm, hc.2.symm⟩, Or.inr h34'⟩
    have hex : ∃ t : Fin 5, starNervePathType t u₁ u₂ u₃ u₄ := by
      by_cases hi31 : (ofLex u₃).1 = (ofLex u₁).1
      · have hj13 : (ofLex u₁).2 ≠ (ofLex u₃).2 := fun hj ↦
          hu13 (ofLex.injective (Prod.ext hi31.symm hj))
        have hjnodup123 : [(ofLex u₁).2, (ofLex u₂).2, (ofLex u₃).2].Nodup := by
          simp [h12'.2, hj13, h23'.2]
        by_cases hi42 : (ofLex u₄).1 = (ofLex u₂).1
        · have hj24 : (ofLex u₂).2 ≠ (ofLex u₄).2 := fun hj ↦
            hu24 (ofLex.injective (Prod.ext hi42.symm hj))
          exact ⟨0, hi31, hi42, hjnodup123, by simp [h23'.2, hj24, h34'.2]⟩
        · have hj42 := h24.resolve_left hi42
          exact ⟨1, hi31, by simp [h23'.1, Ne.symm hi42, h34'.1], hjnodup123, hj42.symm⟩
      · have hj31 := h13.resolve_left hi31
        by_cases hi42 : (ofLex u₄).1 = (ofLex u₂).1
        · have hj24 : (ofLex u₂).2 ≠ (ofLex u₄).2 := fun hj ↦
            hu24 (ofLex.injective (Prod.ext hi42.symm hj))
          exact ⟨2, hi31, hj31, hi42, by simp [h23'.2, hj24, h34'.2]⟩
        · have hj42 := h24.resolve_left hi42
          by_cases hi41 : (ofLex u₄).1 = (ofLex u₁).1
          · exact ⟨3, hi31, hj31, hi41, hj42⟩
          · exact ⟨4, hi31, hj31,
              by simp [h12'.1, Ne.symm hi31, Ne.symm hi41, h23'.1, Ne.symm hi42, h34'.1], hj42⟩
    obtain ⟨t, ht⟩ := hex; exact ⟨t, ht, fun s hs ↦ hdisj s t hs ht⟩
  · rintro ⟨t, ht, _⟩
    rw [triple_mem_openCoverNerve_iff, triple_mem_openCoverNerve_iff]
    have hne13 : ofLex u₁ ≠ ofLex u₃ := fun h ↦ hu13 (ofLex.injective h)
    have hne24 : ofLex u₂ ≠ ofLex u₄ := fun h ↦ hu24 (ofLex.injective h)
    fin_cases t <;>
      simp only [starNervePathType_def, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or, List.nodup_nil, and_true] at ht
    · exact ⟨fun h ↦ (h.2.1.resolve_left hne13).1 ht.1.symm,
        fun h ↦ (h.2.1.resolve_left hne24).1 ht.2.1.symm⟩
    · exact ⟨fun h ↦ (h.2.1.resolve_left hne13).1 ht.1.symm,
        fun h ↦ (h.2.1.resolve_left hne24).2 ht.2.2.2⟩
    · exact ⟨fun h ↦ (h.2.1.resolve_left hne13).2 ht.2.1.symm,
        fun h ↦ (h.2.1.resolve_left hne24).1 ht.2.2.1.symm⟩
    · exact ⟨fun h ↦ (h.2.1.resolve_left hne13).2 ht.2.1.symm,
        fun h ↦ (h.2.1.resolve_left hne24).2 ht.2.2.2.symm⟩
    · exact ⟨fun h ↦ (h.2.1.resolve_left hne13).2 ht.2.1.symm,
        fun h ↦ (h.2.1.resolve_left hne24).2 ht.2.2.2.symm⟩

/-- For `(k = 3 ∧ 4 ≤ n) ∨ (k = 4 ∧ 3 ≤ n) ∨ (5 ≤ k ∧ 2 ≤ n)`, the first singular homology of
`|openCoverNerve (starConfigOpenCover k n)|` vanishes over every ring `R`. -/
theorem isZero_homology_one_openCoverNerve_starConfig {k n : ℕ}
    (hkn : (k = 3 ∧ 4 ≤ n) ∨ (k = 4 ∧ 3 ≤ n) ∨ (5 ≤ k ∧ 2 ≤ n)) (R : Type) [Ring R] :
    IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)).obj
      (TopCat.of (Realization (openCoverNerve (starConfigOpenCover k n)
        (nonempty_starConfigOpenCover k n))))) :=
  (isZero_singularHomology_one_chessboardComplex (m := n + 1) (k := k)
    (by omega) (by omega) (by omega) R).of_iso (starConfigNerveHomologyIsoChessboard k n R 1)

/-- For `(k = 3 ∧ 4 ≤ n) ∨ (k = 4 ∧ 3 ≤ n) ∨ (5 ≤ k ∧ 2 ≤ n)`, the Čech `E²_{1, 0}` entry
`(AlgebraicTopology.cechRowComplex (starConfigOpenCover k n) R 0).homology 1` vanishes over every
ring `R`. -/
theorem isZero_cechRowZero_homology_one_starConfig {k n : ℕ}
    (hkn : (k = 3 ∧ 4 ≤ n) ∨ (k = 4 ∧ 3 ≤ n) ∨ (5 ≤ k ∧ 2 ≤ n)) (R : Type) [Ring R] :
    IsZero ((AlgebraicTopology.cechRowComplex (starConfigOpenCover k n) R 0).homology 1) :=
  (isZero_homology_one_openCoverNerve_starConfig hkn R).of_iso
    (starConfigCechRowZeroHomologyIsoNerve (by omega) n R 1)

private lemma boundary_edge_tupleChain {k n : ℕ} (R : Type) [Ring R]
    {a b : Lex (Fin (n + 1) × Fin k)}
    (hab : (openCoverNerve (starConfigOpenCover k n)
      (nonempty_starConfigOpenCover k n)).oneSkeleton.Adj a b) :
    TauCeti.OrderedSimplicialChain.boundary
        (K := openCoverNerve (starConfigOpenCover k n) (nonempty_starConfigOpenCover k n)) R 0
        (TauCeti.OrderedSimplicialChain.tupleChain R ![a, b]) =
      TauCeti.OrderedSimplicialChain.tupleChain R ![b] -
        TauCeti.OrderedSimplicialChain.tupleChain R ![a] := by
  have hmem : Finset.univ.image ![a, b] ∈
      openCoverNerve (starConfigOpenCover k n) (nonempty_starConfigOpenCover k n) := by
    have himg : Finset.univ.image ![a, b] = ({a, b} : Finset _) := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi],
        fun hx ↦ by rcases hx with rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]⟩
    rw [himg]; exact (AbstractSimplicialComplex.oneSkeleton_adj.mp hab).2
  rw [TauCeti.OrderedSimplicialChain.boundary_tupleChain hmem, Fin.sum_univ_two,
    show ![a, b] ∘ (0 : Fin 2).succAbove = ![b] by ext i; fin_cases i; rfl,
    show ![a, b] ∘ (1 : Fin 2).succAbove = ![a] by ext i; fin_cases i; rfl]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, sub_eq_add_neg]

/-- For `(k = 3 ∧ 4 ≤ n) ∨ (k = 4 ∧ 3 ≤ n) ∨ (5 ≤ k ∧ 2 ≤ n)` and any ring `R`, every length-`3`
path `(u₁, u₂, u₃, u₄)` in `openCoverNerve (starConfigOpenCover k n)` admits a length-`2` path
`(u₁, v, u₄)` in the `1`-skeleton whose `1`-chain difference lies in `range (boundary R 1)`. -/
theorem shorten_length_three_path_openCoverNerve {k n : ℕ}
    (hkn : (k = 3 ∧ 4 ≤ n) ∨ (k = 4 ∧ 3 ≤ n) ∨ (5 ≤ k ∧ 2 ≤ n)) (R : Type) [Ring R]
    {u₁ u₂ u₃ u₄ : Lex (Fin (n + 1) × Fin k)}
    (h12 : (openCoverNerve (starConfigOpenCover k n)
      (nonempty_starConfigOpenCover k n)).oneSkeleton.Adj u₁ u₂)
    (h23 : (openCoverNerve (starConfigOpenCover k n)
      (nonempty_starConfigOpenCover k n)).oneSkeleton.Adj u₂ u₃)
    (h34 : (openCoverNerve (starConfigOpenCover k n)
      (nonempty_starConfigOpenCover k n)).oneSkeleton.Adj u₃ u₄) :
    ∃ v : Lex (Fin (n + 1) × Fin k),
      (openCoverNerve (starConfigOpenCover k n)
        (nonempty_starConfigOpenCover k n)).oneSkeleton.Adj u₁ v ∧
      (openCoverNerve (starConfigOpenCover k n)
        (nonempty_starConfigOpenCover k n)).oneSkeleton.Adj v u₄ ∧
      (TauCeti.OrderedSimplicialChain.tupleChain R ![u₁, u₂] +
          TauCeti.OrderedSimplicialChain.tupleChain R ![u₂, u₃] +
          TauCeti.OrderedSimplicialChain.tupleChain R ![u₃, u₄]) -
        (TauCeti.OrderedSimplicialChain.tupleChain R ![u₁, v] +
          TauCeti.OrderedSimplicialChain.tupleChain R ![v, u₄]) ∈
        LinearMap.range (TauCeti.OrderedSimplicialChain.boundary
          (K := openCoverNerve (starConfigOpenCover k n)
            (nonempty_starConfigOpenCover k n)) R 1) := by
  let N := openCoverNerve (starConfigOpenCover k n) (nonempty_starConfigOpenCover k n)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({(ofLex u₁).1, (ofLex u₄).1} : Finset (Fin (n + 1))))
    (t := Finset.univ) (by rw [Finset.card_univ, Fintype.card_fin]; exact
      Finset.card_le_two.trans_lt (by omega))
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({(ofLex u₁).2, (ofLex u₄).2} : Finset (Fin k)))
    (t := Finset.univ) (by rw [Finset.card_univ, Fintype.card_fin]; exact
      Finset.card_le_two.trans_lt (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi hj
  let v : Lex (Fin (n + 1) × Fin k) := toLex (i, j)
  have h1v : N.oneSkeleton.Adj u₁ v :=
    oneSkeleton_openCoverNerve_starConfig_adj.mpr ⟨Ne.symm hi.1, Ne.symm hj.1⟩
  have hv4 : N.oneSkeleton.Adj v u₄ := oneSkeleton_openCoverNerve_starConfig_adj.mpr ⟨hi.2, hj.2⟩
  refine ⟨v, h1v, hv4, ?_⟩
  let z : TauCeti.OrderedSimplicialChain N R 1 :=
    (TauCeti.OrderedSimplicialChain.tupleChain R ![u₁, u₂] +
      TauCeti.OrderedSimplicialChain.tupleChain R ![u₂, u₃] +
      TauCeti.OrderedSimplicialChain.tupleChain R ![u₃, u₄]) -
    (TauCeti.OrderedSimplicialChain.tupleChain R ![u₁, v] +
      TauCeti.OrderedSimplicialChain.tupleChain R ![v, u₄])
  have hout : N.outBoundary R 1 z = 0 := by
    rw [outBoundary_succ]
    simp only [z, map_sub, map_add, boundary_edge_tupleChain R h12,
      boundary_edge_tupleChain R h23, boundary_edge_tupleChain R h34,
      boundary_edge_tupleChain R h1v, boundary_edge_tupleChain R hv4]
    abel
  have hord : IsZero ((TauCeti.orderedSimplicialChainComplex N R).homology 1) :=
    (isZero_homology_one_openCoverNerve_starConfig hkn R).of_iso
      (TauCeti.orderedSimplicialHomologyIsoSingularHomology N R 1)
  let cls := N.cycleHomologyClass 1 z hout
  have hcls0 : cls = 0 := by simpa using ConcreteCategory.congr_hom (hord.eq_of_src (𝟙 _) 0) cls
  rwa [cycleHomologyClass_eq_zero_iff] at hcls0

end NervePathsAndH1

/-! ### 3. Closed-star cover of $N(\mathcal{U}_{n+1, k})$ and second homology -/

section ClosedStarAndH2

private def realizationCongrHomeomorph {ι : Type*} {K L : AbstractSimplicialComplex ι}
    (h : K = L) : Realization K ≃ₜ Realization L := by subst h; exact Homeomorph.refl _

private def realizationChessboardCongrLeft {m₁ m₂ k : ℕ} (hm : m₁ = m₂) :
    Realization (chessboardComplex m₁ k) ≃ₜ Realization (chessboardComplex m₂ k) := by
  subst hm; exact Homeomorph.refl _

/-- Vertex set of the closed star `S_i` in `openCoverNerve (starConfigOpenCover k n)` associated
to fixing particle `i : Fin (n + 1)` on leaf `j₀ : Fin k`. -/
def starNerveClosedStarVerts (k n : ℕ) (j₀ : Fin k) (i : Fin (n + 1)) :
    Set (Lex (Fin (n + 1) × Fin k)) :=
  toLex '' chessboardStarVerts (n + 1) k j₀ i

lemma starNerveClosedStarVerts_def (k n : ℕ) (j₀ : Fin k) (i : Fin (n + 1)) :
    starNerveClosedStarVerts k n j₀ i = toLex '' chessboardStarVerts (n + 1) k j₀ i := by rfl

@[simp, grind =] lemma mem_starNerveClosedStarVerts_iff {k n : ℕ} {j₀ : Fin k}
    {i : Fin (n + 1)} {p : Lex (Fin (n + 1) × Fin k)} :
    p ∈ starNerveClosedStarVerts k n j₀ i ↔
      ofLex p = (i, j₀) ∨ ((ofLex p).1 ≠ i ∧ (ofLex p).2 ≠ j₀) := by
  rw [starNerveClosedStarVerts_def]
  exact ⟨fun ⟨q, hq, hpq⟩ ↦ by simpa [← hpq] using mem_chessboardStarVerts_iff.mp hq,
    fun h ↦ ⟨ofLex p, mem_chessboardStarVerts_iff.mpr h, rfl⟩⟩

/-- For `4 ≤ n` and any fixed leaf `j₀ : Fin k`, every subsimplex `τ` of
`openCoverNerve (starConfigOpenCover k n)` of dimension at most `3` (`τ.card ≤ 4`) is contained in
some closed star `starNerveClosedStarVerts k n j₀ i`. -/
theorem exists_subset_starNerveClosedStarVerts {k n : ℕ} (hn : 4 ≤ n) (j₀ : Fin k)
    {τ : Finset (Lex (Fin (n + 1) × Fin k))}
    (hτ : τ ∈ openCoverNerve (starConfigOpenCover k n) (nonempty_starConfigOpenCover k n))
    (hcard : τ.card ≤ 4) :
    ∃ i : Fin (n + 1),
      (τ : Set (Lex (Fin (n + 1) × Fin k))) ⊆ starNerveClosedStarVerts k n j₀ i := by
  rw [openCoverNerve_starConfigOpenCover_eq, chessboardComplexLex_def, mem_relabelEquiv_iff] at hτ
  obtain ⟨i, hi⟩ := exists_subset_chessboardStarVerts_of_card_le (d := 4) (by omega) j₀ hτ
    (by simpa using hcard)
  exact ⟨i, fun p hp ↦ mem_starNerveClosedStarVerts_iff.mpr (mem_chessboardStarVerts_iff.mp
    (hi (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨p, Finset.mem_coe.mp hp, rfl⟩))))⟩

private def starNerveInterEquiv {k n : ℕ} (j₀ : Fin k) (s : Finset (Fin (n + 1))) :
    ↥(⋂ i ∈ s, starNerveClosedStarVerts k n j₀ i) ≃
      ↥(⋂ i ∈ s, chessboardStarVerts (n + 1) k j₀ i) where
  toFun p := ⟨ofLex p.1, by
    have hp := p.2; simp only [Set.mem_iInter] at hp ⊢
    exact fun i hi ↦ mem_chessboardStarVerts_iff.mpr
      (mem_starNerveClosedStarVerts_iff.mp (hp i hi))⟩
  invFun q := ⟨toLex q.1, by
    have hq := q.2; simp only [Set.mem_iInter] at hq ⊢
    exact fun i hi ↦ mem_starNerveClosedStarVerts_iff.mpr
      (mem_chessboardStarVerts_iff.mp (hq i hi))⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private lemma relabelEquiv_restrict_starNerveClosedStarVerts {k n : ℕ} (j₀ : Fin k)
    (s : Finset (Fin (n + 1))) :
    ((openCoverNerve (starConfigOpenCover k n) (nonempty_starConfigOpenCover k n)).restrict
        (⋂ i ∈ s, starNerveClosedStarVerts k n j₀ i)).relabelEquiv (starNerveInterEquiv j₀ s) =
      (chessboardComplex (n + 1) k).restrict (⋂ i ∈ s, chessboardStarVerts (n + 1) k j₀ i) := by
  classical
  apply SetLike.ext; intro τ
  rw [openCoverNerve_starConfigOpenCover_eq, chessboardComplexLex_def, mem_relabelEquiv_iff,
    mem_restrict_iff, mem_restrict_iff, mem_relabelEquiv_iff]
  refine (congrArg (· ∈ chessboardComplex (n + 1) k) ?_).to_iff
  ext x; simp [starNerveInterEquiv]

/-- For any finite set `s : Finset (Fin (n + 1))` with `2 ≤ s.card`, the intersection of the
closed stars `starNerveClosedStarVerts k n j₀ i` (`i ∈ s`) in
`openCoverNerve (starConfigOpenCover k n)` has geometric realization homeomorphic to
`|chessboardComplex (n + 1 - s.card) (k - 1)|`. -/
def starNerveClosedStarInterHomeomorph {k n : ℕ} (j₀ : Fin k) {s : Finset (Fin (n + 1))}
    (hs : 2 ≤ s.card) :
    Realization ((openCoverNerve (starConfigOpenCover k n)
        (nonempty_starConfigOpenCover k n)).restrict
      (⋂ i ∈ s, starNerveClosedStarVerts k n j₀ i)) ≃ₜ
      Realization (chessboardComplex (n + 1 - s.card) (k - 1)) :=
  (((openCoverNerve (starConfigOpenCover k n) _).restrict _).relabelEquivHomeomorph
    (starNerveInterEquiv j₀ s)).trans
    ((realizationCongrHomeomorph (relabelEquiv_restrict_starNerveClosedStarVerts j₀ s)).trans
      (chessboardStarInterHomeomorph j₀ hs))

/-- When `2 ≤ s.card` and `s.card ≤ n` (`s.card = l + 1` with `1 ≤ l ≤ n - 1`), the intersection of
the closed stars `S_i` (`i ∈ s`) in `openCoverNerve (starConfigOpenCover k n)` has geometric
realization homeomorphic to `|openCoverNerve (starConfigOpenCover (k - 1) (n - s.card))|`
(`|N(U_{n - l, k - 1})|`). -/
def starNerveClosedStarInterHomeomorphNerve {k n : ℕ} (j₀ : Fin k) {s : Finset (Fin (n + 1))}
    (hs : 2 ≤ s.card) (hsn : s.card ≤ n) :
    Realization ((openCoverNerve (starConfigOpenCover k n)
        (nonempty_starConfigOpenCover k n)).restrict
      (⋂ i ∈ s, starNerveClosedStarVerts k n j₀ i)) ≃ₜ
      Realization (openCoverNerve (starConfigOpenCover (k - 1) (n - s.card))
        (nonempty_starConfigOpenCover (k - 1) (n - s.card))) :=
  (starNerveClosedStarInterHomeomorph j₀ hs).trans
    ((realizationChessboardCongrLeft (by omega : n + 1 - s.card = n - s.card + 1)).trans
      ((chessboardComplexLexHomeomorph (n - s.card + 1) (k - 1)).trans
        (realizationCongrHomeomorph
          (openCoverNerve_starConfigOpenCover_eq (k - 1) (n - s.card)).symm)))

/-- For `4 ≤ k` and `4 ≤ n`, both `H₁` and `H₂` of the nerve of `chessboardStarOpenCover (n + 1) k`
vanish over every ring `R`. -/
theorem isZero_homology_one_two_starCoverNerve {k n : ℕ} (hk : 4 ≤ k) (hn : 4 ≤ n)
    (j₀ : Fin k) (R : Type) [Ring R] :
    IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)).obj
        (TopCat.of (Realization (openCoverNerve (chessboardStarOpenCover (n + 1) k (by omega) j₀)
          (nonempty_chessboardStarOpenCover (n + 1) k (by omega) j₀))))) ∧
      IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} R) 2).obj (ModuleCat.of R R)).obj
        (TopCat.of (Realization (openCoverNerve (chessboardStarOpenCover (n + 1) k (by omega) j₀)
          (nonempty_chessboardStarOpenCover (n + 1) k (by omega) j₀))))) :=
  ⟨isZero_singularHomology_openCoverNerve_chessboardStarOpenCover (by omega) (by omega) le_rfl
      (by omega) j₀ R,
   isZero_singularHomology_openCoverNerve_chessboardStarOpenCover (by omega) (by omega) (by omega)
      (by omega) j₀ R⟩

/-- For `4 ≤ k` and `4 ≤ n`, both Čech `E²_{1, 0}` and `E²_{2, 0}` of
`chessboardStarOpenCover (n + 1) k` vanish over every ring `R`. -/
theorem isZero_cechRowZero_one_two_starCover {k n : ℕ} (hk : 4 ≤ k) (hn : 4 ≤ n)
    (j₀ : Fin k) (R : Type) [Ring R] :
    IsZero ((AlgebraicTopology.cechRowComplex
        (chessboardStarOpenCover (n + 1) k (by omega) j₀) R 0).homology 1) ∧
      IsZero ((AlgebraicTopology.cechRowComplex
        (chessboardStarOpenCover (n + 1) k (by omega) j₀) R 0).homology 2) :=
  ⟨isZero_cechRowComplex_zero_homology_one_chessboardStarOpenCover (by omega) (by omega) (by omega)
      (by omega) j₀ R,
   isZero_cechRowComplex_zero_homology_two_chessboardStarOpenCover (by omega) (by omega) (by omega)
      (by omega) j₀ R⟩

/-- For `(7 ≤ k ∧ 3 ≤ n) ∨ (k = 6 ∧ 4 ≤ n) ∨ (k = 5 ∧ 5 ≤ n) ∨ (k = 4 ∧ 6 ≤ n)`, the second
singular homology of `|openCoverNerve (starConfigOpenCover k n)|` vanishes over every ring `R`. -/
theorem isZero_homology_two_openCoverNerve_starConfig {k n : ℕ}
    (hkn : (7 ≤ k ∧ 3 ≤ n) ∨ (k = 6 ∧ 4 ≤ n) ∨ (k = 5 ∧ 5 ≤ n) ∨ (k = 4 ∧ 6 ≤ n))
    (R : Type) [Ring R] :
    IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} R) 2).obj (ModuleCat.of R R)).obj
      (TopCat.of (Realization (openCoverNerve (starConfigOpenCover k n)
        (nonempty_starConfigOpenCover k n))))) :=
  (isZero_singularHomology_two_chessboardComplex (m := n + 1) (k := k)
    (by omega) (by omega) (by omega) R).of_iso (starConfigNerveHomologyIsoChessboard k n R 2)

/-- For `(7 ≤ k ∧ 3 ≤ n) ∨ (k = 6 ∧ 4 ≤ n) ∨ (k = 5 ∧ 5 ≤ n) ∨ (k = 4 ∧ 6 ≤ n)`, the Čech
`E²_{2, 0}` entry of `starConfigOpenCover k n` vanishes over every ring `R`. -/
theorem isZero_cechRowZero_homology_two_starConfig {k n : ℕ}
    (hkn : (7 ≤ k ∧ 3 ≤ n) ∨ (k = 6 ∧ 4 ≤ n) ∨ (k = 5 ∧ 5 ≤ n) ∨ (k = 4 ∧ 6 ≤ n))
    (R : Type) [Ring R] :
    IsZero ((AlgebraicTopology.cechRowComplex (starConfigOpenCover k n) R 0).homology 2) :=
  (isZero_homology_two_openCoverNerve_starConfig hkn R).of_iso
    (starConfigCechRowZeroHomologyIsoNerve (by omega) n R 2)

/-- For `4 ≤ k`, `H₂(|openCoverNerve (starConfigOpenCover k 2)|; ℤ) ≠ 0`. -/
theorem not_isZero_homology_two_openCoverNerve_three_particles {k : ℕ} (hk : 4 ≤ k) :
    ¬ IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (Realization (openCoverNerve (starConfigOpenCover k 2)
        (nonempty_starConfigOpenCover k 2))))) := fun hz ↦
  not_isZero_singularHomology_two_chessboardComplex_three_left hk
    (hz.of_iso (starConfigNerveHomologyIsoChessboard k 2 ℤ 2).symm)

/-- For `3 ≤ n`, `H₂(|openCoverNerve (starConfigOpenCover 3 n)|; ℤ) ≠ 0`. -/
theorem not_isZero_homology_two_openCoverNerve_three_leaves {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (Realization (openCoverNerve (starConfigOpenCover 3 n)
        (nonempty_starConfigOpenCover 3 n))))) := fun hz ↦
  not_isZero_singularHomology_two_chessboardComplex_three_right (m := n + 1) (by omega)
    (hz.of_iso (starConfigNerveHomologyIsoChessboard 3 n ℤ 2).symm)

/-- For `5 ≤ k` and any division ring `𝔽`, `β₂(|N(U_{3, k})|; 𝔽) = k³ - 6k² + 8k - 1`. -/
theorem bettiNumber_two_openCoverNerve_three_particles {k : ℕ} (hk : 5 ≤ k)
    (𝔽 : Type) [DivisionRing 𝔽] :
    (TauCeti.bettiNumber 𝔽 (Realization (openCoverNerve (starConfigOpenCover k 2)
        (nonempty_starConfigOpenCover k 2))) 2 : ℤ) =
      (k : ℤ) ^ 3 - 6 * (k : ℤ) ^ 2 + 8 * (k : ℤ) - 1 := by
  rw [show TauCeti.bettiNumber 𝔽 (Realization (openCoverNerve (starConfigOpenCover k 2)
        (nonempty_starConfigOpenCover k 2))) 2 =
      TauCeti.bettiNumber 𝔽 (Realization (chessboardComplex k 3)) 2 by
    rw [TauCeti.bettiNumber_def, TauCeti.bettiNumber_def]
    exact ((starConfigNerveHomologyIsoChessboard k 2 𝔽 2) ≪≫
      chessboardTransposeSingularHomologyIso 3 k (ModuleCat.of 𝔽 𝔽) 2).toLinearEquiv.finrank_eq,
    bettiNumber_two_realization_chessboardComplex_three_right hk 𝔽]; ring

/-- For `4 ≤ n` and any division ring `𝔽`, `β₂(|N(U_{n+1, 3})|; 𝔽) = n³ - 3n² - n + 2`. -/
theorem bettiNumber_two_openCoverNerve_three_leaves {n : ℕ} (hn : 4 ≤ n)
    (𝔽 : Type) [DivisionRing 𝔽] :
    (TauCeti.bettiNumber 𝔽 (Realization (openCoverNerve (starConfigOpenCover 3 n)
        (nonempty_starConfigOpenCover 3 n))) 2 : ℤ) =
      (n : ℤ) ^ 3 - 3 * (n : ℤ) ^ 2 - (n : ℤ) + 2 := by
  rw [show TauCeti.bettiNumber 𝔽 (Realization (openCoverNerve (starConfigOpenCover 3 n)
        (nonempty_starConfigOpenCover 3 n))) 2 =
      TauCeti.bettiNumber 𝔽 (Realization (chessboardComplex (n + 1) 3)) 2 by
    rw [TauCeti.bettiNumber_def, TauCeti.bettiNumber_def]
    exact (starConfigNerveHomologyIsoChessboard 3 n 𝔽 2).toLinearEquiv.finrank_eq,
    bettiNumber_two_realization_chessboardComplex_three_right (m := n + 1) (by omega) 𝔽]
  push_cast; ring

end ClosedStarAndH2

/-! ### 4. Sharp $\mathrm{FI}_{k,o}$ finite generation of $H_i(F_\bullet(\Gamma_k); R)$ -/

section RepresentationStability

/-- Sharp `FI_{k,o}`-generation degree of `H₁(F_•(Γ_k); ℤ)` (`4` for `k = 3`, `3` for `k = 4`,
`2` for `k ≥ 5`). -/
def starGenDeg (k : ℕ) : ℕ := if k = 3 then 4 else if k = 4 then 3 else 2

lemma starGenDeg_def (k : ℕ) : starGenDeg k = if k = 3 then 4 else if k = 4 then 3 else 2 := by rfl
@[simp, grind =] lemma starGenDeg_three : starGenDeg 3 = 4 := by rfl
@[simp, grind =] lemma starGenDeg_four : starGenDeg 4 = 3 := by rfl
@[simp, grind =] lemma starGenDeg_of_five_le {k : ℕ} (hk : 5 ≤ k) : starGenDeg k = 2 := by
  rw [starGenDeg_def]; split_ifs <;> omega

/-- For `3 ≤ k` and every commutative ring `R`, `H₀(F_n(Γ_k); R)` is a finitely generated `R`-module
in every degree `n : ℕ`. -/
theorem starConfigHomologyModule_zero_finite {k : ℕ} (hk : 3 ≤ k) (R : Type) [CommRing R]
    (n : ℕ) : Module.Finite R ((starConfigHomologyModule k R 0).obj n) := by
  have hpc : PathConnectedSpace (starConfigTop k n) := starConfig_pathConnectedSpace hk n
  let x₀ : starConfigTop k n := Classical.choice hpc.nonempty
  let iso₀ : ((singularHomologyFunctor.{0} (ModuleCat.{0} R) 0).obj (ModuleCat.of R R)).obj
      (starConfigTop k n) ≅ ModuleCat.of R R :=
    { hom := (starConfigTop k n).singularHomology₀ε (ModuleCat.of R R)
      inv := TauCeti.singularHomology₀Section (ModuleCat.of R R) x₀
      hom_inv_id := TauCeti.singularHomology₀ε_singularHomology₀Section (ModuleCat.of R R) x₀
      inv_hom_id := TauCeti.singularHomology₀Section_singularHomology₀ε (ModuleCat.of R R) x₀ }
  exact Module.Finite.equiv iso₀.toLinearEquiv.symm

/-- For `3 ≤ k` and every commutative ring `R`, `H₀(F_•(Γ_k); R)` is generated in degree `0` as an
`FI_{k,o}`-module. -/
theorem starConfigHomologyModule_zero_isGeneratedInDegreeLE {k : ℕ} (hk : 3 ≤ k)
    (R : Type) [CommRing R] :
    (starConfigHomologyModule k R 0).IsGeneratedInDegreeLE 0 := by
  rw [FIOrderedModule.isGeneratedInDegreeLE_iff_step_span]; intro n _ y
  have hpc₀ : PathConnectedSpace (starConfigTop k n) := starConfig_pathConnectedSpace hk n
  have hpc₁ : PathConnectedSpace (starConfigTop k (n + 1)) :=
    starConfig_pathConnectedSpace hk (n + 1)
  let x₀ : starConfigTop k n := Classical.choice hpc₀.nonempty
  let j₀ : Fin k := ⟨0, by omega⟩
  let fTop : starConfigTop k n ⟶ starConfigTop k (n + 1) :=
    TopCat.ofHom ((starConfigFIOrderedSpace k).map (FIOrderedHom.insertAt n 0 j₀))
  let r : R := (starConfigTop k (n + 1)).singularHomology₀ε (ModuleCat.of R R) y
  let x : (starConfigHomologyModule k R 0).obj n :=
    TauCeti.singularHomology₀Section (ModuleCat.of R R) x₀ r
  refine ⟨Finsupp.single (0, j₀) x, ?_⟩
  rw [FIOrderedModule.stepInsertMap_single, starConfigHomologyModule_map]
  exact (ConcreteCategory.congr_hom
    (TauCeti.singularHomology₀Section_naturality (ModuleCat.of R R) fTop x₀) r).trans
    (ConcreteCategory.congr_hom
      (TauCeti.singularHomology₀ε_singularHomology₀Section (ModuleCat.of R R) (fTop x₀)) y)

/-- For `3 ≤ k` and every commutative ring `R`, `H₀(F_•(Γ_k); R)` is a finitely generated
`FI_{k,o}`-module. -/
theorem starConfigHomologyModule_zero_isFinitelyGenerated {k : ℕ} (hk : 3 ≤ k)
    (R : Type) [CommRing R] :
    (starConfigHomologyModule k R 0).IsFinitelyGenerated :=
  (FIOrderedModule.isFinitelyGenerated_iff_finite_and_generatedInDegreeLE _).mpr
    ⟨starConfigHomologyModule_zero_finite hk R, 0,
      starConfigHomologyModule_zero_isGeneratedInDegreeLE hk R⟩

/-- For `2 ≤ i`, every `k : ℕ`, and every commutative ring `R`, `H_i(F_•(Γ_k); R)` is generated in
degree `0` as an `FI_{k,o}`-module. -/
theorem starConfigHomologyModule_isGeneratedInDegreeLE_of_two_le (k : ℕ) {i : ℕ} (hi : 2 ≤ i)
    (R : Type) [CommRing R] :
    (starConfigHomologyModule k R i).IsGeneratedInDegreeLE 0 := by
  rw [FIOrderedModule.isGeneratedInDegreeLE_iff_step_span]; intro n _ y
  have : Subsingleton ((starConfigHomologyModule k R i).obj (n + 1)) :=
    ModuleCat.isZero_iff_subsingleton.mp
      (starConfig_singularHomology_isZero_of_two_le k (n + 1) hi (ModuleCat.of R R))
  exact ⟨0, Subsingleton.elim _ y⟩

/-- For `2 ≤ i`, every `k : ℕ`, and every commutative ring `R`, `H_i(F_•(Γ_k); R)` is a finitely
generated `FI_{k,o}`-module. -/
theorem starConfigHomologyModule_isFinitelyGenerated_of_two_le (k : ℕ) {i : ℕ} (hi : 2 ≤ i)
    (R : Type) [CommRing R] :
    (starConfigHomologyModule k R i).IsFinitelyGenerated := by
  rw [FIOrderedModule.isFinitelyGenerated_iff_finite_and_generatedInDegreeLE]
  refine ⟨fun n ↦ ?_, 0, starConfigHomologyModule_isGeneratedInDegreeLE_of_two_le k hi R⟩
  have hsub : Subsingleton ((starConfigHomologyModule k R i).obj n) :=
    ModuleCat.isZero_iff_subsingleton.mp
      (starConfig_singularHomology_isZero_of_two_le k n hi (ModuleCat.of R R))
  exact ⟨⟨∅, eq_top_iff.mpr fun x _ ↦ (@Subsingleton.elim _ hsub x 0) ▸ Submodule.zero_mem _⟩⟩

/-- For `3 ≤ k` and every commutative ring `R`, `H₁(F_•(Γ_k); R)` is generated in degree at most
`starGenDeg k` (`4` for `k = 3`, `3` for `k = 4`, and `2` for `k ≥ 5`). -/
theorem starConfigHomologyModule_one_isGeneratedInDegreeLE {k : ℕ} (hk : 3 ≤ k)
    (R : Type) [CommRing R] :
    (starConfigHomologyModule k R 1).IsGeneratedInDegreeLE (starGenDeg k) := by
  rw [FIOrderedModule.isGeneratedInDegreeLE_iff_step_span]; intro n hn
  rw [surjective_stepInsertMap_iff_isZero_chessboard_H1 hk
    (by rw [starGenDeg_def] at hn; split_ifs at hn <;> omega) R]
  refine isZero_singularHomology_one_chessboardComplex ?_ hk ?_ R <;>
    (rw [starGenDeg_def] at hn; split_ifs at hn <;> omega)

/-- For `3 ≤ k` and every Noetherian commutative ring `R`, `H₁(F_•(Γ_k); R)` is a finitely generated
`FI_{k,o}`-module. -/
theorem starConfigHomologyModule_one_isFinitelyGenerated {k : ℕ} (hk : 3 ≤ k)
    (R : Type) [CommRing R] [IsNoetherianRing R] :
    (starConfigHomologyModule k R 1).IsFinitelyGenerated :=
  (FIOrderedModule.isFinitelyGenerated_iff_finite_and_generatedInDegreeLE _).mpr
    ⟨starConfigHomologyModule_one_finite k R, starGenDeg k,
      starConfigHomologyModule_one_isGeneratedInDegreeLE hk R⟩

/-- For `3 ≤ k`, every Noetherian commutative ring `R`, and every homological degree `i : ℕ`,
`H_i(F_•(Γ_k); R)` is a finitely generated `FI_{k,o}`-module generated in degree `starGenDeg k`
(`4` for `k = 3`, `3` for `k = 4`, `2` for `k ≥ 5`) when `i = 1`, and in degree `0` when `i ≠ 1`. -/
theorem rep_stability_for_star {k : ℕ} (hk : 3 ≤ k) (R : Type) [CommRing R] [IsNoetherianRing R]
    (i : ℕ) :
    (starConfigHomologyModule k R i).IsFinitelyGenerated ∧
      (starConfigHomologyModule k R i).IsGeneratedInDegreeLE
        (if i = 1 then starGenDeg k else 0) := by
  rcases i with _ | _ | j
  · exact ⟨starConfigHomologyModule_zero_isFinitelyGenerated hk R,
      starConfigHomologyModule_zero_isGeneratedInDegreeLE hk R⟩
  · exact ⟨starConfigHomologyModule_one_isFinitelyGenerated hk R,
      starConfigHomologyModule_one_isGeneratedInDegreeLE hk R⟩
  · exact ⟨starConfigHomologyModule_isFinitelyGenerated_of_two_le k (by omega) R,
      starConfigHomologyModule_isGeneratedInDegreeLE_of_two_le k (by omega) R⟩

/-- Exact generation-degree optimality over `ℤ`: for `3 ≤ k` and any `m : ℕ`,
`H₁(F_•(Γ_k); ℤ)` is generated in degree at most `m` if and only if `starGenDeg k ≤ m`. -/
theorem starConfigHomologyModule_one_int_isGeneratedInDegreeLE_iff {k : ℕ} (hk : 3 ≤ k) (m : ℕ) :
    (starConfigHomologyModule k ℤ 1).IsGeneratedInDegreeLE m ↔ starGenDeg k ≤ m := by
  refine ⟨fun hgen ↦ ?_, fun hle ↦
    (starConfigHomologyModule_one_isGeneratedInDegreeLE hk ℤ).mono hle⟩
  by_contra hlt; push Not at hlt
  let n₀ : ℕ := starGenDeg k - 1
  have hn₀_pos : 1 ≤ n₀ := by dsimp only [n₀]; rw [starGenDeg_def]; split_ifs <;> omega
  have hsurj := (FIOrderedModule.isGeneratedInDegreeLE_iff_step_span
    (starConfigHomologyModule k ℤ 1) m).mp hgen n₀ (by dsimp only [n₀]; omega)
  have hzero := (surjective_stepInsertMap_iff_isZero_chessboard_H1 hk hn₀_pos ℤ).mp hsurj
  by_cases hk3 : k = 3
  · subst hk3; exact not_isZero_singularHomology_one_chessboardComplex_four_three hzero
  · by_cases hk4 : k = 4
    · subst hk4; exact not_isZero_singularHomology_one_chessboardComplex_three_four hzero
    · rw [show n₀ + 1 = 2 by dsimp only [n₀]; rw [starGenDeg_of_five_le (by omega)]] at hzero
      exact not_isZero_singularHomology_one_chessboardComplex_two_left (by omega) hzero

end RepresentationStability

/-! ### 5. Finite presentation for $k \ge 4$ and infinite presentation for $k = 3$ -/

section PresentationAndThreeLeaves

/-- Presentation degree bound of `H₁(F_•(Γ_k); R)` for `k ≥ 4` (`6, 5, 4, 3`). -/
def starPresDeg (k : ℕ) : ℕ := if k = 4 then 6 else if k = 5 then 5 else if k = 6 then 4 else 3

lemma starPresDeg_def (k : ℕ) :
    starPresDeg k = if k = 4 then 6 else if k = 5 then 5 else if k = 6 then 4 else 3 := by rfl
@[simp, grind =] lemma starPresDeg_four : starPresDeg 4 = 6 := by rfl
@[simp, grind =] lemma starPresDeg_five : starPresDeg 5 = 5 := by rfl
@[simp, grind =] lemma starPresDeg_six : starPresDeg 6 = 4 := by rfl
@[simp, grind =] lemma starPresDeg_of_seven_le {k : ℕ} (hk : 7 ≤ k) : starPresDeg k = 3 := by
  rw [starPresDeg_def]; split_ifs <;> omega

/-- Canonical `FI_{k,o}`-module surjection from the free module on the degree-`≤ starGenDeg k`
truncation of `H₁(F_•(Γ_k); R)` onto `H₁(F_•(Γ_k); R)`. -/
def starConfigTruncateGenHom (k : ℕ) (R : Type) [CommRing R] :
    FIOrderedModule.Hom
      (FIOrderedModule.freeModOfFB R k
        ((starConfigHomologyModule k R 1).toFBModule.truncate (starGenDeg k)))
      (starConfigHomologyModule k R 1) :=
  (FIOrderedModule.freeModOfFBHomEquiv _ _).symm
    ((starConfigHomologyModule k R 1).toFBModule.truncateIncl (starGenDeg k))

/-- For `3 ≤ k` and every commutative ring `R`, `starConfigTruncateGenHom k R` is surjective in
every degree `n : ℕ`. -/
theorem starConfigTruncateGenHom_surjective {k : ℕ} (hk : 3 ≤ k) (R : Type) [CommRing R]
    (n : ℕ) : Function.Surjective ((starConfigTruncateGenHom k R).app n) := by
  let U := starConfigHomologyModule k R 1
  let W := U.toFBModule.truncate (starGenDeg k)
  rw [← LinearMap.range_eq_top]
  refine top_unique ((starConfigHomologyModule_one_isGeneratedInDegreeLE hk R n).symm.le.trans
    (Submodule.span_le.mpr ?_))
  rintro _ ⟨m, hmk, f, x, rfl⟩
  obtain ⟨w, hw⟩ := U.toFBModule.truncateIncl_surjective_of_le (starGenDeg k) hmk x
  let p := f.factorMonoRight
  refine ⟨FIOrderedModule.freeModOfFB.ofSingle W p.1 (p.2 • w), ?_⟩
  change ((FIOrderedModule.freeModOfFBHomEquiv W U).symm
    (U.toFBModule.truncateIncl (starGenDeg k))).app n
      (FIOrderedModule.freeModOfFB.ofSingle W p.1 (p.2 • w)) = U.map f x
  rw [FIOrderedModule.freeModOfFBHomEquiv_symm_ofSingle,
    (U.toFBModule.truncateIncl (starGenDeg k)).map_smul', hw]
  change U.map p.1.val (U.map (FIOrderedHom.ofPerm k p.2) x) = U.map f x
  rw [← U.map_comp, FIOrderedHom.factorMonoRight_comp]

/-- For `4 ≤ k` and every Noetherian commutative ring `R`, `H₁(F_•(Γ_k); R)` is presented as an
`FI_{k,o}`-module in degree at most `starPresDeg k` (`6` for `k = 4`, `5` for `k = 5`, `4` for
`k = 6`, and `3` for `k ≥ 7`). -/
theorem starConfigHomologyModule_one_isPresentedInDegreeLE {k : ℕ} (hk : 4 ≤ k)
    (R : Type) [CommRing R] [IsNoetherianRing R] :
    (starConfigHomologyModule k R 1).IsPresentedInDegreeLE (starPresDeg k) := by
  let U := starConfigHomologyModule k R 1
  let N : ℕ := starPresDeg k - 1
  have hN_eq : N + 1 = starPresDeg k := by
    dsimp only [N]; rw [starPresDeg_def]; split_ifs <;> omega
  have hgen_le : starGenDeg k ≤ N + 1 := by
    rw [hN_eq, starGenDeg_def, starPresDeg_def]; split_ifs <;> omega
  rw [← hN_eq]
  refine FIOrderedModule.isPresentedInDegreeLE_of_ker_stepInsertQuotMap_eq_bot
    (starConfigTruncateGenHom k R) (starConfigTruncateGenHom_surjective (by omega) R) N
    (U.toFBModule.truncate_isFinitelyGenerated (starGenDeg k)
      fun n _ ↦ starConfigHomologyModule_one_finite k R n)
    ((U.toFBModule.truncate_isGeneratedInDegreeLE (starGenDeg k)).mono hgen_le) fun n hn ↦ ?_
  rw [ker_stepInsertQuotMap_eq_bot_iff_isZero_chessboard_H2 (by omega) n R]
  refine isZero_singularHomology_two_chessboardComplex ?_ hk ?_ R <;>
    (dsimp only [N] at hn; rw [starPresDeg_def] at hn; split_ifs at hn <;> omega)

/-- For `4 ≤ k` and every Noetherian commutative ring `R`, `H₁(F_•(Γ_k); R)` is a finitely presented
`FI_{k,o}`-module. -/
theorem starConfigHomologyModule_one_isFinitelyPresented {k : ℕ} (hk : 4 ≤ k)
    (R : Type) [CommRing R] [IsNoetherianRing R] :
    (starConfigHomologyModule k R 1).IsFinitelyPresented :=
  (FIOrderedModule.isFinitelyPresented_iff_exists_isPresentedInDegreeLE _).mpr
    ⟨starPresDeg k, starConfigHomologyModule_one_isPresentedInDegreeLE hk R⟩

private lemma not_isPresentedInDegreeLE_two_of_not_isZero_H2 {k : ℕ} (hk : 3 ≤ k)
    (R : Type) [CommRing R]
    (hH2 : ¬ IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} R) 2).obj
      (ModuleCat.of R R)).obj (TopCat.of (Realization (chessboardComplex 3 k))))) :
    ¬ (starConfigHomologyModule k R 1).IsPresentedInDegreeLE 2 := by
  rintro ⟨V, W, φ, ψ, _, _, hV2, hW2, hsurj, hexact⟩
  let ψK : FIOrderedModule.Hom (FIOrderedModule.freeModOfFB R k V) φ.ker.toFIOrderedModule :=
    { app := fun m ↦ (ψ.app m).codRestrict (φ.ker.carrier m) fun x ↦ by
        rw [FIOrderedModule.Hom.ker_carrier, ← hexact m]; exact ⟨x, rfl⟩
      naturality := fun g x ↦ Subtype.ext (ψ.naturality g x) }
  have hψK_surj : ∀ m, Function.Surjective (ψK.app m) := fun m ⟨y, hy⟩ ↦ by
    rw [FIOrderedModule.Hom.ker_carrier, ← hexact m] at hy
    obtain ⟨x, rfl⟩ := hy; exact ⟨x, Subtype.ext rfl⟩
  have hker_ne :
      LinearMap.ker (FIOrderedModule.stepInsertQuotMap (starConfigHomologyModule k R 1) 1) ≠ ⊥ :=
    fun hbot ↦ hH2 ((ker_stepInsertQuotMap_eq_bot_iff_isZero_chessboard_H2 hk 1 R).mp hbot)
  exact FIOrderedModule.not_ker_isGeneratedInDegreeLE_of_ker_stepInsertQuotMap_ne_bot
    φ hsurj 1 (hW2 3 (by omega)) hker_ne
    (FIOrderedModule.isGeneratedInDegreeLE_of_freeModOfFB_surj ψK hψK_surj hV2)

/-- For every `4 ≤ k`, `H₁(F_•(Γ_k); ℤ)` cannot be presented as an `FI_{k,o}`-module in
degree `≤ 2`. -/
theorem not_starConfigHomologyOne_int_isPresentedInDegreeLE_two {k : ℕ} (hk : 4 ≤ k) :
    ¬ (starConfigHomologyModule k ℤ 1).IsPresentedInDegreeLE 2 :=
  not_isPresentedInDegreeLE_two_of_not_isZero_H2 (by omega) ℤ
    (not_isZero_singularHomology_two_chessboardComplex_three_left hk)

/-- Exact presentation degree for `7 ≤ k` over `ℤ`: `H₁(F_•(Γ_k); ℤ)` is presented in degree at
most `m` if and only if `3 ≤ m`. -/
theorem starConfigHomologyOne_int_isPresentedInDegreeLE_iff {k : ℕ} (hk : 7 ≤ k) (m : ℕ) :
    (starConfigHomologyModule k ℤ 1).IsPresentedInDegreeLE m ↔ 3 ≤ m := by
  refine ⟨fun hpres ↦ ?_, fun hm ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    exact not_starConfigHomologyOne_int_isPresentedInDegreeLE_two (by omega) (hpres.mono (by omega))
  · have h3 := starConfigHomologyModule_one_isPresentedInDegreeLE (by omega : 4 ≤ k) ℤ
    rw [starPresDeg_of_seven_le hk] at h3; exact h3.mono hm

private lemma not_ker_isFinitelyGenerated_of_forall_not_isZero_H2 {k : ℕ} (hk : 3 ≤ k)
    (R : Type) [CommRing R]
    (hH2 : ∀ n ≥ 2, ¬ IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} R) 2).obj
      (ModuleCat.of R R)).obj (TopCat.of (Realization (chessboardComplex (n + 2) k)))))
    {W : FBModule.{0, 0} R} (hW : W.IsFinitelyGenerated)
    (φ : FIOrderedModule.Hom (FIOrderedModule.freeModOfFB R k W)
      (starConfigHomologyModule k R 1))
    (hsurj : ∀ n, Function.Surjective (φ.app n)) :
    ¬ φ.ker.toFIOrderedModule.IsFinitelyGenerated := by
  intro hKfg
  rw [FIOrderedModule.isFinitelyGenerated_iff_finite_and_generatedInDegreeLE] at hKfg
  obtain ⟨_, mK, hmK⟩ := hKfg; obtain ⟨⟨mW, hmW⟩, _⟩ := hW
  let n : ℕ := max (max mK mW) 2
  have hker_ne :
      LinearMap.ker (FIOrderedModule.stepInsertQuotMap (starConfigHomologyModule k R 1) n) ≠ ⊥ :=
    fun hbot ↦ hH2 n (le_max_right _ _)
      ((ker_stepInsertQuotMap_eq_bot_iff_isZero_chessboard_H2 hk n R).mp hbot)
  exact FIOrderedModule.not_ker_isGeneratedInDegreeLE_of_ker_stepInsertQuotMap_ne_bot
    φ hsurj n (hmW (n + 2) (by omega)) hker_ne (hmK.mono (by omega))

/-- For `k = 3`, the kernel of ANY degreewise surjective `FI_{3,o}`-morphism
`φ : freeModOfFB ℤ 3 W ↠ H₁(F_•(Γ_3); ℤ)` from a finitely generated `FB`-module `W` is NOT finitely
generated as an `FI_{3,o}`-module. -/
theorem not_ker_isFinitelyGenerated_starConfig_three
    {W : FBModule.{0, 0} ℤ} (hW : W.IsFinitelyGenerated)
    (φ : FIOrderedModule.Hom (FIOrderedModule.freeModOfFB ℤ 3 W)
      (starConfigHomologyModule 3 ℤ 1))
    (hsurj : ∀ n, Function.Surjective (φ.app n)) :
    ¬ φ.ker.toFIOrderedModule.IsFinitelyGenerated :=
  not_ker_isFinitelyGenerated_of_forall_not_isZero_H2 le_rfl ℤ
    (fun n _ ↦ not_isZero_singularHomology_two_chessboardComplex_three_right (m := n + 2)
      (by omega)) hW φ hsurj

/-- Concrete specialization of `not_ker_isFinitelyGenerated_starConfig_three`: the kernel of the
canonical degree-`≤ 4` generating surjection `starConfigTruncateGenHom 3 ℤ` onto `H₁(F_•(Γ_3); ℤ)`
is not finitely generated. -/
theorem not_ker_starConfigTruncateGenHom_isFinitelyGenerated_three :
    ¬ (starConfigTruncateGenHom 3 ℤ).ker.toFIOrderedModule.IsFinitelyGenerated :=
  not_ker_isFinitelyGenerated_starConfig_three
    ((starConfigHomologyModule 3 ℤ 1).toFBModule.truncate_isFinitelyGenerated (starGenDeg 3)
      fun n _ ↦ starConfigHomologyModule_one_finite 3 ℤ n)
    (starConfigTruncateGenHom 3 ℤ) (starConfigTruncateGenHom_surjective le_rfl ℤ)

/-- Over a Noetherian commutative ring `R`, if `H_i(F_•(Γ_k); R)` is a finitely presented
`FI_{k,o}`-module, then every finitely generated `FB`-module `W'` equipped with a degreewise
surjective presentation `φ' : freeModOfFB R k W' ↠ H_i(F_•(Γ_k); R)` admits a finitely generated
relation `FB`-module `V'` and an exact presentation
`freeModOfFB R k V' → freeModOfFB R k W' → H_i(F_•(Γ_k); R) → 0`. -/
theorem exists_finitePresentation_starConfigHomologyModule {k i : ℕ}
    {R : Type} [CommRing R] [IsNoetherianRing R]
    (hfp : (starConfigHomologyModule k R i).IsFinitelyPresented)
    {W' : FBModule.{0, 0} R} (hW' : W'.IsFinitelyGenerated)
    (φ' : FIOrderedModule.Hom (FIOrderedModule.freeModOfFB R k W')
      (starConfigHomologyModule k R i))
    (hφ' : ∀ n, Function.Surjective (φ'.app n)) :
    ∃ (V' : FBModule.{0, 0} R)
      (ψ' : FIOrderedModule.Hom (FIOrderedModule.freeModOfFB R k V')
        (FIOrderedModule.freeModOfFB R k W')),
      V'.IsFinitelyGenerated ∧ ∀ n, LinearMap.range (ψ'.app n) = LinearMap.ker (φ'.app n) :=
  FIOrderedModule.exists_finitePresentation_of_isFinitelyPresented hfp hW' φ' hφ'

/-- As an `FI_{3,o}`-module, `H₁(F_•(Γ_3); ℤ)` is NOT finitely presentable. -/
theorem not_isFinitelyPresented_starConfigHomologyModule_three :
    ¬ (starConfigHomologyModule 3 ℤ 1).IsFinitelyPresented := fun hfp ↦
  not_ker_starConfigTruncateGenHom_isFinitelyGenerated_three
    (FIOrderedModule.ker_isFinitelyGenerated_of_isFinitelyPresented hfp
      ((starConfigHomologyModule 3 ℤ 1).toFBModule.truncate_isFinitelyGenerated (starGenDeg 3)
        fun n _ ↦ starConfigHomologyModule_one_finite 3 ℤ n)
      (starConfigTruncateGenHom 3 ℤ) (starConfigTruncateGenHom_surjective le_rfl ℤ))

end PresentationAndThreeLeaves

/-! ### 6. Explicit Betti benchmarks and intended-domain non-vacuity witnesses -/

section Benchmarks

/-- For `3 ≤ k`, `rk H₁(F₁(Γ_k); ℤ) = 0`. -/
theorem starConfigBettiOne_one {k : ℕ} (hk : 3 ≤ k) : starConfigBettiOne k 1 = 0 := by
  have h := starConfigBettiOne_int_eq (n := 1) hk le_rfl
  rw [show 1 + k - 2 = k - 1 by omega, Nat.div_self (Nat.factorial_pos _)] at h
  push_cast at h; omega

@[simp] theorem starConfigBettiOne_three_two : starConfigBettiOne 3 2 = 1 := rfl
@[simp] theorem starConfigBettiOne_three_three : starConfigBettiOne 3 3 = 13 := rfl
@[simp] theorem starConfigBettiOne_four_two : starConfigBettiOne 4 2 = 5 := rfl
@[simp] theorem starConfigBettiOne_four_three : starConfigBettiOne 4 3 = 61 := rfl

/-- Intended-domain non-vacuity: for every `3 ≤ k` and `2 ≤ n`, `H₁(F_n(Γ_k); ℤ)` is nontrivial. -/
theorem nontrivial_starConfigHomologyModule_one_int {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) :
    Nontrivial ((starConfigHomologyModule k ℤ 1).obj n) := by
  have hpos : 0 < starConfigBettiOne k n := by
    have h := starConfigBettiOne_int_eq (k := k) (n := n) hk (by omega)
    have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
    have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
    have hcoeff : 0 ≤ (n : ℤ) * k - 2 * n - k + 1 := by nlinarith
    have hfac : (0 : ℤ) ≤ (((n + k - 2).factorial / (k - 1).factorial : ℕ) : ℤ) := by positivity
    have hge1 : (1 : ℤ) ≤ (starConfigBettiOne k n : ℤ) := by rw [h]; nlinarith
    omega
  obtain ⟨e⟩ := starConfig_singularHomologyOne_linearEquiv hk n
  exact ⟨⟨e.symm 0, e.symm (fun _ ↦ 1), fun heq ↦ zero_ne_one
    (congrArg (fun f : Fin (starConfigBettiOne k n) → ℤ ↦ f ⟨0, hpos⟩) (e.symm.injective heq))⟩⟩

end Benchmarks
end StarGraphConfig

end Papers.arxiv_2401_13821
