module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Vishnupriya, R. Rajkumar, "New matrices
   for spectral hypergraph theory, I", arXiv:2411.07214, https://arxiv.org/abs/2411.07214.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07214.SpectralBounds
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import PaperLib.Combinatorics.SpectralGraph.RatioIndependence
import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import PaperLib.Combinatorics.SpectralGraph.SpectralSDP
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Chromatic, Independence, and Complete-Clique Spectral Bounds

Formalizes Subsections 9.2--9.3 of R. Vishnupriya and R. Rajkumar,
"New matrices for spectral hypergraph theory, I" (`arXiv:2411.07214v1`), over
`MultiHypergraph V E`:

1. **Weak and strong chromatic numbers (Subsection 9.2)**:
   - `IsWeakColoring`, `weakChromaticNumber` ($\chi(H)$), `IsStrongColoring`,
     `strongChromaticNumber` ($\chi_s(H)$), well-definedness, attainment, and
     `weakChromaticNumber_le_strongChromaticNumber` ($\chi(H) \le \chi_s(H)$),
   - Critical-subhypergraph Wilf-type upper bound $\chi(H) \le 1 + \lambda_1(H)$
     (`weakChromaticNumber_le_one_add_unifiedSpectralRadius`),
   - Hoffman--Lovász--interlacing chromatic chain
     $\chi_s(H) \ge \chi(H) \ge \chi(G) \ge 1 + \lambda_1(G)/|\lambda_n(G)| \ge
     1 + \lambda_1(G)/|\lambda_k(H)|$ (`chromaticNumber_hoffman_unified_chain`).
2. **Average unified degree, independence number, and complete-clique number (Subsection 9.3)**:
   - `avgUnifiedDegree` ($\bar{d}(H)$) and Rayleigh lower bound
     `avgUnifiedDegree_le_unifiedSpectralRadius`,
   - `IsIndependentSet`, `indepNumber` ($\alpha(H)$), `posUnifiedEigCount`, `negUnifiedEigCount`,
     `zeroUnifiedEigCount`, and inertia bound `indepNumber_le_min_inertia`,
   - `IsCompleteClique`, `completeCliqueNumber` ($\omega(H)$), complete-clique equivalence
     `exists_isCompleteClique_verts_eq_iff`, and all-ones interlacing bound
     `completeCliqueNumber_le_min`,
   - Non-degenerate non-uniform simple hypergraph example `section9Example` on `Fin 5` jointly
     inhabiting the hypotheses of Section 9 (`section9Example_joint_nonvacuity`).

All results are proved under standard Lean axioms.

## Source correspondence

- `Part1.tex` (`arXiv:2411.07214v1`), Section 9 (`\label{sec9}`,
  lines 952--1052):
  - Subsection 9.2 (`Part1.tex`, lines 952--994): `IsWeakColoring`, `weakChromaticNumber`,
    `IsStrongColoring`, `strongChromaticNumber`, `weakChromaticNumber_le_strongChromaticNumber`,
    `weakChromaticNumber_le_one_add_unifiedSpectralRadius`, `chromaticNumber_hoffman_unified_chain`
  - Subsection 9.3 (`Part1.tex`, lines 1000--1052): `avgUnifiedDegree`,
    `avgUnifiedDegree_le_unifiedSpectralRadius`, `IsIndependentSet`, `indepNumber`,
    `posUnifiedEigCount`, `negUnifiedEigCount`, `zeroUnifiedEigCount`,
    `indepNumber_le_min_inertia`, `IsCompleteClique`, `completeCliqueNumber`,
    `exists_isCompleteClique_verts_eq_iff`, `completeCliqueNumber_le_min`

## Formalization Notes

None for Subsections 9.2--9.3.
-/

public section

open scoped Finset BigOperators Matrix

namespace Papers.arxiv_2411_07214

section PrivateHelpers

private lemma isHermitian_eigenvalues₀_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst hAB
  rfl

private lemma unifiedEigenvalues_eq_eigenvalues₀ {V E : Type*} (H : MultiHypergraph V E)
    [DecidableEq (unifiedIndex H)] (i : Fin (eIndex H)) :
    unifiedEigenvalues H i =
      (isHermitian_unifiedMatrix_real H).eigenvalues₀
        (finCongr (Fintype.card_coe (unifiedIndex H)).symm i) := by
  rw [unifiedEigenvalues_def, Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance]
  rfl

private lemma sum_sum_div_eIndex_le_unifiedSpectralRadius {V E : Type*}
    {H : MultiHypergraph V E} (hV : H.verts.Nonempty) :
    (∑ S : unifiedIndex H, ∑ S' : unifiedIndex H, unifiedMatrix ℝ H S S') / (eIndex H : ℝ) ≤
      unifiedSpectralRadius H hV := by
  classical
  have hk_pos : 0 < eIndex H := eIndex_pos hV
  have hcard : Fintype.card (unifiedIndex H) = eIndex H := by
    rw [Fintype.card_coe, eIndex_def]
  have hnonempty : Nonempty (unifiedIndex H) := Fintype.card_pos_iff.mp (hcard ▸ hk_pos)
  let ones : unifiedIndex H → ℝ := fun _ ↦ 1
  have hsym : (unifiedMatrix ℝ H).IsSymm := isSymm_unifiedMatrix ℝ H
  have hray := SimpleGraph.dotProduct_mulVec_le_eigenvalues₀_zero hsym ones
  have hones_sq : ones ⬝ᵥ ones = (eIndex H : ℝ) := by
    simp [ones, dotProduct, eIndex_def]
  have hones_quad :
      ones ⬝ᵥ (unifiedMatrix ℝ H *ᵥ ones) =
        ∑ S : unifiedIndex H, ∑ S' : unifiedIndex H, unifiedMatrix ℝ H S S' := by
    simp [ones, dotProduct, Matrix.mulVec]
  have heig :
      hsym.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = unifiedSpectralRadius H hV := by
    rw [unifiedSpectralRadius_def, unifiedEigenvalues_eq_eigenvalues₀]
    rfl
  rw [hones_sq, hones_quad, heig] at hray
  exact (div_le_iff₀ (Nat.cast_pos.mpr hk_pos)).mpr hray

private lemma unifiedSpectralRadius_nonneg_of_trace_zero {V E : Type*}
    {H : MultiHypergraph V E} (hV : H.verts.Nonempty)
    (htr : (unifiedMatrix ℝ H).trace = 0) :
    0 ≤ unifiedSpectralRadius H hV := by
  have hk_pos : 0 < eIndex H := eIndex_pos hV
  have : NeZero (eIndex H) := ⟨Nat.ne_of_gt hk_pos⟩
  have hsum : ∑ i : Fin (eIndex H), unifiedEigenvalues H i = 0 := by
    rw [sum_unifiedEigenvalues_eq_trace, htr]
  have hle :
      ∑ i : Fin (eIndex H), unifiedEigenvalues H i ≤
        ∑ _i : Fin (eIndex H), unifiedSpectralRadius H hV := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [unifiedSpectralRadius_def]
    exact unifiedEigenvalues_antitone H (Fin.zero_le i)
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  exact nonneg_of_mul_nonneg_right hle (Nat.cast_pos.mpr hk_pos)

end PrivateHelpers

/-! ### Subsection 9.2: Weak and strong chromatic numbers and spectral chromatic bounds -/

section Subsection9_2

variable {V E : Type*}

/-- A *proper (weak) coloring* of `H` with color type `C` assigns colors to `H.verts` so that
every active hyperedge contains at least two vertices receiving distinct colors
(`Part1.tex`, lines 954--955). -/
def IsWeakColoring (H : MultiHypergraph V E) {C : Type*} (f : H.verts → C) : Prop :=
  ∀ ⦃e⦄, (he : e ∈ H.edges) → ∃ u, ∃ hu : u ∈ H.inc e, ∃ v, ∃ hv : v ∈ H.inc e,
    f ⟨u, H.inc_subset_verts he hu⟩ ≠ f ⟨v, H.inc_subset_verts he hv⟩

/-- Characterization of `IsWeakColoring`. -/
@[simp, grind =]
lemma isWeakColoring_iff {H : MultiHypergraph V E} {C : Type*} {f : H.verts → C} :
    IsWeakColoring H f ↔
      ∀ ⦃e⦄, (he : e ∈ H.edges) → ∃ u, ∃ hu : u ∈ H.inc e, ∃ v, ∃ hv : v ∈ H.inc e,
        f ⟨u, H.inc_subset_verts he hu⟩ ≠ f ⟨v, H.inc_subset_verts he hv⟩ := Iff.rfl

/-- The *weak chromatic number* $\chi(H)$: minimum `c : ℕ` admitting a weak `Fin c`-coloring. -/
@[expose] noncomputable def weakChromaticNumber (H : MultiHypergraph V E) : ℕ :=
  sInf {c : ℕ | ∃ f : H.verts → Fin c, IsWeakColoring H f}

/-- Definitional unfolding of `weakChromaticNumber`. -/
lemma weakChromaticNumber_def (H : MultiHypergraph V E) :
    weakChromaticNumber H = sInf {c : ℕ | ∃ f : H.verts → Fin c, IsWeakColoring H f} := rfl

/-- A *strong vertex coloring* of `H` with color type `C` assigns pairwise distinct colors to the
vertices of every active hyperedge (`Part1.tex`, lines 956--957). -/
def IsStrongColoring (H : MultiHypergraph V E) {C : Type*} (f : H.verts → C) : Prop :=
  ∀ ⦃e⦄, (he : e ∈ H.edges) → ∀ ⦃u⦄, (hu : u ∈ H.inc e) → ∀ ⦃v⦄, (hv : v ∈ H.inc e) →
    u ≠ v → f ⟨u, H.inc_subset_verts he hu⟩ ≠ f ⟨v, H.inc_subset_verts he hv⟩

/-- Characterization of `IsStrongColoring`. -/
@[simp, grind =]
lemma isStrongColoring_iff {H : MultiHypergraph V E} {C : Type*} {f : H.verts → C} :
    IsStrongColoring H f ↔
      ∀ ⦃e⦄, (he : e ∈ H.edges) → ∀ ⦃u⦄, (hu : u ∈ H.inc e) → ∀ ⦃v⦄, (hv : v ∈ H.inc e) →
        u ≠ v → f ⟨u, H.inc_subset_verts he hu⟩ ≠ f ⟨v, H.inc_subset_verts he hv⟩ := Iff.rfl

/-- The *strong chromatic number* $\chi_s(H)$: minimum `c : ℕ` admitting a strong `Fin c`-coloring.
-/
@[expose] noncomputable def strongChromaticNumber (H : MultiHypergraph V E) : ℕ :=
  sInf {c : ℕ | ∃ f : H.verts → Fin c, IsStrongColoring H f}

/-- Definitional unfolding of `strongChromaticNumber`. -/
lemma strongChromaticNumber_def (H : MultiHypergraph V E) :
    strongChromaticNumber H = sInf {c : ℕ | ∃ f : H.verts → Fin c, IsStrongColoring H f} := rfl

/-- In a loopless hypergraph, every strong coloring is a weak coloring. -/
theorem IsStrongColoring.isWeakColoring {H : MultiHypergraph V E} (hH : IsLoopless H)
    {C : Type*} {f : H.verts → C} (hf : IsStrongColoring H f) : IsWeakColoring H f := by
  intro e he
  have h2 : 2 ≤ #(H.inc e) := hH he
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < #(H.inc e))
  exact ⟨u, hu, v, hv, hf he hu hv huv⟩

/-- The set of valid strong color counts is nonempty (witnessed by `#H.verts`). -/
lemma strongColorable_set_nonempty (H : MultiHypergraph V E) :
    {c : ℕ | ∃ f : H.verts → Fin c, IsStrongColoring H f}.Nonempty := by
  let e := (Fintype.equivFin H.verts).trans (finCongr (Fintype.card_coe H.verts))
  refine ⟨#H.verts, e, fun e' he u hu v hv huv hEq ↦ ?_⟩
  exact huv (congrArg Subtype.val (e.injective hEq))

/-- The set of valid weak color counts is nonempty whenever `H` is loopless. -/
lemma weakColorable_set_nonempty {H : MultiHypergraph V E} (hH : IsLoopless H) :
    {c : ℕ | ∃ f : H.verts → Fin c, IsWeakColoring H f}.Nonempty := by
  obtain ⟨c, f, hf⟩ := strongColorable_set_nonempty H
  exact ⟨c, f, hf.isWeakColoring hH⟩

/-- For any loopless hypergraph `H`, `weakChromaticNumber H ≤ strongChromaticNumber H`
(`Part1.tex`, line 958). -/
theorem weakChromaticNumber_le_strongChromaticNumber {H : MultiHypergraph V E} (hH : IsLoopless H) :
    weakChromaticNumber H ≤ strongChromaticNumber H := by
  refine Nat.sInf_le ?_
  obtain ⟨f, hf⟩ := Nat.sInf_mem (strongColorable_set_nonempty H)
  exact ⟨f, hf.isWeakColoring hH⟩

/-- Attainment of `weakChromaticNumber H` when `H` is loopless. -/
theorem exists_isWeakColoring_weakChromaticNumber {H : MultiHypergraph V E} (hH : IsLoopless H) :
    ∃ f : H.verts → Fin (weakChromaticNumber H), IsWeakColoring H f :=
  Nat.sInf_mem (weakColorable_set_nonempty hH)

/-- Lower bound `weakChromaticNumber H ≤ c` from an explicit weak `Fin c`-coloring. -/
theorem weakChromaticNumber_le_of_isWeakColoring {H : MultiHypergraph V E} {c : ℕ}
    {f : H.verts → Fin c} (hf : IsWeakColoring H f) : weakChromaticNumber H ≤ c :=
  Nat.sInf_le ⟨f, hf⟩

/-- Lower bound `c ≤ weakChromaticNumber H` from nonexistence of strictly smaller weak colorings.
-/
theorem le_weakChromaticNumber_of_forall {H : MultiHypergraph V E} (hH : IsLoopless H) {c : ℕ}
    (hc : ∀ c' < c, ¬ ∃ f : H.verts → Fin c', IsWeakColoring H f) :
    c ≤ weakChromaticNumber H := by
  by_contra hlt
  have hlt' : weakChromaticNumber H < c := lt_of_not_ge hlt
  exact hc (weakChromaticNumber H) hlt' (exists_isWeakColoring_weakChromaticNumber hH)

/-- If `H.verts` is nonempty and `H` is loopless, then `1 ≤ weakChromaticNumber H`. -/
theorem one_le_weakChromaticNumber {H : MultiHypergraph V E} (hV : H.verts.Nonempty)
    (hH : IsLoopless H) : 1 ≤ weakChromaticNumber H := by
  obtain ⟨f, _⟩ := exists_isWeakColoring_weakChromaticNumber hH
  obtain ⟨v, hv⟩ := hV
  exact Fin.pos (f ⟨v, hv⟩)

/-- **Theorem 9.6 (`Part1.tex`, lines 959--981)**: if `H` is loopless, has nonempty vertex set, has
no included edges, and every nonempty induced subhypergraph `H.induce S` achieves its minimum
unified degree at some vertex degree, then
`(weakChromaticNumber H : ℝ) ≤ 1 + unifiedSpectralRadius H hV`. -/
theorem weakChromaticNumber_le_one_add_unifiedSpectralRadius {H : MultiHypergraph V E}
    (hV : H.verts.Nonempty) (hloop : IsLoopless H) (hnoinc : HasNoIncludedEdges H)
    (hmin : ∀ S ⊆ H.verts, S.Nonempty →
      ∃ v ∈ (H.induce S).verts, minUnifiedDegree (H.induce S) = (H.induce S).degree v) :
    (weakChromaticNumber H : ℝ) ≤ 1 + unifiedSpectralRadius H hV := by
  classical
  have hlam_nn : 0 ≤ unifiedSpectralRadius H hV :=
    unifiedSpectralRadius_nonneg_of_trace_zero hV (trace_unifiedMatrix_of_isLoopless ℝ hloop)
  set r := weakChromaticNumber H
  have hr1 : 1 ≤ r := one_le_weakChromaticNumber hV hloop
  rcases eq_or_lt_of_le hr1 with hr_eq | hr_ge2
  · rw [← hr_eq]; push_cast; linarith
  · let P : Finset V → Prop := fun S ↦
      S ⊆ H.verts ∧ S.Nonempty ∧ r ≤ weakChromaticNumber (H.induce S)
    have hP_nonempty : ∃ n : ℕ, ∃ S : Finset V, #S = n ∧ P S := by
      refine ⟨#H.verts, H.verts, rfl, Finset.Subset.rfl, hV, ?_⟩
      rw [H.induce_verts_self]
    let n₀ := Nat.find hP_nonempty
    obtain ⟨S, hScard, hSsub, hSne, hrS⟩ := Nat.find_spec hP_nonempty
    let H' := H.induce S
    have hH'_verts : H'.verts = S := by
      ext x
      rw [MultiHypergraph.mem_induce_verts_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hSsub h, h⟩⟩
    have hH'_loop : IsLoopless H' := fun e he ↦ by
      rw [MultiHypergraph.induce_inc_of_mem he]
      exact hloop (MultiHypergraph.mem_induce_edges_iff.mp he).1
    have hH'_crit : ∀ u ∈ H'.verts, weakChromaticNumber (deleteVert H' u) < r := by
      intro u hu
      have huS : u ∈ S := hH'_verts ▸ hu
      let S' := S.erase u
      have hS'sub : S' ⊆ H.verts := (Finset.erase_subset u S).trans hSsub
      have hS'lt : #S' < n₀ := by
        dsimp only [n₀]
        rw [← hScard]
        exact Finset.card_erase_lt_of_mem huS
      have hdel_eq : deleteVert H' u = H.induce S' := by
        rw [deleteVert_def, Subsingleton.elim (Classical.decEq V) inferInstance,
          hH'_verts, MultiHypergraph.induce_induce (Finset.erase_subset u S)]
      rw [hdel_eq]
      by_cases hS'ne : S'.Nonempty
      · by_contra hge
        exact Nat.find_min hP_nonempty hS'lt ⟨S', rfl, hS'sub, hS'ne, not_lt.mp hge⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hS'ne
        have hzero : weakChromaticNumber (H.induce S') ≤ 0 := by
          apply weakChromaticNumber_le_of_isWeakColoring (c := 0)
            (f := fun x ↦ False.elim (by
              have hx : (x : V) ∈ S' := (MultiHypergraph.mem_induce_verts_iff.mp x.2).2
              exact Finset.eq_empty_iff_forall_notMem.mp hS'ne _ hx))
          intro e he
          have heinc := (MultiHypergraph.mem_induce_edges_iff.mp he).2
          have h2 : 2 ≤ #(H.inc e) := hloop (MultiHypergraph.mem_induce_edges_iff.mp he).1
          rw [hS'ne, Finset.subset_empty] at heinc
          rw [heinc, Finset.card_empty] at h2
          omega
        omega
    have hdeg_ge : ∀ v ∈ H'.verts, r - 1 ≤ H'.degree v := by
      intro v hv
      by_contra hlt
      have hdeg_le : H'.degree v ≤ r - 2 := by omega
      have hchi_del : weakChromaticNumber (deleteVert H' v) ≤ r - 1 :=
        Nat.le_sub_one_of_lt (hH'_crit v hv)
      have hdel_loop : IsLoopless (deleteVert H' v) := fun e he ↦ by
        rw [deleteVert_inc_of_mem he]
        rw [deleteVert_edges] at he
        change e ∈ @Finset.filter E (fun e ↦ v ∉ H'.inc e) (Classical.decPred _) H'.edges at he
        rw [Subsingleton.elim (Classical.decPred (fun e : E ↦ v ∉ H'.inc e)) inferInstance] at he
        exact hH'_loop (Finset.mem_filter.mp he).1
      obtain ⟨f_del, hf_del⟩ := exists_isWeakColoring_weakChromaticNumber hdel_loop
      let f_lift : (deleteVert H' v).verts → Fin (r - 1) :=
        fun x ↦ Fin.castLE hchi_del (f_del x)
      have hf_lift : IsWeakColoring (deleteVert H' v) f_lift := by
        intro e he
        obtain ⟨a, ha, b, hb, hab⟩ := hf_del he
        exact ⟨a, ha, b, hb, fun heq ↦ hab (Fin.ext (by simpa [f_lift] using congrArg Fin.val heq))⟩
      have hchoice : ∀ e : (H'.incEdges v),
          ∃ u ∈ (H'.inc e.1).erase v, u ∈ (deleteVert H' v).verts := by
        rintro ⟨e, he⟩
        rcases MultiHypergraph.mem_incEdges_iff.mp he with ⟨heH', _⟩
        have h2 : 2 ≤ #(H'.inc e) := hH'_loop heH'
        have herase_ne : ((H'.inc e).erase v).Nonempty := by
          rw [← Finset.card_pos]
          have hsub : #(H'.inc e) - 1 ≤ #((H'.inc e).erase v) := Finset.pred_card_le_card_erase
          omega
        obtain ⟨u, hu⟩ := herase_ne
        have huv : u ≠ v := (Finset.mem_erase.mp hu).1
        have hu_inc : u ∈ H'.inc e := (Finset.mem_erase.mp hu).2
        have hu_del : u ∈ (deleteVert H' v).verts := by
          rw [deleteVert_verts, Subsingleton.elim (Classical.decEq V) inferInstance]
          exact Finset.mem_erase.mpr ⟨huv, H'.inc_subset_verts heH' hu_inc⟩
        exact ⟨u, hu, hu_del⟩
      let forbidden : Finset (Fin (r - 1)) :=
        (H'.incEdges v).attach.image fun e ↦
          f_lift ⟨Classical.choose (hchoice e), (Classical.choose_spec (hchoice e)).2⟩
      have hcard_forb : #forbidden < #(Finset.univ : Finset (Fin (r - 1))) := by
        calc
          #forbidden ≤ #(H'.incEdges v).attach := Finset.card_image_le
          _ = H'.degree v := by rw [Finset.card_attach, MultiHypergraph.degree_def]
          _ < r - 1 := by omega
          _ = #(Finset.univ : Finset (Fin (r - 1))) := by rw [Finset.card_univ, Fintype.card_fin]
      have hdiff_ne : ((Finset.univ : Finset (Fin (r - 1))) \ forbidden).Nonempty :=
        Finset.sdiff_nonempty.mpr fun hsub ↦
          (Finset.card_le_card hsub).not_gt hcard_forb
      obtain ⟨c₀, hc₀⟩ := hdiff_ne
      have hc₀_not : c₀ ∉ forbidden := (Finset.mem_sdiff.mp hc₀).2
      let f_ext : H'.verts → Fin (r - 1) := fun x ↦
        if hx : x.1 = v then c₀
        else f_lift ⟨x.1, by
          rw [deleteVert_verts, Subsingleton.elim (Classical.decEq V) inferInstance]
          exact Finset.mem_erase.mpr ⟨hx, x.2⟩⟩
      have hf_ext : IsWeakColoring H' f_ext := by
        intro e he
        by_cases hve : v ∈ H'.inc e
        · have he_inc : e ∈ H'.incEdges v := MultiHypergraph.mem_incEdges_iff.mpr ⟨he, hve⟩
          let e_att : (H'.incEdges v) := ⟨e, he_inc⟩
          let u := Classical.choose (hchoice e_att)
          have hu_spec := Classical.choose_spec (hchoice e_att)
          have huv : u ≠ v := (Finset.mem_erase.mp hu_spec.1).1
          have hu_inc : u ∈ H'.inc e := (Finset.mem_erase.mp hu_spec.1).2
          refine ⟨u, hu_inc, v, hve, ?_⟩
          have hf_u : f_ext ⟨u, H'.inc_subset_verts he hu_inc⟩ = f_lift ⟨u, hu_spec.2⟩ := by
            simp only [f_ext, dite_eq_right huv]
          have hf_v : f_ext ⟨v, H'.inc_subset_verts he hve⟩ = c₀ := by
            simp only [f_ext, ↓reduceDIte]
          rw [hf_u, hf_v]
          intro hEq
          apply hc₀_not
          rw [← hEq]
          exact Finset.mem_image_of_mem _ (Finset.mem_attach _ e_att)
        · have he_del : e ∈ (deleteVert H' v).edges := by
            rw [deleteVert_edges]
            rw [Subsingleton.elim (Classical.decPred (fun e : E ↦ v ∉ H'.inc e)) inferInstance]
            exact Finset.mem_filter.mpr ⟨he, hve⟩
          obtain ⟨a, ha_del, b, hb_del, hab⟩ := hf_lift he_del
          rw [deleteVert_inc_of_mem he_del] at ha_del hb_del
          have hav : a ≠ v := fun h ↦ hve (h ▸ ha_del)
          have hbv : b ≠ v := fun h ↦ hve (h ▸ hb_del)
          refine ⟨a, ha_del, b, hb_del, ?_⟩
          have hfa : f_ext ⟨a, H'.inc_subset_verts he ha_del⟩ =
              f_lift ⟨a, H'.inc_subset_verts he ha_del |> fun ha' ↦
                by rw [deleteVert_verts, Subsingleton.elim (Classical.decEq V) inferInstance];
                   exact Finset.mem_erase.mpr ⟨hav, ha'⟩⟩ := by
            simp only [f_ext, dite_eq_right hav]
          have hfb : f_ext ⟨b, H'.inc_subset_verts he hb_del⟩ =
              f_lift ⟨b, H'.inc_subset_verts he hb_del |> fun hb' ↦
                by rw [deleteVert_verts, Subsingleton.elim (Classical.decEq V) inferInstance];
                   exact Finset.mem_erase.mpr ⟨hbv, hb'⟩⟩ := by
            simp only [f_ext, dite_eq_right hbv]
          rw [hfa, hfb]
          exact hab
      have hchi_le : weakChromaticNumber H' ≤ r - 1 :=
        weakChromaticNumber_le_of_isWeakColoring hf_ext
      have hr_le_H' : r ≤ weakChromaticNumber H' := hrS
      omega
    obtain ⟨v, hv, hmin_eq⟩ := hmin S hSsub hSne
    change minUnifiedDegree H' = H'.degree v at hmin_eq
    have hr_sub_le : r - 1 ≤ minUnifiedDegree H' := by
      rw [hmin_eq]
      exact hdeg_ge v hv
    have hH'_ne : H'.verts.Nonempty := hH'_verts ▸ hSne
    have hH'_noinc : HasNoIncludedEdges H' := by
      intro ⟨e, he, e', he', hsub⟩
      have heH := (MultiHypergraph.mem_induce_edges_iff.mp he).1
      have he'H := (MultiHypergraph.mem_induce_edges_iff.mp he').1
      rw [MultiHypergraph.induce_inc_of_mem he, MultiHypergraph.induce_inc_of_mem he'] at hsub
      exact hnoinc ⟨e, heH, e', he'H, hsub⟩
    have h_part0 : includedEdgeCount H' = 0 :=
      includedEdgeCount_eq_zero_of_hasNoIncludedEdges hH'_noinc
    have h93 := minUnifiedDegree_sub_div_le_unifiedSpectralRadius hH'_ne hH'_loop.hasNonemptyEdges
    rw [h_part0, Nat.cast_zero, zero_div, sub_zero] at h93
    have h_inter := unifiedEigenvalues_induce_interlace H S ⟨0, eIndex_pos hH'_ne⟩
    have hrad_le : unifiedSpectralRadius H' hH'_ne ≤ unifiedSpectralRadius H hV := by
      rw [unifiedSpectralRadius_def, unifiedSpectralRadius_def]
      exact h_inter.2
    have hr_real : (r : ℝ) - 1 ≤ (minUnifiedDegree H' : ℝ) := by
      have h := Nat.cast_le (α := ℝ).mpr hr_sub_le
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at h
    linarith

/-- **Theorem 9.7 (`Part1.tex`, lines 988--994)**: for a simple hypergraph `H` with nonempty vertex
set `hV : H.verts.Nonempty`, having at least one hyperedge of cardinality `2`, with `G =
spanningTwoGraph H`, `n = #H.verts`, and `k = eIndex H`:
1. `unifiedEigenvalues H ⟨k - 1, _⟩ < 0`,
2. `G.adjEigenvalues ⟨n - 1, _⟩ < 0`,
3. `weakChromaticNumber H ≤ strongChromaticNumber H`,
4. `G.chromaticNumber.toNat ≤ weakChromaticNumber H` and
   `(G.chromaticNumber : ℕ∞) ≤ weakChromaticNumber H`,
5. `1 + G.adjEigenvalues ⟨0, _⟩ / |G.adjEigenvalues ⟨n - 1, _⟩| ≤ (G.chromaticNumber.toNat : ℝ)`,
6. `1 + G.adjEigenvalues ⟨0, _⟩ / |unifiedEigenvalues H ⟨k - 1, _⟩| ≤
   1 + G.adjEigenvalues ⟨0, _⟩ / |G.adjEigenvalues ⟨n - 1, _⟩|`. -/
theorem chromaticNumber_hoffman_unified_chain {H : MultiHypergraph V E} (hH : IsSimple H)
    (hV : H.verts.Nonempty) (h2 : ∃ e ∈ H.edges, #(H.inc e) = 2)
    [DecidableEq H.verts] [DecidableRel (spanningTwoGraph H).Adj] :
    let _ : Nonempty H.verts := ⟨⟨hV.choose, hV.choose_spec⟩⟩
    let G := spanningTwoGraph H
    let n := Fintype.card H.verts
    let k := eIndex H
    unifiedEigenvalues H ⟨k - 1, Nat.sub_lt (eIndex_pos hV) Nat.one_pos⟩ < 0 ∧
      G.adjEigenvalues ⟨n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ < 0 ∧
      weakChromaticNumber H ≤ strongChromaticNumber H ∧
      (G.chromaticNumber.toNat ≤ weakChromaticNumber H ∧
        G.chromaticNumber ≤ (weakChromaticNumber H : ℕ∞)) ∧
      1 + G.adjEigenvalues ⟨0, Fintype.card_pos⟩ /
          |G.adjEigenvalues ⟨n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩| ≤
        (G.chromaticNumber.toNat : ℝ) ∧
      1 + G.adjEigenvalues ⟨0, Fintype.card_pos⟩ /
          |unifiedEigenvalues H ⟨k - 1, Nat.sub_lt (eIndex_pos hV) Nat.one_pos⟩| ≤
        1 + G.adjEigenvalues ⟨0, Fintype.card_pos⟩ /
          |G.adjEigenvalues ⟨n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩| := by
  classical
  have hnonV : Nonempty H.verts := ⟨⟨hV.choose, hV.choose_spec⟩⟩
  dsimp only
  set G := spanningTwoGraph H
  set n := Fintype.card H.verts
  set k := eIndex H
  have hn_card : Fintype.card H.verts = n := rfl
  have hk_pos : 0 < k := eIndex_pos hV
  have hn_pos : 0 < n := Fintype.card_pos
  obtain ⟨e₂, he₂, hc₂⟩ := h2
  obtain ⟨u, v, huv, hinc₂⟩ := Finset.card_eq_two.mp hc₂
  have hu_verts : u ∈ H.verts := H.inc_subset_verts he₂ (hinc₂ ▸ Finset.mem_insert_self u {v})
  have hv_verts : v ∈ H.verts :=
    H.inc_subset_verts he₂ (hinc₂ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  have hadj_uv : G.Adj ⟨u, hu_verts⟩ ⟨v, hv_verts⟩ := by
    rw [spanningTwoGraph_adj_iff, Subsingleton.elim (Classical.decEq V) inferInstance]
    refine ⟨fun h ↦ huv (congrArg Subtype.val h), ?_⟩
    apply Nat.succ_le_of_lt
    rw [← mem_distinctEdges_iff_edgeMult_pos, mem_distinctEdges_iff]
    exact ⟨e₂, he₂, hinc₂⟩
  have hG_mat_ne0 : G.adjMatrix ℝ ≠ 0 := fun h0 ↦ by
    have := congrFun (congrFun h0 ⟨u, hu_verts⟩) ⟨v, hv_verts⟩
    simp [SimpleGraph.adjMatrix_apply, hadj_uv] at this
  have hG_last_lt :
      G.adjEigenvalues ⟨Fintype.card H.verts - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ < 0 := by
    rw [SimpleGraph.adjEigenvalues_def]
    exact SimpleGraph.eigenvalues₀_last_lt_zero_of_trace_eq_zero G.isSymm_adjMatrix
      (G.trace_adjMatrix ℝ) hG_mat_ne0
  have hsub_mat :
      G.adjMatrix ℝ = (unifiedMatrix ℝ H).submatrix (singletonEmb H) (singletonEmb H) :=
    adjMatrix_spanningTwoGraph_eq_submatrix_of_isSimple hH
  have hG_ge_U :
      unifiedEigenvalues H ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ ≤
        G.adjEigenvalues ⟨Fintype.card H.verts - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
    have hle_card : Fintype.card H.verts ≤ Fintype.card (unifiedIndex H) :=
      Fintype.card_le_of_embedding (singletonEmb H)
    have hcard_k : Fintype.card (unifiedIndex H) = k := Fintype.card_coe (unifiedIndex H)
    let j : Fin (Fintype.card H.verts) :=
      ⟨Fintype.card H.verts - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have hinter := (isHermitian_unifiedMatrix_real H).eigenvalues₀_le_eigenvalues₀_submatrix
      (singletonEmb H) j
    rw [← isHermitian_eigenvalues₀_congr hsub_mat G.isHermitian_adjMatrix_real
      ((isHermitian_unifiedMatrix_real H).submatrix (singletonEmb H))] at hinter
    rw [unifiedEigenvalues_eq_eigenvalues₀, SimpleGraph.adjEigenvalues_def]
    change (isHermitian_unifiedMatrix_real H).eigenvalues₀
        (finCongr hcard_k.symm ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩) ≤
      G.isHermitian_adjMatrix_real.eigenvalues₀ j
    have hidxU :
        finCongr hcard_k.symm ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ =
          Fin.cast (Nat.add_sub_of_le hle_card)
            (j.addNat (Fintype.card (unifiedIndex H) - Fintype.card H.verts)) := by
      ext
      simp only [finCongr_apply, Fin.val_cast, Fin.val_addNat, j, hcard_k, hn_card]
      have hle : n ≤ k := (Fintype.card_coe H.verts).trans_le (card_verts_le_eIndex H)
      omega
    rwa [hidxU]
  have hU_last_lt : unifiedEigenvalues H ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ < 0 :=
    lt_of_le_of_lt hG_ge_U hG_last_lt
  have hchi_weak_strong : weakChromaticNumber H ≤ strongChromaticNumber H :=
    weakChromaticNumber_le_strongChromaticNumber hH.1
  have hchi_G_le_weak :
      G.chromaticNumber ≤ (weakChromaticNumber H : ℕ∞) := by
    rw [SimpleGraph.chromaticNumber_le_iff_colorable]
    obtain ⟨f, hf⟩ := exists_isWeakColoring_weakChromaticNumber hH.1
    refine ⟨SimpleGraph.Coloring.mk f ?_⟩
    intro a b hab
    rw [spanningTwoGraph_adj_iff, Subsingleton.elim (Classical.decEq V) inferInstance] at hab
    have hpos : 0 < edgeMult H {a.1, b.1} := by omega
    obtain ⟨e, he, hinc⟩ := mem_distinctEdges_iff.mp (mem_distinctEdges_iff_edgeMult_pos.mpr hpos)
    obtain ⟨x, hx, y, hy, hxy⟩ := hf he
    rw [hinc, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hxy
    · exact hxy.symm
    · exact (hxy rfl).elim
  have hchi_toNat : G.chromaticNumber.toNat ≤ weakChromaticNumber H := by
    have htop : G.chromaticNumber ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hchi_G_le_weak
    rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat htop]
    exact hchi_G_le_weak
  have hhoff :
      1 + G.adjEigenvalues ⟨0, Fintype.card_pos⟩ /
          |G.adjEigenvalues ⟨Fintype.card H.verts - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩| ≤
        (G.chromaticNumber.toNat : ℝ) := by
    have hA_mem := G.adjMatrix_mem_weightedAdjSet
    have h1 := SimpleGraph.one_add_maxEig_div_neg_minEig_le_lovaszTheta_compl hA_mem hG_mat_ne0
    have h2 : Gᶜ.lovaszTheta ≤ (G.orthogonalRank : ℝ) := G.lovaszTheta_compl_le_orthogonalRank
    have h3 : (G.orthogonalRank : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) :=
      Nat.cast_le.mpr G.orthogonalRank_le_chromaticNumber
    have htop0 :
        (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
          G.adjEigenvalues ⟨0, Fintype.card_pos⟩ := by
      rw [SimpleGraph.adjEigenvalues_def]
    have hbot0 :
        -(G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
            ⟨Fintype.card H.verts - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
          |G.adjEigenvalues
            ⟨Fintype.card H.verts - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩| := by
      rw [abs_of_neg hG_last_lt, SimpleGraph.adjEigenvalues_def]
    rw [htop0, hbot0] at h1
    exact h1.trans (h2.trans h3)
  have hchain_last :
      1 + G.adjEigenvalues ⟨0, Fintype.card_pos⟩ /
          |unifiedEigenvalues H ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩| ≤
        1 + G.adjEigenvalues ⟨0, Fintype.card_pos⟩ /
          |G.adjEigenvalues
            ⟨Fintype.card H.verts - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩| := by
    have hG0_nn : 0 ≤ G.adjEigenvalues ⟨0, Fintype.card_pos⟩ := by
      rw [← G.adjSpectralRadius_eq_adjEigenvalues_zero]
      exact G.adjSpectralRadius_nonneg
    have habs_le :
        |G.adjEigenvalues ⟨Fintype.card H.verts - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩| ≤
          |unifiedEigenvalues H ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩| := by
      rw [abs_of_neg hG_last_lt, abs_of_neg hU_last_lt]
      linarith
    have hG_abs_pos :
        0 < |G.adjEigenvalues
          ⟨Fintype.card H.verts - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩| :=
      abs_pos.mpr hG_last_lt.ne
    have hdiv := div_le_div_of_nonneg_left hG0_nn hG_abs_pos habs_le
    linarith
  exact ⟨hU_last_lt, by convert hG_last_lt, hchi_weak_strong, ⟨hchi_toNat, hchi_G_le_weak⟩,
    by convert hhoff, by convert hchain_last⟩

end Subsection9_2

/-! ### Subsection 9.3: Average unified degree, independence number, and complete-clique number -/

section Subsection9_3

variable {V E : Type*}

/-- The *average unified degree* (mean unified degree) $\bar{d}(H)$ of a multi-hypergraph `H`:
`(∑ S ∈ unifiedIndex H, (unifiedDegree H S : ℝ)) / eIndex H` (`Part1.tex`, lines 1002--1004). -/
@[expose] noncomputable def avgUnifiedDegree (H : MultiHypergraph V E) : ℝ :=
  (∑ S ∈ unifiedIndex H, (unifiedDegree H S : ℝ)) / (eIndex H : ℝ)

/-- Definitional unfolding of `avgUnifiedDegree`. -/
lemma avgUnifiedDegree_def (H : MultiHypergraph V E) :
    avgUnifiedDegree H = (∑ S ∈ unifiedIndex H, (unifiedDegree H S : ℝ)) / (eIndex H : ℝ) := rfl

/-- **Theorem 9.8 (`Part1.tex`, lines 1005--1020)**: for any hypergraph `H` with nonempty vertex
set, nonempty edges, and no included edges, `avgUnifiedDegree H ≤ unifiedSpectralRadius H hV`. -/
theorem avgUnifiedDegree_le_unifiedSpectralRadius {H : MultiHypergraph V E}
    (hV : H.verts.Nonempty) (hH : HasNonemptyEdges H) (hnoinc : HasNoIncludedEdges H) :
    avgUnifiedDegree H ≤ unifiedSpectralRadius H hV := by
  have h1 :
      avgUnifiedDegree H =
        (∑ S : unifiedIndex H, ∑ S' : unifiedIndex H, unifiedMatrix ℝ H S S') /
          (eIndex H : ℝ) := by
    rw [avgUnifiedDegree_def]
    congr 1
    have h := sum_sum_unifiedMatrix_eq_sum_unifiedDegree hH
    rw [includedEdgeCount_eq_zero_of_hasNoIncludedEdges hnoinc, Nat.cast_zero, add_zero] at h
    exact h.symm
  rw [h1]
  exact sum_sum_div_eIndex_le_unifiedSpectralRadius hV

/-- An *independent set* of `H` is a vertex subset `S ⊆ H.verts` containing no active hyperedge of
`H` (`Part1.tex`, line 1021). -/
def IsIndependentSet (H : MultiHypergraph V E) (S : Finset V) : Prop :=
  S ⊆ H.verts ∧ ∀ ⦃e⦄, e ∈ H.edges → ¬ H.inc e ⊆ S

/-- Characterization of `IsIndependentSet`. -/
@[simp, grind =]
lemma isIndependentSet_iff {H : MultiHypergraph V E} {S : Finset V} :
    IsIndependentSet H S ↔ S ⊆ H.verts ∧ ∀ ⦃e⦄, e ∈ H.edges → ¬ H.inc e ⊆ S := Iff.rfl

/-- The *independence number* $\alpha(H)$ of `H`: maximum cardinality `#S` of an independent set
`S ⊆ H.verts` (`Part1.tex`, line 1022). -/
@[expose] noncomputable def indepNumber (H : MultiHypergraph V E) : ℕ :=
  (@Finset.filter (Finset V) (IsIndependentSet H) (Classical.decPred _) H.verts.powerset).sup
    Finset.card

/-- Definitional unfolding of `indepNumber`. -/
lemma indepNumber_def (H : MultiHypergraph V E) :
    indepNumber H =
      (@Finset.filter (Finset V) (IsIndependentSet H) (Classical.decPred _)
        H.verts.powerset).sup Finset.card := rfl

/-- Every independent set of `H` has cardinality at most `indepNumber H`. -/
lemma card_le_indepNumber {H : MultiHypergraph V E} {S : Finset V}
    (hS : IsIndependentSet H S) : #S ≤ indepNumber H := by
  classical
  rw [indepNumber_def, Subsingleton.elim (Classical.decPred (IsIndependentSet H)) inferInstance]
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS.1, hS⟩)

/-- When `H` has nonempty edges, `indepNumber H` is attained by some independent set `S`. -/
theorem exists_isIndependentSet_card_eq_indepNumber {H : MultiHypergraph V E}
    (hH : HasNonemptyEdges H) :
    ∃ S : Finset V, IsIndependentSet H S ∧ #S = indepNumber H := by
  classical
  have hempty : IsIndependentSet H ∅ := by
    refine ⟨Finset.empty_subset _, fun e he hsub ↦ ?_⟩
    exact (hH he).ne_empty (Finset.subset_empty.mp hsub)
  have hne :
      (H.verts.powerset.filter (IsIndependentSet H)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, hempty⟩⟩
  obtain ⟨S, hSmem, hmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  refine ⟨S, (Finset.mem_filter.mp hSmem).2, ?_⟩
  rw [indepNumber_def, Subsingleton.elim (Classical.decPred (IsIndependentSet H)) inferInstance,
    hmax]

/-- Number of strictly positive unified eigenvalues of `H`, counted with multiplicity. -/
@[expose] noncomputable def posUnifiedEigCount (H : MultiHypergraph V E) : ℕ :=
  #(@Finset.filter (Fin (eIndex H)) (fun i ↦ 0 < unifiedEigenvalues H i) (Classical.decPred _)
    Finset.univ)

/-- Definitional unfolding of `posUnifiedEigCount`. -/
lemma posUnifiedEigCount_def (H : MultiHypergraph V E) :
    posUnifiedEigCount H =
      #(@Finset.filter (Fin (eIndex H)) (fun i ↦ 0 < unifiedEigenvalues H i) (Classical.decPred _)
        Finset.univ) := rfl

/-- Number of strictly negative unified eigenvalues of `H`, counted with multiplicity. -/
@[expose] noncomputable def negUnifiedEigCount (H : MultiHypergraph V E) : ℕ :=
  #(@Finset.filter (Fin (eIndex H)) (fun i ↦ unifiedEigenvalues H i < 0) (Classical.decPred _)
    Finset.univ)

/-- Definitional unfolding of `negUnifiedEigCount`. -/
lemma negUnifiedEigCount_def (H : MultiHypergraph V E) :
    negUnifiedEigCount H =
      #(@Finset.filter (Fin (eIndex H)) (fun i ↦ unifiedEigenvalues H i < 0) (Classical.decPred _)
        Finset.univ) := rfl

/-- Number of zero unified eigenvalues of `H`, counted with multiplicity. -/
@[expose] noncomputable def zeroUnifiedEigCount (H : MultiHypergraph V E) : ℕ :=
  #(@Finset.filter (Fin (eIndex H)) (fun i ↦ unifiedEigenvalues H i = 0) (Classical.decPred _)
    Finset.univ)

/-- Definitional unfolding of `zeroUnifiedEigCount`. -/
lemma zeroUnifiedEigCount_def (H : MultiHypergraph V E) :
    zeroUnifiedEigCount H =
      #(@Finset.filter (Fin (eIndex H)) (fun i ↦ unifiedEigenvalues H i = 0) (Classical.decPred _)
        Finset.univ) := rfl

/-- Partition identity `n⁻ + n⁰ + n⁺ = eIndex H`. -/
lemma neg_add_zero_add_pos_unifiedEigCount (H : MultiHypergraph V E) :
    negUnifiedEigCount H + zeroUnifiedEigCount H + posUnifiedEigCount H = eIndex H := by
  classical
  rw [negUnifiedEigCount, zeroUnifiedEigCount, posUnifiedEigCount,
    Subsingleton.elim (Classical.decPred (fun i : Fin (eIndex H) ↦ unifiedEigenvalues H i < 0))
      inferInstance,
    Subsingleton.elim (Classical.decPred (fun i : Fin (eIndex H) ↦ unifiedEigenvalues H i = 0))
      inferInstance,
    Subsingleton.elim (Classical.decPred (fun i : Fin (eIndex H) ↦ 0 < unifiedEigenvalues H i))
      inferInstance]
  have hdisj₁ :
      Disjoint (Finset.univ.filter fun i : Fin (eIndex H) ↦ unifiedEigenvalues H i < 0)
        (Finset.univ.filter fun i : Fin (eIndex H) ↦ unifiedEigenvalues H i = 0) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    linarith
  have hdisj₂ :
      Disjoint ((Finset.univ.filter fun i : Fin (eIndex H) ↦ unifiedEigenvalues H i < 0) ∪
          (Finset.univ.filter fun i : Fin (eIndex H) ↦ unifiedEigenvalues H i = 0))
        (Finset.univ.filter fun i : Fin (eIndex H) ↦ 0 < unifiedEigenvalues H i) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    rcases Finset.mem_union.mp h1 with hlt | heq
    · have := (Finset.mem_filter.mp hlt).2
      have := (Finset.mem_filter.mp h2).2
      linarith
    · have := (Finset.mem_filter.mp heq).2
      have := (Finset.mem_filter.mp h2).2
      linarith
  have hunion :
      (Finset.univ.filter fun i : Fin (eIndex H) ↦ unifiedEigenvalues H i < 0) ∪
        (Finset.univ.filter fun i : Fin (eIndex H) ↦ unifiedEigenvalues H i = 0) ∪
        (Finset.univ.filter fun i : Fin (eIndex H) ↦ 0 < unifiedEigenvalues H i) =
      Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy (unifiedEigenvalues H i) 0 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  rw [← Finset.card_union_of_disjoint hdisj₁, ← Finset.card_union_of_disjoint hdisj₂, hunion,
    Finset.card_univ, Fintype.card_fin]

/-- **Theorem 9.9 (`Part1.tex`, lines 1023--1028)**: for a simple hypergraph `H` with
`eIndex H = k`, `indepNumber H ≤ min (k - posUnifiedEigCount H) (k - negUnifiedEigCount H)`. -/
theorem indepNumber_le_min_inertia {H : MultiHypergraph V E} (hH : IsSimple H) :
    indepNumber H ≤
      min (eIndex H - posUnifiedEigCount H) (eIndex H - negUnifiedEigCount H) := by
  classical
  obtain ⟨S, hS_ind, hS_card⟩ := exists_isIndependentSet_card_eq_indepNumber hH.1.hasNonemptyEdges
  let T : Finset (unifiedIndex H) :=
    S.attach.image fun v ↦ singletonIndex H v.1 (hS_ind.1 v.2)
  have hT_card : #T = #S := by
    rw [← S.card_attach]
    refine Finset.card_image_of_injective _ fun v₁ v₂ h ↦ ?_
    have heq : ({v₁.1} : Finset V) = {v₂.1} := congrArg (fun z : unifiedIndex H ↦ z.1) h
    exact Subtype.ext (Finset.singleton_injective heq)
  have hT_ind : (assocGraph H).IsIndepSet (T : Set (unifiedIndex H)) := by
    intro x hx y hy _ hadj
    rw [Finset.mem_coe, Finset.mem_image] at hx hy
    rcases hx with ⟨u, _, rfl⟩
    rcases hy with ⟨v, _, rfl⟩
    rw [assocGraph_adj_iff, partAdj_iff, Subsingleton.elim (Classical.decEq V) inferInstance]
      at hadj
    rcases hadj with ⟨_, _, _, hm⟩
    have hpos : 0 < edgeMult H ((singletonIndex H u.1 (hS_ind.1 u.2)).1 ∪
        (singletonIndex H v.1 (hS_ind.1 v.2)).1) := hm
    obtain ⟨e, he, hinc⟩ := mem_distinctEdges_iff.mp (mem_distinctEdges_iff_edgeMult_pos.mpr hpos)
    apply hS_ind.2 he
    intro w hw
    rw [hinc] at hw
    rw [Finset.mem_union, coe_singletonIndex, coe_singletonIndex, Finset.mem_singleton,
      Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact u.2
    · exact v.2
  have hT_le_indep : #T ≤ (assocGraph H).indepNum := hT_ind.card_le_indepNum
  have hindep_bound : (assocGraph H).indepNum ≤ (assocGraph H).adjInertiaBound :=
    (assocGraph H).indepNum_le_adjInertiaBound
  have hG_mat : (assocGraph H).adjMatrix ℝ = unifiedMatrix ℝ H :=
    adjMatrix_assocGraph_eq_unifiedMatrix ℝ hH
  have hA := (isHermitian_unifiedMatrix_real H)
  let _ := Classical.decEq (unifiedIndex H)
  have heig_nonneg :
      #{i : unifiedIndex H | 0 ≤ hA.eigenvalues i} = eIndex H - negUnifiedEigCount H := by
    have hcard_k : Fintype.card (unifiedIndex H) = eIndex H := Fintype.card_coe (unifiedIndex H)
    have h1 :
        #{i : unifiedIndex H | 0 ≤ hA.eigenvalues i} =
          #{j : Fin (eIndex H) | 0 ≤ unifiedEigenvalues H j} := by
      rw [Finset.card_filter, Finset.card_filter]
      let e : Fin (eIndex H) ≃ unifiedIndex H :=
        (finCongr hcard_k.symm).trans
          (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (unifiedIndex H))))
      refine (Fintype.sum_equiv e _ _ fun j ↦ ?_).symm
      rw [unifiedEigenvalues_eq_eigenvalues₀]
      have hval : hA.eigenvalues (e j) =
          (isHermitian_unifiedMatrix_real H).eigenvalues₀ (finCongr hcard_k.symm j) := by
        simp [e, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]
      rw [hval]
      rfl
    rw [h1]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (eIndex H))))
      (p := fun j ↦ 0 ≤ unifiedEigenvalues H j)
    rw [Finset.card_univ, Fintype.card_fin] at hsplit
    have hneg_eq :
        #{j : Fin (eIndex H) | ¬ 0 ≤ unifiedEigenvalues H j} = negUnifiedEigCount H := by
      rw [negUnifiedEigCount,
        Subsingleton.elim (Classical.decPred (fun i : Fin (eIndex H) ↦ unifiedEigenvalues H i < 0))
          inferInstance]
      congr 1
      ext j
      simp [not_le]
    omega
  have heig_nonpos :
      #{i : unifiedIndex H | hA.eigenvalues i ≤ 0} = eIndex H - posUnifiedEigCount H := by
    have hcard_k : Fintype.card (unifiedIndex H) = eIndex H := Fintype.card_coe (unifiedIndex H)
    have h1 :
        #{i : unifiedIndex H | hA.eigenvalues i ≤ 0} =
          #{j : Fin (eIndex H) | unifiedEigenvalues H j ≤ 0} := by
      rw [Finset.card_filter, Finset.card_filter]
      let e : Fin (eIndex H) ≃ unifiedIndex H :=
        (finCongr hcard_k.symm).trans
          (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (unifiedIndex H))))
      refine (Fintype.sum_equiv e _ _ fun j ↦ ?_).symm
      rw [unifiedEigenvalues_eq_eigenvalues₀]
      have hval : hA.eigenvalues (e j) =
          (isHermitian_unifiedMatrix_real H).eigenvalues₀ (finCongr hcard_k.symm j) := by
        simp [e, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]
      rw [hval]
      rfl
    rw [h1]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (eIndex H))))
      (p := fun j ↦ unifiedEigenvalues H j ≤ 0)
    rw [Finset.card_univ, Fintype.card_fin] at hsplit
    have hpos_eq :
        #{j : Fin (eIndex H) | ¬ unifiedEigenvalues H j ≤ 0} = posUnifiedEigCount H := by
      rw [posUnifiedEigCount,
        Subsingleton.elim (Classical.decPred (fun i : Fin (eIndex H) ↦ 0 < unifiedEigenvalues H i))
          inferInstance]
      congr 1
      ext j
      simp [not_le]
    omega
  have hadj_inertia :
      (assocGraph H).adjInertiaBound =
        min (eIndex H - posUnifiedEigCount H) (eIndex H - negUnifiedEigCount H) := by
    rw [(assocGraph H).adjInertiaBound_def]
    have hcongr :
        ((assocGraph H).isSymm_adjMatrix (α := ℝ)).isHermitian.minInertiaCount =
          hA.minInertiaCount :=
      Matrix.IsHermitian.minInertiaCount_congr hG_mat _ hA
    rw [hcongr, Matrix.IsHermitian.minInertiaCount_def, heig_nonneg, heig_nonpos, min_comm]
  omega

/-- A *complete-clique* in `H` is a nonempty complete subhypergraph `H'` of `H`
(`Part1.tex`, line 1030; cf. Section 2, line 70). -/
def IsCompleteClique (H H' : MultiHypergraph V E) : Prop :=
  H'.IsSubhypergraph H ∧ H'.verts.Nonempty ∧ IsCompleteHypergraph H'

/-- Characterization of `IsCompleteClique`. -/
@[simp, grind =]
lemma isCompleteClique_iff {H H' : MultiHypergraph V E} :
    IsCompleteClique H H' ↔ H'.IsSubhypergraph H ∧ H'.verts.Nonempty ∧ IsCompleteHypergraph H' :=
  Iff.rfl

/-- The *complete-clique number* $\omega(H)$: maximum cardinality `#S` of a nonempty vertex subset
`S ⊆ H.verts` such that `nonemptySubsets S ⊆ distinctEdges H`, or `0` if none exist
(`Part1.tex`, lines 1030--1031). -/
@[expose] noncomputable def completeCliqueNumber (H : MultiHypergraph V E) : ℕ :=
  (@Finset.filter (Finset V) (fun S ↦ S.Nonempty ∧ nonemptySubsets S ⊆ distinctEdges H)
    (Classical.decPred _) H.verts.powerset).sup Finset.card

/-- Definitional unfolding of `completeCliqueNumber`. -/
lemma completeCliqueNumber_def (H : MultiHypergraph V E) :
    completeCliqueNumber H =
      (@Finset.filter (Finset V) (fun S ↦ S.Nonempty ∧ nonemptySubsets S ⊆ distinctEdges H)
        (Classical.decPred _) H.verts.powerset).sup Finset.card := rfl

/-- When `H` has no multiple edges, a nonempty subset `S ⊆ H.verts` satisfies
`nonemptySubsets S ⊆ distinctEdges H` if and only if there exists a complete-clique subhypergraph
`H'` of `H` with `H'.verts = S`. -/
theorem exists_isCompleteClique_verts_eq_iff {H : MultiHypergraph V E}
    (hmult : HasNoMultipleEdges H) {S : Finset V} (hSV : S ⊆ H.verts) (hSne : S.Nonempty) :
    nonemptySubsets S ⊆ distinctEdges H ↔
      ∃ H' : MultiHypergraph V E, IsCompleteClique H H' ∧ H'.verts = S := by
  classical
  constructor
  · intro hsub
    let E' : Finset E := H.edges.filter fun e ↦ H.inc e ∈ nonemptySubsets S
    let H' : MultiHypergraph V E :=
      { verts := S
        edges := E'
        inc := fun e ↦ if e ∈ E' then H.inc e else ∅
        inc_subset_verts := fun e he ↦ by
          rw [ite_eq_left_iff.mpr fun h ↦ (h he).elim]
          exact (mem_nonemptySubsets_iff.mp (Finset.mem_filter.mp he).2).2
        inc_eq_empty_of_notMem := fun e he ↦ ite_eq_right_iff.mpr fun h ↦ (he h).elim }
    refine ⟨H', ?_, rfl⟩
    have hsubH : H'.IsSubhypergraph H :=
      ⟨hSV, Finset.filter_subset _ _, fun e he ↦ ite_eq_left_iff.mpr fun h ↦ (h he).elim⟩
    have hmult' : HasNoMultipleEdges H' := fun e₁ he₁ e₂ he₂ heq ↦ by
      rw [hsubH.2.2 he₁, hsubH.2.2 he₂] at heq
      exact hmult (hsubH.2.1 he₁) (hsubH.2.1 he₂) heq
    have hdist' : distinctEdges H' = nonemptySubsets S := by
      ext A
      rw [mem_distinctEdges_iff]
      constructor
      · rintro ⟨e, he, hinc⟩
        rw [hsubH.2.2 he] at hinc
        rw [← hinc]
        exact (Finset.mem_filter.mp he).2
      · intro hA
        obtain ⟨e, heH, hinc⟩ := mem_distinctEdges_iff.mp (hsub hA)
        have heE' : e ∈ E' := Finset.mem_filter.mpr ⟨heH, hinc.symm ▸ hA⟩
        exact ⟨e, heE', (hsubH.2.2 heE').trans hinc⟩
    exact ⟨hsubH, hSne, hmult', hdist'⟩
  · rintro ⟨H', ⟨hsubH, _, hcomp⟩, rfl⟩
    intro A hA
    rw [← hcomp.2] at hA
    obtain ⟨e, he, hinc⟩ := mem_distinctEdges_iff.mp hA
    exact mem_distinctEdges_iff.mpr ⟨e, hsubH.2.1 he, (hsubH.2.2 he).symm.trans hinc⟩

/-- Any complete-clique subhypergraph `H'` of `H` satisfies `#H'.verts ≤ completeCliqueNumber H`. -/
lemma card_verts_le_completeCliqueNumber {H H' : MultiHypergraph V E}
    (hc : IsCompleteClique H H') : #H'.verts ≤ completeCliqueNumber H := by
  classical
  have hsub : nonemptySubsets H'.verts ⊆ distinctEdges H := by
    intro A hA
    rw [← hc.2.2.2] at hA
    obtain ⟨e, he, hinc⟩ := mem_distinctEdges_iff.mp hA
    exact mem_distinctEdges_iff.mpr ⟨e, hc.1.2.1 he, (hc.1.2.2 he).symm.trans hinc⟩
  rw [completeCliqueNumber_def, Subsingleton.elim (Classical.decPred _) inferInstance]
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hc.1.1, hc.2.1, hsub⟩)

/-- **Theorem 9.10 (`Part1.tex`, lines 1033--1051)**: for a hypergraph `H` with nonempty vertex
set and no multiple edges,
`completeCliqueNumber H ≤ negUnifiedEigCount H + zeroUnifiedEigCount H + 1`,
`completeCliqueNumber H ≤ zeroUnifiedEigCount H + posUnifiedEigCount H`, and
`(completeCliqueNumber H : ℝ) ≤ min ((negUnifiedEigCount H + zeroUnifiedEigCount H + 1 : ℕ) : ℝ)
(min ((zeroUnifiedEigCount H + posUnifiedEigCount H : ℕ) : ℝ) (unifiedSpectralRadius H hV))`. -/
theorem completeCliqueNumber_le_min {H : MultiHypergraph V E} (hV : H.verts.Nonempty)
    (hmult : HasNoMultipleEdges H) :
    completeCliqueNumber H ≤ negUnifiedEigCount H + zeroUnifiedEigCount H + 1 ∧
      completeCliqueNumber H ≤ zeroUnifiedEigCount H + posUnifiedEigCount H ∧
      (completeCliqueNumber H : ℝ) ≤
        min ((negUnifiedEigCount H + zeroUnifiedEigCount H + 1 : ℕ) : ℝ)
          (min ((zeroUnifiedEigCount H + posUnifiedEigCount H : ℕ) : ℝ)
            (unifiedSpectralRadius H hV)) := by
  classical
  have hcard_k : Fintype.card (unifiedIndex H) = eIndex H := by rw [Fintype.card_coe, eIndex_def]
  have hk_pos : 0 < eIndex H := eIndex_pos hV
  have : NeZero (eIndex H) := ⟨Nat.ne_of_gt hk_pos⟩
  have h_zero_le_rad : (0 : ℝ) ≤ unifiedSpectralRadius H hV := by
    have htr_nn : 0 ≤ (unifiedMatrix ℝ H).trace := by
      rw [Matrix.trace]
      refine Finset.sum_nonneg fun S _ ↦ ?_
      change 0 ≤ unifiedMatrix ℝ H S S
      rw [unifiedMatrix_apply, Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance,
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      split_ifs <;> positivity
    have hsum : 0 ≤ ∑ i : Fin (eIndex H), unifiedEigenvalues H i := by
      rwa [sum_unifiedEigenvalues_eq_trace]
    have hle :
        ∑ i : Fin (eIndex H), unifiedEigenvalues H i ≤
          ∑ _i : Fin (eIndex H), unifiedSpectralRadius H hV :=
      Finset.sum_le_sum fun i _ ↦ unifiedSpectralRadius_def H hV ▸
        unifiedEigenvalues_antitone H (Fin.zero_le i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    exact nonneg_of_mul_nonneg_right (hsum.trans hle) (Nat.cast_pos.mpr hk_pos)
  by_cases hne :
      (H.verts.powerset.filter fun S ↦ S.Nonempty ∧ nonemptySubsets S ⊆ distinctEdges H).Nonempty
  · obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
    have hSmem' := Finset.mem_filter.mp hSmem
    have hSpow : S ⊆ H.verts := Finset.mem_powerset.mp hSmem'.1
    have hSne : S.Nonempty := hSmem'.2.1
    have hSsub : nonemptySubsets S ⊆ distinctEdges H := hSmem'.2.2
    set p := completeCliqueNumber H
    have hp_eq : #S = p := by
      change #S = completeCliqueNumber H
      rw [completeCliqueNumber_def, Subsingleton.elim (Classical.decPred _) inferInstance]
      exact hSmax.symm
    have hp_pos : 0 < p := hp_eq ▸ Finset.card_pos.mpr hSne
    have hcardS_pos : 0 < Fintype.card S := by rw [Fintype.card_coe, hp_eq]; exact hp_pos
    let f : S ↪ unifiedIndex H :=
      ⟨fun x ↦ singletonIndex H x.1 (hSpow x.2),
        fun x y h ↦ Subtype.ext (Finset.singleton_injective
          (congrArg (fun z : unifiedIndex H ↦ z.1) h))⟩
    have hsubmat : (unifiedMatrix ℝ H).submatrix f f = Matrix.of (fun _ _ : S ↦ (1 : ℝ)) := by
      ext x y
      rw [Matrix.submatrix_apply, Matrix.of_apply]
      by_cases hxy : x = y
      · subst hxy
        change unifiedMatrix ℝ H (singletonIndex H x.1 (hSpow x.2))
          (singletonIndex H x.1 (hSpow x.2)) = 1
        rw [unifiedMatrix_apply_diag_singleton ℝ H x.1 (hSpow x.2)]
        have hmem : ({x.1} : Finset V) ∈ distinctEdges H :=
          hSsub (mem_nonemptySubsets_iff.mpr ⟨Finset.singleton_nonempty x.1,
            Finset.singleton_subset_iff.mpr x.2⟩)
        rw [edgeMult_eq_one_of_mem_distinctEdges hmult hmem, Nat.cast_one]
      · have hdisj : Disjoint (f x).1 (f y).1 := by
          change Disjoint ({x.1} : Finset V) {y.1}
          rw [Finset.disjoint_singleton]
          exact fun h ↦ hxy (Subtype.ext h)
        rw [unifiedMatrix_apply_of_disjoint ℝ H hdisj,
          Subsingleton.elim (Classical.decEq V) inferInstance]
        have hmem : (f x).1 ∪ (f y).1 ∈ distinctEdges H := by
          refine hSsub (mem_nonemptySubsets_iff.mpr ⟨⟨x.1, Finset.mem_union_left _
            (Finset.mem_singleton_self x.1)⟩, Finset.union_subset ?_ ?_⟩)
          · exact Finset.singleton_subset_iff.mpr x.2
          · exact Finset.singleton_subset_iff.mpr y.2
        have hm1 := edgeMult_eq_one_of_mem_distinctEdges hmult hmem
        simp only [hm1, Nat.cast_one]
    have hp_le_k : p ≤ eIndex H := by
      have := Fintype.card_le_of_embedding f
      rw [Fintype.card_coe, hp_eq, hcard_k] at this
      exact this
    let u : S → ℝ := fun _ ↦ 1
    let J : Matrix S S ℝ := Matrix.vecMulVec u u
    have hJ_eq : J = Matrix.of (fun _ _ : S ↦ (1 : ℝ)) := by
      ext i j; simp [J, Matrix.vecMulVec, u]
    rw [← hJ_eq] at hsubmat
    have hJ : J.IsHermitian := (Matrix.IsSymm.ext fun _ _ ↦ by simp [J, Matrix.vecMulVec, u] :
      J.IsSymm).isHermitian
    have hJ_psd : J.PosSemidef := Matrix.posSemidef_vecMulVec_self_star u
    have hJ_rank : J.rank ≤ 1 := Matrix.rank_vecMulVec_le u u
    have hJ_eigs : ∀ i : Fin (Fintype.card S), i ≠ ⟨0, hcardS_pos⟩ → hJ.eigenvalues₀ i = 0 :=
      fun i hi ↦ Matrix.PosSemidef.eigenvalues₀_eq_zero_of_rank_le hJ_psd hJ_rank i
        (Nat.pos_of_ne_zero fun h0 ↦ hi (Fin.ext h0))
    have hJ_eig0 : hJ.eigenvalues₀ ⟨0, hcardS_pos⟩ = (p : ℝ) := by
      have htr : J.trace = (p : ℝ) := by
        simp [J, Matrix.trace, Matrix.vecMulVec, u, hp_eq]
      have hsum : J.trace = ∑ i : Fin (Fintype.card S), hJ.eigenvalues₀ i := by
        rw [hJ.trace_eq_sum_eigenvalues]
        refine Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card S))).symm
          _ _ fun i ↦ ?_
        simp [Matrix.IsHermitian.eigenvalues]
      have hi0 : (⟨0, hcardS_pos⟩ : Fin (Fintype.card S)) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.add_sum_erase Finset.univ hJ.eigenvalues₀ hi0] at hsum
      have hrest0 :
          ∑ i ∈ Finset.univ.erase ⟨0, hcardS_pos⟩, hJ.eigenvalues₀ i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ hJ_eigs i (Finset.mem_erase.mp hi).1
      linarith
    have hcongr := isHermitian_eigenvalues₀_congr hsubmat
      ((isHermitian_unifiedMatrix_real H).submatrix f) hJ
    have h_p_le_rad : (p : ℝ) ≤ unifiedSpectralRadius H hV := by
      have hupp := (isHermitian_unifiedMatrix_real H).eigenvalues₀_submatrix_le f ⟨0, hcardS_pos⟩
      rw [hcongr, hJ_eig0] at hupp
      have heig0 :
          (isHermitian_unifiedMatrix_real H).eigenvalues₀
              (Fin.castLE (Fintype.card_le_of_embedding f) ⟨0, hcardS_pos⟩) =
            unifiedSpectralRadius H hV := by
        rw [unifiedSpectralRadius_def, unifiedEigenvalues_eq_eigenvalues₀]
        congr 1
      exact hupp.trans_eq heig0
    have h_zero_le_upp : ∀ j : Fin (Fintype.card S),
        0 ≤ unifiedEigenvalues H
          ⟨j.1, lt_of_lt_of_le j.isLt (by rw [Fintype.card_coe, hp_eq]; exact hp_le_k)⟩ := by
      intro j
      have hupp := (isHermitian_unifiedMatrix_real H).eigenvalues₀_submatrix_le f j
      rw [hcongr] at hupp
      have h1 := (Matrix.PosSemidef.eigenvalues₀_nonneg hJ_psd j).trans hupp
      rw [unifiedEigenvalues_eq_eigenvalues₀]
      have hidx : finCongr hcard_k.symm
          ⟨j.1, lt_of_lt_of_le j.isLt (by rw [Fintype.card_coe, hp_eq]; exact hp_le_k)⟩ =
          Fin.castLE (Fintype.card_le_of_embedding f) j := by
        ext; rfl
      exact h1.trans_eq (congrArg _ hidx.symm)
    have hcardS_eq : Fintype.card S = p := (Fintype.card_coe S).trans hp_eq
    have h_low_le_zero : ∀ j : Fin (Fintype.card S), 1 ≤ j.1 →
        unifiedEigenvalues H ⟨eIndex H - p + j.1, by
          have hj : j.1 < Fintype.card S := j.isLt
          omega⟩ ≤ 0 := by
      intro j hj
      have hlow := (isHermitian_unifiedMatrix_real H).eigenvalues₀_le_eigenvalues₀_submatrix f j
      rw [hcongr, hJ_eigs j (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)] at hlow
      rw [unifiedEigenvalues_eq_eigenvalues₀]
      change (isHermitian_unifiedMatrix_real H).eigenvalues₀
          (finCongr hcard_k.symm ⟨eIndex H - p + j.1, by
              have hj2 : j.1 < Fintype.card S := j.isLt
              omega⟩) ≤ 0
      have hidx :
          finCongr hcard_k.symm ⟨eIndex H - p + j.1, by
              have hj2 : j.1 < Fintype.card S := j.isLt
              omega⟩ =
            Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding f))
              (j.addNat (Fintype.card (unifiedIndex H) - Fintype.card S)) := by
        ext
        simp only [finCongr_apply, Fin.val_cast, Fin.val_addNat, hcard_k, hcardS_eq]
        omega
      rwa [hidx]
    have hp_le_nonneg : p ≤ zeroUnifiedEigCount H + posUnifiedEigCount H := by
      have hinj : ∀ j : Fin (Fintype.card S),
          (⟨j.1, lt_of_lt_of_le j.isLt (by rw [Fintype.card_coe, hp_eq]; exact hp_le_k)⟩ :
            Fin (eIndex H)) ∈
            Finset.univ.filter fun i : Fin (eIndex H) ↦ 0 ≤ unifiedEigenvalues H i := fun j ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_zero_le_upp j⟩
      have hcard_le : Fintype.card S ≤
          #(Finset.univ.filter fun i : Fin (eIndex H) ↦ 0 ≤ unifiedEigenvalues H i) := by
        rw [← Fintype.card_fin (Fintype.card S), ← Fintype.card_coe]
        refine Fintype.card_le_of_injective
          (fun j : Fin (Fintype.card S) ↦ (⟨⟨j.1, lt_of_lt_of_le j.isLt
            (by rw [Fintype.card_coe, hp_eq]; exact hp_le_k)⟩, hinj j⟩ :
            {i : Fin (eIndex H) // i ∈ Finset.univ.filter fun i ↦ 0 ≤ unifiedEigenvalues H i}))
          (fun _ _ h ↦ Fin.ext (congrArg (fun x ↦ x.1.1) h))
      have hsplit :
          #(Finset.univ.filter fun i : Fin (eIndex H) ↦ 0 ≤ unifiedEigenvalues H i) =
            zeroUnifiedEigCount H + posUnifiedEigCount H := by
        have hdisj :
            Disjoint (Finset.univ.filter fun i : Fin (eIndex H) ↦ unifiedEigenvalues H i = 0)
              (Finset.univ.filter fun i : Fin (eIndex H) ↦ 0 < unifiedEigenvalues H i) := by
          rw [Finset.disjoint_left]
          intro i h1 h2
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp h2).2
          linarith
        have hunion :
            (Finset.univ.filter fun i : Fin (eIndex H) ↦ 0 ≤ unifiedEigenvalues H i) =
              (Finset.univ.filter fun i : Fin (eIndex H) ↦ unifiedEigenvalues H i = 0) ∪
                (Finset.univ.filter fun i : Fin (eIndex H) ↦ 0 < unifiedEigenvalues H i) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
          exact le_iff_eq_or_lt.trans (Iff.or eq_comm Iff.rfl)
        rw [hunion, Finset.card_union_of_disjoint hdisj, zeroUnifiedEigCount, posUnifiedEigCount,
          Subsingleton.elim (Classical.decPred
            (fun i : Fin (eIndex H) ↦ unifiedEigenvalues H i = 0)) inferInstance,
          Subsingleton.elim (Classical.decPred
            (fun i : Fin (eIndex H) ↦ 0 < unifiedEigenvalues H i)) inferInstance]
      rw [Fintype.card_coe, hp_eq, hsplit] at hcard_le
      exact hcard_le
    have hp_le_nonpos_plus_one : p ≤ negUnifiedEigCount H + zeroUnifiedEigCount H + 1 := by
      have hcard_le : p - 1 ≤
          #(Finset.univ.filter fun i : Fin (eIndex H) ↦ unifiedEigenvalues H i ≤ 0) := by
        let g : Fin (p - 1) →
            {i : Fin (eIndex H) // i ∈ Finset.univ.filter fun i ↦ unifiedEigenvalues H i ≤ 0} :=
          fun t ↦
            let j : Fin (Fintype.card S) := ⟨t.1 + 1, by
              rw [hcardS_eq]; omega⟩
            ⟨⟨eIndex H - p + j.1, by
                have hj3 : j.1 < Fintype.card S := j.isLt
                omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_low_le_zero j (by simp [j])⟩⟩
        have hginj : Function.Injective g := fun t₁ t₂ h ↦ by
          have hval : eIndex H - p + (t₁.1 + 1) = eIndex H - p + (t₂.1 + 1) :=
            congrArg (fun x ↦ x.1.1) h
          exact Fin.ext (by omega)
        rw [← Fintype.card_fin (p - 1), ← Fintype.card_coe]
        exact Fintype.card_le_of_injective g hginj
      have hsplit :
          #(Finset.univ.filter fun i : Fin (eIndex H) ↦ unifiedEigenvalues H i ≤ 0) =
            negUnifiedEigCount H + zeroUnifiedEigCount H := by
        have hdisj :
            Disjoint (Finset.univ.filter fun i : Fin (eIndex H) ↦ unifiedEigenvalues H i < 0)
              (Finset.univ.filter fun i : Fin (eIndex H) ↦ unifiedEigenvalues H i = 0) := by
          rw [Finset.disjoint_left]
          intro i h1 h2
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp h2).2
          linarith
        have hunion :
            (Finset.univ.filter fun i : Fin (eIndex H) ↦ unifiedEigenvalues H i ≤ 0) =
              (Finset.univ.filter fun i : Fin (eIndex H) ↦ unifiedEigenvalues H i < 0) ∪
                (Finset.univ.filter fun i : Fin (eIndex H) ↦ unifiedEigenvalues H i = 0) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
          exact le_iff_lt_or_eq
        rw [hunion, Finset.card_union_of_disjoint hdisj, negUnifiedEigCount, zeroUnifiedEigCount,
          Subsingleton.elim (Classical.decPred
            (fun i : Fin (eIndex H) ↦ unifiedEigenvalues H i < 0)) inferInstance,
          Subsingleton.elim (Classical.decPred
            (fun i : Fin (eIndex H) ↦ unifiedEigenvalues H i = 0)) inferInstance]
      rw [hsplit] at hcard_le
      omega
    refine ⟨hp_le_nonpos_plus_one, hp_le_nonneg, le_min (Nat.cast_le.mpr hp_le_nonpos_plus_one)
      (le_min (Nat.cast_le.mpr hp_le_nonneg) h_p_le_rad)⟩
  · have h0 : completeCliqueNumber H = 0 := by
      rw [completeCliqueNumber_def, Subsingleton.elim (Classical.decPred _) inferInstance,
        Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty, bot_eq_zero]
    rw [h0]
    refine ⟨Nat.zero_le _, Nat.zero_le _, ?_⟩
    rw [Nat.cast_zero]
    exact le_min (Nat.cast_nonneg _) (le_min (Nat.cast_nonneg _) h_zero_le_rad)

/-- Non-degenerate, non-uniform simple hypergraph example on `Fin 5` vertices and `Fin 4`
hyperedges (`{0, 1}`, `{1, 2}`, `{2, 3, 4}`, `{0, 3}`), having both $2$-edges and a $3$-edge. -/
@[expose] def section9Example : MultiHypergraph (Fin 5) (Fin 4) where
  verts := Finset.univ
  edges := Finset.univ
  inc
    | 0 => {0, 1}
    | 1 => {1, 2}
    | 2 => {2, 3, 4}
    | 3 => {0, 3}
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

/-- Definitional unfolding of `section9Example`. -/
lemma section9Example_def :
    section9Example =
      { verts := Finset.univ
        edges := Finset.univ
        inc := fun
          | (0 : Fin 4) => ({0, 1} : Finset (Fin 5))
          | 1 => {1, 2}
          | 2 => {2, 3, 4}
          | 3 => {0, 3}
        inc_subset_verts := fun _ _ _ _ ↦ Finset.mem_univ _
        inc_eq_empty_of_notMem := fun _ h ↦ False.elim (h (Finset.mem_univ _)) } := rfl

/-- Joint non-vacuity verification: `section9Example` is a non-uniform simple hypergraph with
nonempty vertex set, `maxRank = 3`, at least one edge of cardinality `2`, no included edges, and
every nonempty induced subhypergraph achieving its minimum unified degree at a vertex degree,
jointly inhabiting the hypotheses of Section 9's main theorems (including Theorem 9.6). -/
theorem section9Example_joint_nonvacuity :
    let H := section9Example
    H.verts.Nonempty ∧ IsSimple H ∧ HasNonemptyEdges H ∧ HasNoMultipleEdges H ∧
      HasNoIncludedEdges H ∧ maxRank H = 3 ∧ (∃ e ∈ H.edges, #(H.inc e) = 2) ∧
      (¬ H.IsUniform 2 ∧ ¬ H.IsUniform 3) ∧
      (∀ S ⊆ H.verts, S.Nonempty →
        ∃ v ∈ (H.induce S).verts, minUnifiedDegree (H.induce S) = (H.induce S).degree v) := by
  classical
  let H := section9Example
  have hV : H.verts.Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hloop : IsLoopless H := fun e _ ↦ by
    fin_cases e <;> decide
  have hmult : HasNoMultipleEdges H := fun e₁ _ e₂ _ heq ↦ by
    fin_cases e₁ <;> fin_cases e₂ <;> first | rfl | exact absurd heq (by decide)
  have hsimp : IsSimple H := ⟨hloop, hmult⟩
  have hnoinc : HasNoIncludedEdges H := by
    intro ⟨e, he, e', he', hsub⟩
    fin_cases e <;> fin_cases e' <;> exact absurd hsub (by decide)
  have hm3 : maxRank H = 3 := by
    apply le_antisymm
    · rw [maxRank_def]
      refine Finset.sup_le fun e _ ↦ ?_
      fin_cases e <;> decide
    · have hc : #(H.inc 2) = 3 := by decide
      exact hc ▸ card_inc_le_maxRank (Finset.mem_univ 2)
  have h2 : ∃ e ∈ H.edges, #(H.inc e) = 2 := ⟨0, Finset.mem_univ 0, by decide⟩
  have hn2 : ¬ H.IsUniform 2 := fun h ↦ by
    have := h 2 (Finset.mem_univ 2)
    have hc : #(H.inc 2) = 3 := by decide
    omega
  have hn3 : ¬ H.IsUniform 3 := fun h ↦ by
    have := h 0 (Finset.mem_univ 0)
    have hc : #(H.inc 0) = 2 := by decide
    omega
  have hmin : ∀ S ⊆ H.verts, S.Nonempty →
      ∃ v ∈ (H.induce S).verts, minUnifiedDegree (H.induce S) = (H.induce S).degree v := by
    intro S hSsub hSne
    set H' := H.induce S
    have hV' : H'.verts.Nonempty := by
      obtain ⟨v, hv⟩ := hSne
      exact ⟨v, MultiHypergraph.mem_induce_verts_iff.mpr ⟨hSsub hv, hv⟩⟩
    have hI' : (unifiedIndex H').Nonempty := by
      obtain ⟨v, hv⟩ := hV'
      exact ⟨{v}, singleton_mem_unifiedIndex_iff.mpr hv⟩
    obtain ⟨A, hA_mem, hA_eq⟩ := exists_unifiedDegree_eq_minUnifiedDegree hI'
    rcases mem_unifiedIndex_iff.mp hA_mem with ⟨v, hv, rfl⟩ | ⟨e, he, hAne, hAsub⟩
    · exact ⟨v, hv, by rw [← hA_eq, unifiedDegree_singleton_eq_degree]⟩
    · by_cases hcard1 : #A = 1
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard1
        have hv : v ∈ H'.verts :=
          H'.inc_subset_verts he (hAsub.subset (Finset.mem_singleton_self v))
        exact ⟨v, hv, by rw [← hA_eq, unifiedDegree_singleton_eq_degree]⟩
      · have hcard2 : 2 ≤ #A := by
          have := Finset.card_pos.mpr hAne
          omega
        have hinc_eq : H'.inc e = H.inc e := MultiHypergraph.induce_inc_of_mem he
        have hlt_inc : #A < #(H.inc e) := hinc_eq ▸ Finset.card_lt_card hAsub
        have he2 : e = 2 := by
          fin_cases e
          · exfalso
            have hc : #(H.inc 0) = 2 := by decide
            dsimp at hlt_inc; omega
          · exfalso
            have hc : #(H.inc 1) = 2 := by decide
            dsimp at hlt_inc; omega
          · rfl
          · exfalso
            have hc : #(H.inc 3) = 2 := by decide
            dsimp at hlt_inc; omega
        subst he2
        have h4_in_inc : (4 : Fin 5) ∈ H'.inc 2 := by
          rw [hinc_eq]; decide
        have h4_verts : (4 : Fin 5) ∈ H'.verts := H'.inc_subset_verts he h4_in_inc
        have h1_le : 1 ≤ minUnifiedDegree H' := by
          rw [← hA_eq, unifiedDegree_def]
          refine Finset.one_le_card.mpr ⟨2, ?_⟩
          rw [@Finset.mem_filter _ _ (Classical.decPred _) H'.edges 2]
          exact ⟨he, hAsub.subset⟩
        have hdeg4_le : H'.degree 4 ≤ 1 := by
          rw [MultiHypergraph.degree_def, MultiHypergraph.incEdges_def]
          refine (Finset.card_le_card (t := ({2} : Finset (Fin 4))) fun e' he' ↦ ?_).trans
            (by simp)
          rw [@Finset.mem_filter _ _ (Classical.decPred _) H'.edges e'] at he'
          have h4e' : (4 : Fin 5) ∈ H.inc e' := by
            rw [← MultiHypergraph.induce_inc_of_mem he'.1]
            exact he'.2
          fin_cases e' <;> simp_all [H, section9Example]
        have hmin_le : minUnifiedDegree H' ≤ H'.degree 4 := by
          rw [← unifiedDegree_singleton_eq_degree H' 4]
          exact minUnifiedDegree_le_unifiedDegree (singleton_mem_unifiedIndex_iff.mpr h4_verts)
        exact ⟨4, h4_verts, by omega⟩
  exact ⟨hV, hsimp, hloop.hasNonemptyEdges, hmult, hnoinc, hm3, h2, ⟨hn2, hn3⟩, hmin⟩

end Subsection9_3

end Papers.arxiv_2411_07214
