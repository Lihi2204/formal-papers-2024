module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piero Deidda, Nicola Segala, Mario Putti,
   "Graph \({p}\)-Laplacian Eigenpairs as Saddle Points of a Family of Spectral Energy
   Functions", arXiv:2405.07056, https://arxiv.org/abs/2405.07056, DOI:
   https://doi.org/10.1137/24m1664769. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07056.KatoDifferentiability

/-!
# Figure 1: Non-Simple First Weighted Eigenvalue and Non-Differentiability

Formalizes the 8-vertex symmetric two-triangle bridge graph from Figure 1 (`\label{Fig-zeroonedge}`,
`Main.tex:660-689`) of Deidda–Segala–Putti (`arXiv:2405.07056`), proving that for `2 < p`, the
induced edge measure `μ = |∇ f_{[p,p],1}|^{p-2}` vanishes on the central bridge edge `{3, 4}`,
causing `weightedEigenvalue ... 0` to have multiplicity `≥ 2` and `energyFunctional` to fail to be
differentiable within `ℳ⁺(E) × ℳ⁺(V \ B)`.

## Main declarations

- `figOneGraph`, `figOneBoundary`: the 8-vertex graph with boundary `{0, 7}`.
- `figOne_non_simple_first_eigenvalue`: symmetry of `f_{[p,p],1}`, vanishing of `μ` on `{3, 4}`,
  `degenerateKer = ⊥`, `2 ≤ weightedMultiplicity`, and `¬ DifferentiableWithinAt` of
  `energyFunctional`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_07056

open SimpleGraph

/-! ### Figure 1 (`\label{Fig-zeroonedge}`, `Main.tex:660-689`) -/

section FigureOne

/-- Exact 8-vertex graph from Figure 1 (`\label{Fig-zeroonedge}`, `Main.tex:662-687`):
two boundary vertices `{0, 7}` connected to two triangles `{1,2,3}` and `{4,5,6}` joined by
the single bridge edge `{3, 4}`. -/
@[expose] def figOneGraph : SimpleGraph (Fin 8) where
  Adj (u v : Fin 8) :=
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 3)) ∨
    (u = 2 ∧ (v = 0 ∨ v = 1 ∨ v = 3)) ∨ (u = 3 ∧ (v = 1 ∨ v = 2 ∨ v = 4)) ∨
    (u = 4 ∧ (v = 3 ∨ v = 5 ∨ v = 6)) ∨ (u = 5 ∧ (v = 4 ∨ v = 6 ∨ v = 7)) ∨
    (u = 6 ∧ (v = 4 ∨ v = 5 ∨ v = 7)) ∨ (u = 7 ∧ (v = 5 ∨ v = 6))
  symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

lemma figOneGraph_adj_iff (u v : Fin 8) :
    figOneGraph.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 3)) ∨
      (u = 2 ∧ (v = 0 ∨ v = 1 ∨ v = 3)) ∨ (u = 3 ∧ (v = 1 ∨ v = 2 ∨ v = 4)) ∨
      (u = 4 ∧ (v = 3 ∨ v = 5 ∨ v = 6)) ∨ (u = 5 ∧ (v = 4 ∨ v = 6 ∨ v = 7)) ∨
      (u = 6 ∧ (v = 4 ∨ v = 5 ∨ v = 7)) ∨ (u = 7 ∧ (v = 5 ∨ v = 6)) := by rfl

/-- Boundary vertex set `{0, 7}` of `figOneGraph` (`Main.tex:664, 672`). -/
@[expose] def figOneBoundary : Set (Fin 8) := {0, 7}

lemma figOneBoundary_def : figOneBoundary = ({0, 7} : Set (Fin 8)) := by rfl

@[simp, grind =] lemma figOneBoundary_iff (u : Fin 8) :
    u ∈ figOneBoundary ↔ u = 0 ∨ u = 7 := by rfl

instance instDecidableRelFigOne : DecidableRel figOneGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 3)) ∨
    (u = 2 ∧ (v = 0 ∨ v = 1 ∨ v = 3)) ∨ (u = 3 ∧ (v = 1 ∨ v = 2 ∨ v = 4)) ∨
    (u = 4 ∧ (v = 3 ∨ v = 5 ∨ v = 6)) ∨ (u = 5 ∧ (v = 4 ∨ v = 6 ∨ v = 7)) ∨
    (u = 6 ∧ (v = 4 ∨ v = 5 ∨ v = 7)) ∨ (u = 7 ∧ (v = 5 ∨ v = 6))))

instance instFintypeFigOneInternal : Fintype (InternalNode figOneBoundary) :=
  let : DecidablePred (· ∈ figOneBoundary) := fun u ↦
    inferInstanceAs (Decidable (u = 0 ∨ u = 7))
  Subtype.fintype _

lemma figOneGraph_adj_rev (u v : Fin 8) :
    figOneGraph.Adj u.rev v.rev ↔ figOneGraph.Adj u v := by
  fin_cases u <;> fin_cases v <;> decide

lemma figOneBoundary_rev (u : Fin 8) : u.rev ∈ figOneBoundary ↔ u ∈ figOneBoundary := by
  fin_cases u <;> simp [figOneBoundary, Fin.rev]

lemma figOneGraph_cross_eq {a b : Fin 8} (hab : figOneGraph.Adj a b)
    (hcross : a.1 ≤ 3 ↔ 4 ≤ b.1) : s(a, b) = s(3, 4) := by
  fin_cases a <;> simp only [figOneGraph, Fin.isValue] at hab <;>
    fin_cases b <;> simp_all [Sym2.eq_swap]

lemma figOneGraph_connected : figOneGraph.Connected := by
  refine Connected.mk (nonempty := ⟨0⟩) fun a b ↦ ?_
  have h0 : ∀ x : Fin 8, figOneGraph.Reachable 0 x := fun x ↦ by
    have h01 : figOneGraph.Adj 0 1 := by decide
    have h02 : figOneGraph.Adj 0 2 := by decide
    have h13 : figOneGraph.Adj 1 3 := by decide
    have h34 : figOneGraph.Adj 3 4 := by decide
    have h45 : figOneGraph.Adj 4 5 := by decide
    have h46 : figOneGraph.Adj 4 6 := by decide
    have h57 : figOneGraph.Adj 5 7 := by decide
    fin_cases x
    · exact Reachable.refl 0
    · exact h01.reachable
    · exact h02.reachable
    · exact h01.reachable.trans h13.reachable
    · exact (h01.reachable.trans h13.reachable).trans h34.reachable
    · exact ((h01.reachable.trans h13.reachable).trans h34.reachable).trans h45.reachable
    · exact ((h01.reachable.trans h13.reachable).trans h34.reachable).trans h46.reachable
    · exact (((h01.reachable.trans h13.reachable).trans h34.reachable).trans
        h45.reachable).trans h57.reachable
  exact (h0 a).symm.trans (h0 b)

lemma figOneGraph_isDirichletConnected : IsDirichletConnected figOneGraph figOneBoundary := by
  refine (isDirichletConnected_iff figOneGraph figOneBoundary).mpr
    (Connected.mk (G := figOneGraph.induce figOneBoundaryᶜ)
      (nonempty := ⟨⟨1, by simp [figOneBoundary]⟩⟩) fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_)
  have h1 : ∀ x : InternalNode figOneBoundary,
      (figOneGraph.induce figOneBoundaryᶜ).Reachable ⟨1, by simp [figOneBoundary]⟩ x := by
    rintro ⟨x, hx⟩
    have h12 : (figOneGraph.induce figOneBoundaryᶜ).Adj
        ⟨1, by simp [figOneBoundary]⟩ ⟨2, by simp [figOneBoundary]⟩ := by
      change figOneGraph.Adj 1 2; decide
    have h13 : (figOneGraph.induce figOneBoundaryᶜ).Adj
        ⟨1, by simp [figOneBoundary]⟩ ⟨3, by simp [figOneBoundary]⟩ := by
      change figOneGraph.Adj 1 3; decide
    have h34 : (figOneGraph.induce figOneBoundaryᶜ).Adj
        ⟨3, by simp [figOneBoundary]⟩ ⟨4, by simp [figOneBoundary]⟩ := by
      change figOneGraph.Adj 3 4; decide
    have h45 : (figOneGraph.induce figOneBoundaryᶜ).Adj
        ⟨4, by simp [figOneBoundary]⟩ ⟨5, by simp [figOneBoundary]⟩ := by
      change figOneGraph.Adj 4 5; decide
    have h46 : (figOneGraph.induce figOneBoundaryᶜ).Adj
        ⟨4, by simp [figOneBoundary]⟩ ⟨6, by simp [figOneBoundary]⟩ := by
      change figOneGraph.Adj 4 6; decide
    fin_cases x
    · exact absurd (by simp [figOneBoundary]) hx
    · exact Reachable.refl _
    · exact h12.reachable
    · exact h13.reachable
    · exact h13.reachable.trans h34.reachable
    · exact (h13.reachable.trans h34.reachable).trans h45.reachable
    · exact (h13.reachable.trans h34.reachable).trans h46.reachable
    · exact absurd (by simp [figOneBoundary]) hx
  exact (h1 ⟨a, ha⟩).symm.trans (h1 ⟨b, hb⟩)

/-- **Figure 1 (`\label{Fig-zeroonedge}`, `Main.tex:660-689`)**: on `figOneGraph` with `B = {0, 7}`,
`ω = 1`, `ν = 1`, and any `2 < p`, the induced edge measure `μ = |∇ f_{[p,p],1}|^{p-2}` vanishes
on the bridge edge `s(3, 4)`, splitting `figOneGraph` so that `weightedEigenvalue ... 0` has
multiplicity `≥ 2`, `degenerateKer = ⊥`, `0 < λ₀`, and `energyFunctional` is not differentiable
within `ℳ⁺(E) × ℳ⁺(V \ B)` at `(μ, 1)`. -/
theorem figOne_non_simple_first_eigenvalue {p : ℝ} (hp : 2 < p) :
    let ω : Fin 8 → Fin 8 → ℝ := fun _ _ ↦ 1
    let f₁ := firstPLaplacianEigenfunction figOneGraph figOneBoundary ω p
    let μ := inducedEdgeMeasure figOneGraph figOneBoundary ω p f₁
    let ν : InternalNode figOneBoundary → ℝ := fun _ ↦ 1
    f₁ ⟨3, by simp [figOneBoundary]⟩ = f₁ ⟨4, by simp [figOneBoundary]⟩ ∧
    μ ⟨s(3, 4), figOneGraph.mem_edgeSet.mpr (by simp [figOneGraph])⟩ = 0 ∧
    degenerateKer figOneGraph figOneBoundary ω μ ν = ⊥ ∧
    0 < weightedEigenvalue figOneGraph figOneBoundary ω μ ν 0 ∧
    2 ≤ weightedMultiplicity figOneGraph figOneBoundary ω μ ν
      (weightedEigenvalue figOneGraph figOneBoundary ω μ ν 0) ∧
    ¬ DifferentiableWithinAt ℝ
      (fun q : (figOneGraph.edgeSet → ℝ) × (InternalNode figOneBoundary → ℝ) ↦
        energyFunctional figOneGraph figOneBoundary ω p 0 q.1 q.2)
      {q | IsNonnegEdgeMeasure figOneGraph q.1 ∧ IsNonnegNodeWeight figOneBoundary q.2}
      (μ, ν) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  let ω : Fin 8 → Fin 8 → ℝ := fun _ _ ↦ 1
  have hω : figOneGraph.IsPosEdgeWeight ω := figOneGraph.isPosEdgeWeight_const one_pos
  have hconn := figOneGraph_isDirichletConnected
  have hbd : HasBoundaryEdge figOneGraph figOneBoundary :=
    hasBoundaryEdge_of_connected figOneGraph_connected hconn ⟨0, by simp [figOneBoundary]⟩
  let f₁ := firstPLaplacianEigenfunction figOneGraph figOneBoundary ω p
  let μ := inducedEdgeMeasure figOneGraph figOneBoundary ω p f₁
  let ν : InternalNode figOneBoundary → ℝ := fun _ ↦ 1
  obtain ⟨heig₁, hpos₁, hnorm₁, _, _⟩ :=
    firstPLaplacianEigenpair_spec figOneGraph figOneBoundary hω hconn hp1
  let revNode (u : InternalNode figOneBoundary) : InternalNode figOneBoundary :=
    ⟨u.1.rev, fun h ↦ u.2 ((figOneBoundary_rev u.1).mp h)⟩
  have hrev_inv : ∀ u, revNode (revNode u) = u := fun u ↦ Subtype.ext (Fin.rev_rev u.1)
  have hrev_val : ∀ u, (revNode u).1.1 = 7 - u.1.1 := fun u ↦ by
    dsimp [revNode, Fin.rev]; have := u.1.2; omega
  have hrev_inj : Function.Injective revNode := fun a b h ↦ by
    have := congrArg revNode h; rwa [hrev_inv, hrev_inv] at this
  let revEquiv : Fin 8 ≃ Fin 8 := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  let f_rev : InternalNode figOneBoundary → ℝ := fun u ↦ f₁ (revNode u)
  have hrev_ext : ∀ v : Fin 8, extendZero figOneBoundary f_rev v =
      extendZero figOneBoundary f₁ v.rev := fun v ↦ by
    by_cases hv : v ∈ figOneBoundary
    · have hrv := (figOneBoundary_rev v).mpr hv; simp [hv, hrv]
    · have hrv : v.rev ∉ figOneBoundary := fun h ↦ hv ((figOneBoundary_rev v).mp h)
      simp [extendZero_apply_notMem, hv, hrv, f_rev, revNode]
  have hf_rev_eig : IsPLaplacianEigenpair figOneGraph figOneBoundary ω p
      (firstPLaplacianEigenvalue figOneGraph figOneBoundary ω p) f_rev := by
    refine (isPLaplacianEigenpair_iff ..).mpr
      ⟨fun h0 ↦ heig₁.ne_zero (funext fun u ↦ ?_), fun u ↦ ?_⟩
    · have := congrFun h0 (revNode u); rwa [show f_rev (revNode u) = f₁ u by
        simp [f_rev, hrev_inv]] at this
    · rw [pLaplacian_def]
      have hsum_rev :
          (∑ v : Fin 8, if figOneGraph.Adj u.1 v then ω u.1 v * WeightedGraph.signedPow (p - 1)
            (ω u.1 v * (extendZero figOneBoundary f_rev u.1 -
              extendZero figOneBoundary f_rev v)) else 0) =
          ∑ v : Fin 8, if figOneGraph.Adj (revNode u).1 v then
            ω (revNode u).1 v * WeightedGraph.signedPow (p - 1)
              (ω (revNode u).1 v * (extendZero figOneBoundary f₁ (revNode u).1 -
                extendZero figOneBoundary f₁ v)) else 0 :=
        Fintype.sum_equiv revEquiv _ _ fun v ↦ by
          change (if figOneGraph.Adj u.1 v then _ else 0) =
            if figOneGraph.Adj u.1.rev (revEquiv v) then _ else 0
          have hrv : revEquiv v = v.rev := rfl
          simp only [hrv, figOneGraph_adj_rev, hrev_ext, ω]
          rfl
      rw [hsum_rev]
      simpa [pLaplacian_def, f_rev] using heig₁.eq (revNode u)
  have hf_rev_norm : nodeLpNormPow figOneBoundary p f_rev = 1 := by
    rw [nodeLpNormPow_eq_sum]
    have hs : (∑ u : InternalNode figOneBoundary, |f_rev u| ^ p) =
        ∑ u : InternalNode figOneBoundary, |f₁ u| ^ p :=
      Fintype.sum_bijective revNode ⟨hrev_inj, fun u ↦ ⟨revNode u, hrev_inv u⟩⟩ _ _ fun _ ↦ rfl
    rwa [hs, ← nodeLpNormPow_eq_sum]
  have hf_symm : ∀ u, f₁ (revNode u) = f₁ u := fun u ↦
    congrFun (firstPLaplacianEigenfunction_unique_of_pos_norm figOneGraph figOneBoundary hω
      hconn hp1 hf_rev_eig (fun v ↦ hpos₁ (revNode v)) hf_rev_norm).2 u
  let u1 : InternalNode figOneBoundary := ⟨1, by simp [figOneBoundary]⟩
  let u2 : InternalNode figOneBoundary := ⟨2, by simp [figOneBoundary]⟩
  let u3 : InternalNode figOneBoundary := ⟨3, by simp [figOneBoundary]⟩
  let u4 : InternalNode figOneBoundary := ⟨4, by simp [figOneBoundary]⟩
  let u5 : InternalNode figOneBoundary := ⟨5, by simp [figOneBoundary]⟩
  let u6 : InternalNode figOneBoundary := ⟨6, by simp [figOneBoundary]⟩
  have hrev1 : revNode u6 = u1 := Subtype.ext (by decide)
  have hrev2 : revNode u5 = u2 := Subtype.ext (by decide)
  have hrev3 : revNode u4 = u3 := Subtype.ext (by decide)
  have h34 : f₁ u3 = f₁ u4 := by rw [← hrev3, hf_symm u4]
  have hμ34 : μ ⟨s(3, 4), figOneGraph.mem_edgeSet.mpr (by simp [figOneGraph])⟩ = 0 := by
    change inducedEdgeMeasure figOneGraph figOneBoundary ω p f₁ _ = 0
    rw [inducedEdgeMeasure_def, edgeGradAbs_mk_of_pos figOneGraph figOneBoundary hω f₁
      (by simp [figOneGraph]), extendZero_apply_notMem _ u3.2,
      extendZero_apply_notMem _ u4.2, show (⟨3, _⟩ : InternalNode figOneBoundary) = u3 from rfl,
      show (⟨4, _⟩ : InternalNode figOneBoundary) = u4 from rfl, h34, sub_self, abs_zero,
      mul_zero, Real.zero_rpow hp2.ne']
  have hμ_nn : IsNonnegEdgeMeasure figOneGraph μ :=
    isNonnegEdgeMeasure_inducedEdgeMeasure figOneGraph figOneBoundary ω p f₁
  have hν_nn : IsNonnegNodeWeight figOneBoundary ν :=
    (isNonnegNodeWeight_iff figOneBoundary ν).mpr fun _ ↦ zero_le_one
  have hν_ne : ν ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 u3)
  have hker : degenerateKer figOneGraph figOneBoundary ω μ ν = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun z hz ↦ funext fun u ↦ by
      simpa [ν] using ((mem_degenerateKer_iff figOneGraph figOneBoundary ω μ ν z).mp hz).2 u
  have hgrad_pos : ∀ g : InternalNode figOneBoundary → ℝ, g ≠ 0 →
      0 < weightedGradNormSq figOneGraph figOneBoundary ω μ g := fun g hgne ↦ by
    refine lt_of_le_of_ne (weightedGradNormSq_nonneg figOneBoundary ω hμ_nn g) fun h0 ↦ hgne ?_
    have hzero : ∀ a b : Fin 8, (hadj : figOneGraph.Adj a b) →
        0 < μ ⟨s(a, b), figOneGraph.mem_edgeSet.mpr hadj⟩ →
        extendZero figOneBoundary g a = extendZero figOneBoundary g b := fun a b hadj hmp ↦ by
      have he := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦
        mul_nonneg ((isNonnegEdgeMeasure_iff figOneGraph μ).mp hμ_nn e) (sq_nonneg _)).mp
        ((weightedGradNormSq_def figOneGraph figOneBoundary ω μ g).symm.trans h0.symm)
        ⟨s(a, b), figOneGraph.mem_edgeSet.mpr hadj⟩ (Finset.mem_univ _)
      have hsq := (mul_eq_zero.mp he).resolve_left hmp.ne'
      rw [sq_eq_zero_iff, edgeGradAbs_mk_of_pos figOneGraph figOneBoundary hω g hadj,
        mul_eq_zero] at hsq
      exact sub_eq_zero.mp (abs_eq_zero.mp (hsq.resolve_left (hω.pos hadj).ne'))
    have hbd_val : ∀ u : InternalNode figOneBoundary, ∀ b ∈ figOneBoundary,
        figOneGraph.Adj u.1 b → g u = 0 := fun u b hb hadj ↦ by
      have hmp : 0 < μ ⟨s(u.1, b), figOneGraph.mem_edgeSet.mpr hadj⟩ := by
        change 0 < inducedEdgeMeasure figOneGraph figOneBoundary ω p f₁ _
        rw [inducedEdgeMeasure_def]; refine Real.rpow_pos_of_pos ?_ _
        rw [edgeGradAbs_mk_of_pos figOneGraph figOneBoundary hω f₁ hadj,
          extendZero_apply_notMem _ u.2, extendZero_apply_mem _ hb, sub_zero]
        exact mul_pos (hω.pos hadj) (abs_pos.mpr (hpos₁ _).ne')
      have hz := hzero u.1 b hadj hmp
      rwa [extendZero_apply_notMem _ u.2, extendZero_apply_mem _ hb] at hz
    have hg1 : g u1 = 0 := hbd_val u1 0 (by simp [figOneBoundary]) (by simp [u1, figOneGraph])
    have hg2 : g u2 = 0 := hbd_val u2 0 (by simp [figOneBoundary]) (by simp [u2, figOneGraph])
    have hg5 : g u5 = 0 := hbd_val u5 7 (by simp [figOneBoundary]) (by simp [u5, figOneGraph])
    have hg6 : g u6 = 0 := hbd_val u6 7 (by simp [figOneBoundary]) (by simp [u6, figOneGraph])
    have h3ne : f₁ u1 ≠ f₁ u3 ∨ f₁ u2 ≠ f₁ u3 := by
      by_contra! hbot; obtain ⟨h13, h23⟩ := hbot
      have he3 := heig₁.eq u3
      have hl : pLaplacian figOneGraph figOneBoundary ω p f₁ u3 = 0 := by
        rw [pLaplacian_def, Fin.sum_univ_eight]
        simp only [show u3.1 = 3 from rfl, figOneGraph, Fin.isValue]
        rw [extendZero_apply_notMem _ u3.2, extendZero_apply_notMem _ u1.2,
          extendZero_apply_notMem _ u2.2, extendZero_apply_notMem _ u4.2,
          show (⟨3, u3.2⟩ : InternalNode figOneBoundary) = u3 from rfl,
          show (⟨1, u1.2⟩ : InternalNode figOneBoundary) = u1 from rfl,
          show (⟨2, u2.2⟩ : InternalNode figOneBoundary) = u2 from rfl,
          show (⟨4, u4.2⟩ : InternalNode figOneBoundary) = u4 from rfl,
          h13, h23, h34]
        simp [WeightedGraph.signedPow_def]
      have hlam_pos : 0 < firstPLaplacianEigenvalue figOneGraph figOneBoundary ω p :=
        first_pLaplacianEigenvalue_pos hω hconn hbd hp1 heig₁
      have hr : 0 < firstPLaplacianEigenvalue figOneGraph figOneBoundary ω p *
          WeightedGraph.signedPow (p - 1) (f₁ u3) := by
        rw [WeightedGraph.signedPow_of_nonneg (sub_pos.mpr hp1) (hpos₁ u3).le]
        exact mul_pos hlam_pos (Real.rpow_pos_of_pos (hpos₁ u3) _)
      linarith
    have hpos_edge : ∀ {a b : InternalNode figOneBoundary} (hadj : figOneGraph.Adj a.1 b.1),
        f₁ b ≠ f₁ a → 0 < μ ⟨s(a.1, b.1), figOneGraph.mem_edgeSet.mpr hadj⟩ :=
      fun {a b} hadj hne ↦ by
        change 0 < inducedEdgeMeasure figOneGraph figOneBoundary ω p f₁ _
        rw [inducedEdgeMeasure_def]; refine Real.rpow_pos_of_pos ?_ _
        rw [edgeGradAbs_mk_of_pos figOneGraph figOneBoundary hω f₁ hadj,
          extendZero_apply_coe, extendZero_apply_coe]
        exact mul_pos (hω.pos hadj) (abs_pos.mpr (sub_ne_zero.mpr hne.symm))
    have hg3 : g u3 = 0 := by
      rcases h3ne with h13 | h23
      · have hadj31 : figOneGraph.Adj u3.1 u1.1 := by simp [u3, u1, figOneGraph]
        have hz := hzero u3.1 u1.1 hadj31 (hpos_edge hadj31 h13)
        rwa [extendZero_apply_coe, extendZero_apply_coe, hg1] at hz
      · have hadj32 : figOneGraph.Adj u3.1 u2.1 := by simp [u3, u2, figOneGraph]
        have hz := hzero u3.1 u2.1 hadj32 (hpos_edge hadj32 h23)
        rwa [extendZero_apply_coe, extendZero_apply_coe, hg2] at hz
    have h4ne : f₁ u5 ≠ f₁ u4 ∨ f₁ u6 ≠ f₁ u4 := by
      have h5 : f₁ u5 = f₁ u2 := by rw [← hrev2, hf_symm u5]
      have h6 : f₁ u6 = f₁ u1 := by rw [← hrev1, hf_symm u6]
      rw [h5, h6, ← h34]; exact h3ne.symm
    have hg4 : g u4 = 0 := by
      rcases h4ne with h54 | h64
      · have hadj45 : figOneGraph.Adj u4.1 u5.1 := by simp [u4, u5, figOneGraph]
        have hz := hzero u4.1 u5.1 hadj45 (hpos_edge hadj45 h54)
        rwa [extendZero_apply_coe, extendZero_apply_coe, hg5] at hz
      · have hadj46 : figOneGraph.Adj u4.1 u6.1 := by simp [u4, u6, figOneGraph]
        have hz := hzero u4.1 u6.1 hadj46 (hpos_edge hadj46 h64)
        rwa [extendZero_apply_coe, extendZero_apply_coe, hg6] at hz
    ext ⟨u, hu⟩; fin_cases u
    · exact absurd (by simp [figOneBoundary]) hu
    · exact hg1
    · exact hg2
    · exact hg3
    · exact hg4
    · exact hg5
    · exact hg6
    · exact absurd (by simp [figOneBoundary]) hu
  set lam₀ := weightedEigenvalue figOneGraph figOneBoundary ω μ ν 0
  obtain ⟨g₀, _, hg₀_eig, hg₀_norm, hg₀_ray⟩ :=
    exists_minimizer_weightedEigenvalue_zero figOneGraph figOneBoundary hω.symm hμ_nn hν_nn hν_ne
  have hlam₀_pos : 0 < lam₀ := by
    change 0 < weightedEigenvalue figOneGraph figOneBoundary ω μ ν 0
    rw [← hg₀_ray, weightedRayleigh_def, hg₀_norm, div_one]
    exact hgrad_pos g₀ hg₀_eig.ne_zero
  have hμ_rev : ∀ (a b : Fin 8) (hadj : figOneGraph.Adj a b),
      μ ⟨s(a.rev, b.rev), figOneGraph.mem_edgeSet.mpr ((figOneGraph_adj_rev a b).mpr hadj)⟩ =
        μ ⟨s(a, b), figOneGraph.mem_edgeSet.mpr hadj⟩ := fun a b hadj ↦ by
    change inducedEdgeMeasure figOneGraph figOneBoundary ω p f₁ _ =
      inducedEdgeMeasure figOneGraph figOneBoundary ω p f₁ _
    rw [inducedEdgeMeasure_def, inducedEdgeMeasure_def,
      edgeGradAbs_mk_of_pos figOneGraph figOneBoundary hω f₁ ((figOneGraph_adj_rev a b).mpr hadj),
      edgeGradAbs_mk_of_pos figOneGraph figOneBoundary hω f₁ hadj]
    have hf_rev' : ∀ z : Fin 8, extendZero figOneBoundary f₁ z.rev =
        extendZero figOneBoundary f₁ z := fun z ↦ by
      by_cases hz : z ∈ figOneBoundary
      · simp [hz, (figOneBoundary_rev z).mpr hz]
      · have hrz : z.rev ∉ figOneBoundary := fun h ↦ hz ((figOneBoundary_rev z).mp h)
        rw [extendZero_apply_notMem _ hrz, extendZero_apply_notMem _ hz]
        exact hf_symm ⟨z, hz⟩
    simp [ω, hf_rev']
  let gL : InternalNode figOneBoundary → ℝ := fun u ↦ if u.1.1 ≤ 3 then g₀ u else 0
  let gR : InternalNode figOneBoundary → ℝ := fun u ↦ if 4 ≤ u.1.1 then g₀ u else 0
  have hsplit_lap : ∀ u : InternalNode figOneBoundary,
      weightedLaplacian figOneGraph figOneBoundary ω μ gL u =
        (if u.1.1 ≤ 3 then weightedLaplacian figOneGraph figOneBoundary ω μ g₀ u else 0) ∧
      weightedLaplacian figOneGraph figOneBoundary ω μ gR u =
        (if 4 ≤ u.1.1 then weightedLaplacian figOneGraph figOneBoundary ω μ g₀ u else 0) := by
    intro ⟨u, hu⟩
    have hexL : ∀ v : Fin 8, extendZero figOneBoundary gL v =
        if v.1 ≤ 3 then extendZero figOneBoundary g₀ v else 0 := fun v ↦ by
      by_cases hv : v ∈ figOneBoundary
      · simp [hv]
      · simp [extendZero_apply_notMem, hv, gL]
    have hexR : ∀ v : Fin 8, extendZero figOneBoundary gR v =
        if 4 ≤ v.1 then extendZero figOneBoundary g₀ v else 0 := fun v ↦ by
      by_cases hv : v ∈ figOneBoundary
      · simp [hv]
      · simp [extendZero_apply_notMem, hv, gR]
    have hno_cross : ∀ (a b : Fin 8) (hab : figOneGraph.Adj a b),
        (a.1 ≤ 3 ↔ 4 ≤ b.1) →
        μ ⟨s(a, b), figOneGraph.mem_edgeSet.mpr hab⟩ = 0 := fun a b hab hcross ↦ by
      have heq : (⟨s(a, b), figOneGraph.mem_edgeSet.mpr hab⟩ : figOneGraph.edgeSet) =
          ⟨s(3, 4), figOneGraph.mem_edgeSet.mpr (by decide)⟩ :=
        Subtype.ext (figOneGraph_cross_eq hab hcross)
      rw [heq, hμ34]
    have hsum_L : (∑ v : Fin 8, if h : figOneGraph.Adj u v then
        μ ⟨s(u, v), figOneGraph.mem_edgeSet.mpr h⟩ * (ω u v) ^ 2 *
          (extendZero figOneBoundary gL u - extendZero figOneBoundary gL v) else 0) =
        if u.1 ≤ 3 then ∑ v : Fin 8, if h : figOneGraph.Adj u v then
          μ ⟨s(u, v), figOneGraph.mem_edgeSet.mpr h⟩ * (ω u v) ^ 2 *
            (extendZero figOneBoundary g₀ u - extendZero figOneBoundary g₀ v) else 0 else 0 := by
      split_ifs with hu3
      · refine Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs with hadj
        · rw [hexL u, hexL v, ite_eq_left_iff.mpr fun h ↦ absurd hu3 h]
          by_cases hv3 : v.1 ≤ 3
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hv3 h]
          · have hμ0 : μ ⟨s(u, v), figOneGraph.mem_edgeSet.mpr hadj⟩ = 0 :=
              hno_cross u v hadj (by constructor <;> intro <;> omega)
            rw [hμ0]; ring
        · rfl
      · refine Finset.sum_eq_zero fun v _ ↦ ?_
        split_ifs with hadj
        · rw [hexL u, hexL v, ite_eq_right_iff.mpr fun h ↦ absurd h hu3]
          by_cases hv3 : v.1 ≤ 3
          · have hμ0 : μ ⟨s(u, v), figOneGraph.mem_edgeSet.mpr hadj⟩ = 0 :=
              hno_cross u v hadj (by constructor <;> intro <;> omega)
            rw [hμ0]; ring
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv3]; ring
        · rfl
    have hsum_R : (∑ v : Fin 8, if h : figOneGraph.Adj u v then
        μ ⟨s(u, v), figOneGraph.mem_edgeSet.mpr h⟩ * (ω u v) ^ 2 *
          (extendZero figOneBoundary gR u - extendZero figOneBoundary gR v) else 0) =
        if 4 ≤ u.1 then ∑ v : Fin 8, if h : figOneGraph.Adj u v then
          μ ⟨s(u, v), figOneGraph.mem_edgeSet.mpr h⟩ * (ω u v) ^ 2 *
            (extendZero figOneBoundary g₀ u - extendZero figOneBoundary g₀ v) else 0 else 0 := by
      split_ifs with hu4
      · refine Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs with hadj
        · rw [hexR u, hexR v, ite_eq_left_iff.mpr fun h ↦ absurd hu4 h]
          by_cases hv4 : 4 ≤ v.1
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hv4 h]
          · have hμ0 : μ ⟨s(u, v), figOneGraph.mem_edgeSet.mpr hadj⟩ = 0 :=
              hno_cross u v hadj (by constructor <;> intro <;> omega)
            rw [hμ0]; ring
        · rfl
      · refine Finset.sum_eq_zero fun v _ ↦ ?_
        split_ifs with hadj
        · rw [hexR u, hexR v, ite_eq_right_iff.mpr fun h ↦ absurd h hu4]
          by_cases hv4 : 4 ≤ v.1
          · have hμ0 : μ ⟨s(u, v), figOneGraph.mem_edgeSet.mpr hadj⟩ = 0 :=
              hno_cross u v hadj (by constructor <;> intro <;> omega)
            rw [hμ0]; ring
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv4]; ring
        · rfl
    exact ⟨by simpa [weightedLaplacian_def] using hsum_L,
      by simpa [weightedLaplacian_def] using hsum_R⟩
  have hgLR' : gL + gR = g₀ := funext fun u ↦ by
    change gL u + gR u = g₀ u
    dsimp only [gL, gR]; by_cases h : u.1.1 ≤ 3
    · have h4 : ¬ 4 ≤ u.1.1 := by omega
      simp [h, h4]
    · have h4 : 4 ≤ u.1.1 := by omega
      simp [h, h4]
  have hL_eig_eq : ∀ u, weightedLaplacian figOneGraph figOneBoundary ω μ gL u =
      lam₀ * ν u * gL u := fun u ↦ by
    rw [(hsplit_lap u).1]; dsimp [gL]; split_ifs with h
    · exact hg₀_eig.eq u
    · ring
  have hR_eig_eq : ∀ u, weightedLaplacian figOneGraph figOneBoundary ω μ gR u =
      lam₀ * ν u * gR u := fun u ↦ by
    rw [(hsplit_lap u).2]; dsimp [gR]; split_ifs with h
    · exact hg₀_eig.eq u
    · ring
  have hlap_rev : ∀ (ψ : InternalNode figOneBoundary → ℝ)
      (hψ : ∀ u, weightedLaplacian figOneGraph figOneBoundary ω μ ψ u = lam₀ * ν u * ψ u)
      (u : InternalNode figOneBoundary),
      weightedLaplacian figOneGraph figOneBoundary ω μ (fun w ↦ ψ (revNode w)) u =
        lam₀ * ν u * ψ (revNode u) := fun ψ hψ u ↦ by
    let ψ_rev : InternalNode figOneBoundary → ℝ := fun w ↦ ψ (revNode w)
    have hex : ∀ v : Fin 8, extendZero figOneBoundary ψ_rev v =
        extendZero figOneBoundary ψ v.rev := fun v ↦ by
      by_cases hv : v ∈ figOneBoundary
      · simp [hv, (figOneBoundary_rev v).mpr hv]
      · have hrz : v.rev ∉ figOneBoundary := fun h ↦ hv ((figOneBoundary_rev v).mp h)
        simp [extendZero_apply_notMem, hv, hrz, ψ_rev, revNode]
    rw [weightedLaplacian_def]
    have hsum :
        (∑ v : Fin 8, if h : figOneGraph.Adj u.1 v then
          μ ⟨s(u.1, v), figOneGraph.mem_edgeSet.mpr h⟩ * (ω u.1 v) ^ 2 *
            (extendZero figOneBoundary ψ_rev u.1 - extendZero figOneBoundary ψ_rev v)
          else 0) =
        ∑ v : Fin 8, if h : figOneGraph.Adj u.1.rev v then
          μ ⟨s(u.1.rev, v), figOneGraph.mem_edgeSet.mpr h⟩ * (ω u.1.rev v) ^ 2 *
            (extendZero figOneBoundary ψ u.1.rev - extendZero figOneBoundary ψ v)
          else 0 :=
      Fintype.sum_equiv revEquiv _ _ fun v ↦ by
        have hrv : revEquiv v = v.rev := rfl
        simp only [hrv]
        by_cases hadj : figOneGraph.Adj u.1 v
        · have hadj' := (figOneGraph_adj_rev u.1 v).mpr hadj
          simp only [hadj, hadj', ↓reduceDIte, hex, ω]
          rw [hμ_rev u.1 v hadj]
        · have hadj' : ¬ figOneGraph.Adj u.1.rev v.rev := by rwa [figOneGraph_adj_rev]
          simp [hadj, hadj']
    rw [hsum]; simpa [weightedLaplacian_def, ν] using hψ (revNode u)
  obtain ⟨φ₁, hφ₁_ne, hφ₁_eq, hφ₁_supp⟩ : ∃ φ₁ : InternalNode figOneBoundary → ℝ, φ₁ ≠ 0 ∧
      (∀ u, weightedLaplacian figOneGraph figOneBoundary ω μ φ₁ u = lam₀ * ν u * φ₁ u) ∧
      (∀ u, 4 ≤ u.1.1 → φ₁ u = 0) := by
    by_cases hL0 : gL = 0
    · have hR_ne : gR ≠ 0 := fun h0 ↦ hg₀_eig.ne_zero (by rw [← hgLR', hL0, h0, add_zero])
      let φ₁ : InternalNode figOneBoundary → ℝ := fun u ↦ gR (revNode u)
      refine ⟨φ₁, fun h0 ↦ hR_ne (funext fun u ↦ by
        have := congrFun h0 (revNode u); simpa [φ₁, hrev_inv] using this),
        hlap_rev gR hR_eig_eq, fun u hu ↦ ?_⟩
      dsimp [φ₁, gR]; rw [ite_eq_right_iff]; intro hle
      have := hrev_val u; omega
    · exact ⟨gL, hL0, hL_eig_eq, fun u hu ↦ by dsimp [gL]; rw [ite_eq_right_iff]; intro h; omega⟩
  let φ₂ : InternalNode figOneBoundary → ℝ := fun u ↦ φ₁ (revNode u)
  have hφ₂_eq : ∀ u, weightedLaplacian figOneGraph figOneBoundary ω μ φ₂ u = lam₀ * ν u * φ₂ u :=
    hlap_rev φ₁ hφ₁_eq
  have hφ₂_supp : ∀ u, u.1.1 ≤ 3 → φ₂ u = 0 := fun u hu ↦ hφ₁_supp (revNode u) (by
    have := hrev_val u; omega)
  have hli : LinearIndependent ℝ ![φ₁, φ₂] := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
    rw [Fin.sum_univ_two] at hc
    have h1 : ∀ u, u.1.1 ≤ 3 → c 0 * φ₁ u = 0 := fun u hu ↦ by
      have hu' := congrFun hc u
      change c 0 * φ₁ u + c 1 * φ₂ u = 0 at hu'
      rw [hφ₂_supp u hu, mul_zero, add_zero] at hu'; exact hu'
    have h1_all : ∀ u, c 0 * φ₁ u = 0 := fun u ↦ by
      by_cases hu : u.1.1 ≤ 3
      · exact h1 u hu
      · rw [hφ₁_supp u (by omega), mul_zero]
    obtain ⟨u₁, hu₁⟩ := Function.ne_iff.mp hφ₁_ne
    have hc0 : c 0 = 0 := (mul_eq_zero.mp (h1_all u₁)).resolve_right hu₁
    have hc1 : c 1 = 0 := by
      have hu' := congrFun hc (revNode u₁)
      change c 0 * φ₁ (revNode u₁) + c 1 * φ₂ (revNode u₁) = 0 at hu'
      rw [hc0, zero_mul, zero_add, show φ₂ (revNode u₁) = φ₁ u₁ by simp [φ₂, hrev_inv]] at hu'
      exact (mul_eq_zero.mp hu').resolve_right hu₁
    intro i; fin_cases i <;> assumption
  have hmult_ge : 2 ≤ weightedMultiplicity figOneGraph figOneBoundary ω μ ν lam₀ := by
    have hsub : Submodule.span ℝ (Set.range ![φ₁, φ₂]) ≤
        weightedEigenspace figOneGraph figOneBoundary ω μ ν lam₀ := Submodule.span_le.mpr <| by
      rintro _ ⟨i, rfl⟩; fin_cases i
      · exact (mem_weightedEigenspace_iff ..).mpr fun u ↦ by simpa [mul_assoc] using hφ₁_eq u
      · exact (mem_weightedEigenspace_iff ..).mpr fun u ↦ by simpa [mul_assoc] using hφ₂_eq u
    have hfr := Submodule.finrank_mono hsub
    rw [finrank_span_eq_card hli, Fintype.card_fin, ← weightedMultiplicity_def] at hfr
    exact hfr
  have hk_card : 0 < Fintype.card (InternalNode figOneBoundary) :=
    Fintype.card_pos_iff.mpr ⟨u3⟩
  have hres0 : resolventEigenvalue figOneGraph figOneBoundary ω μ ν 0 < 1 := by
    have htot := finrank_wellDefinedSubspace_add_degenerateKer figOneGraph figOneBoundary ω μ ν
    rw [hker, finrank_bot, add_zero] at htot
    obtain ⟨r₀, _, _, e_inf, hf_b_spec, _, _, _, he_b_spec, he_grad, _, _, _⟩ :=
      exists_simultaneous_spectral_basis figOneGraph figOneBoundary hω.symm hμ_nn hν_nn
    have hr0 : 0 < r₀ := by
      by_contra h0; have hr_eq : r₀ = 0 := by omega
      let j₀ : Fin (Module.finrank ℝ (wellDefinedSubspace figOneGraph figOneBoundary ω μ ν) - r₀) :=
        ⟨0, by omega⟩
      have hnb := ((weightedNodeBilin_self figOneBoundary ν (e_inf j₀)).symm.trans
        ((he_b_spec j₀).2.2.2 (e_inf j₀)))
      have he0 : e_inf j₀ = 0 := funext fun u ↦ by
        have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦
          mul_nonneg ((isNonnegNodeWeight_iff figOneBoundary ν).mp hν_nn v)
            (sq_nonneg (e_inf j₀ v))).mp
          ((weightedNodeNormSq_eq_sum figOneBoundary ν _).symm.trans hnb) u (Finset.mem_univ u)
        simpa [ν] using hsq
      have hg1 := he_grad j₀ j₀
      simp [he0] at hg1
    exact (hf_b_spec ⟨0, hr0⟩).2.1
  refine ⟨h34, hμ34, hker, hlam₀_pos, hmult_ge, fun hdiff ↦ ?_⟩
  have h1 := (differentiableWithinAt_energyFunctional_iff_simple figOneGraph figOneBoundary
    hω.symm hp hμ_nn hν_nn hker hk_card hres0 hlam₀_pos).mp hdiff
  linarith

end FigureOne

end Papers.arxiv_2405_07056
