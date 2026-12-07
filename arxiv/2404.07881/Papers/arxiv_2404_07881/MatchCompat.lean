module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881v2, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07881.AsymptoticJointMoments
public import Papers.arxiv_2404_07881.HermiteMatchings

import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Tree Connectivity and Fiberwise Compatible Matchings

Helper lemmas supporting the joint moment analysis in Appendix B.1 (`app-classification.tex`):

- Connectivity of non-root vertices in one-branch trees (`oneBranchTree_nonRoot_connected`).
- Fiberwise compatible perfect matchings (`MatchCompat`) and product-of-moments evaluation
  (`matchCompat_sum_prod`).
- Shifted falling factorial bounds (`descFactorial_shift_lower`, `descFactorial_shift_upper`) and
  diagram isomorphism counting (`vectorDiagram_iso_autCard`, `scalarDiagram_iso_autCard`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2404_07881

theorem wignerMomentBound_le_one_add {μ μ₀ : Measure ℝ}
    (hsubμ : IsSubgaussianDist μ) (hsubμ₀ : IsSubgaussianDist μ₀) {a b : ℕ} (hab : a ≤ b) :
    wignerMomentBound μ μ₀ a ≤ 1 + wignerMomentBound μ μ₀ b := by
  have h1 : ∀ (ν : Measure ℝ), IsSubgaussianDist ν →
      ∫ x : ℝ, |x| ^ a ∂ν ≤ 1 + ∫ x : ℝ, |x| ^ b ∂ν := fun ν hν ↦ by
    have : IsProbabilityMeasure ν := hν.1
    have ha := (hν.2.choose_spec.2 a).1
    have hb := (hν.2.choose_spec.2 b).1
    calc ∫ x : ℝ, |x| ^ a ∂ν
      _ ≤ ∫ x : ℝ, (1 + |x| ^ b) ∂ν := by
          refine integral_mono ha ((integrable_const 1).add hb) fun x ↦ ?_
          rcases le_or_gt |x| 1 with hx | hx
          · have : |x| ^ a ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
            linarith [pow_nonneg (abs_nonneg x) b]
          · have : |x| ^ a ≤ |x| ^ b := pow_le_pow_right₀ hx.le hab
            linarith
      _ = 1 + ∫ x : ℝ, |x| ^ b ∂ν := by
          rw [integral_add (integrable_const 1) hb, integral_const, probReal_univ, one_smul]
  dsimp only [wignerMomentBound_eq]
  exact max_le ((h1 μ hsubμ).trans (by gcongr; exact le_max_left _ _))
    ((h1 μ₀ hsubμ₀).trans (by gcongr; exact le_max_right _ _))

theorem scalarTree_two_le_numVerts {b : ScalarDiagram} (hb : b.IsTree) :
    2 ≤ b.numVerts := by
  have ⟨_, hpos⟩ := hb.edges1_card_add_one
  obtain ⟨e, he, _⟩ := b.no_isolated ⟨0, hpos⟩
  have he1 : e ∈ b.edges1 := by
    rcases Multiset.mem_add.mp he with h1 | h2
    · exact h1
    · rw [hb.1.1] at h2; exact False.elim (Multiset.notMem_zero _ h2)
  induction e using Sym2.ind with | _ u v =>
  have huv : u ≠ v := fun hEq ↦ hb.1.2.2 s(u, v) he1 (by rw [hEq]; exact Sym2.mk_isDiag_iff.mpr rfl)
  have h1 : 1 < Fintype.card (Fin b.numVerts) := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
  simp only [Fintype.card_fin] at h1
  omega

theorem oneBranchTree_one_le_numNonRoot {a : VectorDiagram} (ha : a.IsOneBranchTree) :
    1 ≤ a.numNonRoot := by
  have hdeg : a.underlyingGraph.degree 0 = 1 := ha.2
  have hpos : 0 < a.underlyingGraph.degree 0 := by omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  have hadj : a.underlyingGraph.Adj 0 v := (SimpleGraph.mem_neighborFinset _ _ _).mp hv
  obtain ⟨u, rfl⟩ := Fin.exists_succ_eq.mpr hadj.ne.symm
  exact Nat.lt_of_le_of_lt (Nat.zero_le u.1) u.2

theorem oneBranchTree_unique_rootNeighbor {a : VectorDiagram} (ha : a.IsOneBranchTree) :
    ∃! u₀ : Fin a.numNonRoot, a.underlyingGraph.Adj 0 u₀.succ := by
  have hcard : (a.underlyingGraph.neighborFinset 0).card = 1 := ha.2
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
  have hadj : a.underlyingGraph.Adj 0 w :=
    (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hw]; simp)
  obtain ⟨u₀, rfl⟩ := Fin.exists_succ_eq.mpr hadj.ne.symm
  refine ⟨u₀, hadj, fun v hv ↦ ?_⟩
  have hv_mem : v.succ ∈ a.underlyingGraph.neighborFinset 0 :=
    (SimpleGraph.mem_neighborFinset _ _ _).mpr hv
  rw [hw, Finset.mem_singleton] at hv_mem
  exact Fin.succ_inj.mp hv_mem

theorem oneBranchTree_nonRoot_connected {a : VectorDiagram} (ha : a.IsOneBranchTree)
    (x y : Fin a.numNonRoot) :
    Relation.ReflTransGen
      (fun u v : Fin a.numNonRoot ↦ a.underlyingGraph.Adj u.succ v.succ) x y := by
  classical
  obtain ⟨u₀, hu₀⟩ := oneBranchTree_unique_rootNeighbor ha
  have hreach : ∀ z : Fin a.numNonRoot,
      Relation.ReflTransGen (fun u v : Fin a.numNonRoot ↦ a.underlyingGraph.Adj u.succ v.succ)
        u₀ z := by
    intro z
    obtain ⟨p, hp⟩ := ha.1.2.connected.exists_isPath 0 z.succ
    cases p with
    | @cons _ w _ h0w q =>
      obtain ⟨u, rfl⟩ := Fin.exists_succ_eq.mpr h0w.ne.symm
      have hu_eq : u = u₀ := hu₀.2 u h0w
      subst hu_eq
      have h0not : 0 ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
      clear hp h0w
      have hwalk : ∀ {v₁ v₂ : Fin (a.numNonRoot + 1)} (q' : a.underlyingGraph.Walk v₁ v₂),
          0 ∉ q'.support →
          ∀ (a₁ a₂ : Fin a.numNonRoot), v₁ = a₁.succ → v₂ = a₂.succ →
            Relation.ReflTransGen
              (fun u v : Fin a.numNonRoot ↦ a.underlyingGraph.Adj u.succ v.succ) a₁ a₂ := by
        intro v₁ v₂ q'
        induction q' with
        | nil =>
          intro _ a₁ a₂ h1 h2
          rw [h1] at h2
          exact (Fin.succ_inj.mp h2) ▸ Relation.ReflTransGen.refl
        | @cons v₁ vmid v₂ hadj tail ih =>
          intro hnot a₁ a₂ h1 h2
          have hmid0 : vmid ≠ 0 := fun h0 ↦ hnot (by
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
            right; subst h0; exact SimpleGraph.Walk.start_mem_support tail)
          obtain ⟨amid, rfl⟩ := Fin.exists_succ_eq.mpr hmid0
          have htail0 : 0 ∉ tail.support := fun hm ↦ hnot (by
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
            exact Or.inr hm)
          have hstep : Relation.ReflTransGen
              (fun u v : Fin a.numNonRoot ↦ a.underlyingGraph.Adj u.succ v.succ) a₁ amid := by
            refine Relation.ReflTransGen.single ?_
            rw [← h1]; exact hadj
          exact hstep.trans (ih htail0 amid a₂ rfl h2)
      exact hwalk q h0not u z rfl rfl
  have hsym_rt : ∀ u₁ u₂ : Fin a.numNonRoot,
      Relation.ReflTransGen
        (fun u v : Fin a.numNonRoot ↦ a.underlyingGraph.Adj u.succ v.succ) u₁ u₂ →
      Relation.ReflTransGen
        (fun u v : Fin a.numNonRoot ↦ a.underlyingGraph.Adj u.succ v.succ) u₂ u₁ := by
    intro u₁ u₂ hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      exact (Relation.ReflTransGen.single
        (r := fun u v : Fin a.numNonRoot ↦ a.underlyingGraph.Adj u.succ v.succ) hbc.symm).trans ih
  exact (hsym_rt u₀ x (hreach x)).trans (hreach y)

theorem finset_card_eq_two_ordered {k : ℕ} (e : Finset (Fin k)) (he : e.card = 2) :
    ∃ a b : Fin k, a < b ∧ e = {a, b} := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · exact ⟨x, y, hlt, rfl⟩
  · exact ⟨y, x, hlt, Finset.pair_comm x y⟩

/-- Perfect matchings on `S` whose edges stay within the fibers of `c : α → β`. -/
abbrev MatchCompat {α β : Type*} [DecidableEq α] (S : Finset α) (c : α → β) : Type _ :=
  { M : PerfectMatching S // ∀ e ∈ M.edges, ∀ x ∈ e, ∀ y ∈ e, c x = c y }

private noncomputable def matchCompatFiberEquiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} (c : α → β) (b : β) :
    MatchCompat S c ≃
      MatchCompat (S.filter fun x ↦ c x ≠ b) c × PerfectMatching (S.filter fun x ↦ c x = b) where
  toFun M :=
    let Sb := S.filter fun x ↦ c x = b
    let Srem := S.filter fun x ↦ c x ≠ b
    let edgesB := M.1.edges.filter fun e ↦ ∀ x ∈ e, c x = b
    let edgesRem := M.1.edges.filter fun e ↦ ∀ x ∈ e, c x ≠ b
    have hdisj : Disjoint Srem Sb := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
    have hcover_split : ∀ (P : Finset (Finset α)), P ⊆ M.1.edges →
        (P.biUnion id).card = 2 * P.card := fun P hP ↦ by
      change (P.biUnion fun e ↦ e).card = 2 * P.card
      rw [Finset.card_biUnion (fun e₁ he₁ e₂ he₂ hne ↦
        M.1.disjoint_edges e₁ (hP he₁) e₂ (hP he₂) hne)]
      have hconst : ∀ e ∈ P, e.card = 2 := fun e he ↦ M.1.card_eq_two e (hP he)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    have hMB_sub : edgesB.biUnion id ⊆ Sb := by
      intro x hx
      obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
      have heM := (Finset.mem_filter.mp he).1
      have hcov : e ⊆ M.1.covered := Finset.subset_biUnion_of_mem id heM
      rw [M.1.covered_eq] at hcov
      exact Finset.mem_filter.mpr ⟨hcov hxe, (Finset.mem_filter.mp he).2 x hxe⟩
    have hMRem_sub : edgesRem.biUnion id ⊆ Srem := by
      intro x hx
      obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
      have heM := (Finset.mem_filter.mp he).1
      have hcov : e ⊆ M.1.covered := Finset.subset_biUnion_of_mem id heM
      rw [M.1.covered_eq] at hcov
      exact Finset.mem_filter.mpr ⟨hcov hxe, (Finset.mem_filter.mp he).2 x hxe⟩
    have hpart_edges : M.1.edges = edgesRem ∪ edgesB := by
      ext e; simp only [edgesRem, edgesB, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun heM ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      obtain ⟨x, y, _, he_eq⟩ := Finset.card_eq_two.mp (M.1.card_eq_two e heM)
      have hx_e : x ∈ e := by rw [he_eq]; simp
      have hy_e : y ∈ e := by rw [he_eq]; simp
      have hce := M.2 e heM x hx_e y hy_e
      have hz_xy : ∀ z ∈ e, z = x ∨ z = y := fun z hz ↦ by
        rw [he_eq] at hz; simpa only [Finset.mem_insert, Finset.mem_singleton] using hz
      by_cases hx : c x = b
      · exact Or.inr ⟨heM, fun z hz ↦ (hz_xy z hz).elim (fun h ↦ h ▸ hx)
          (fun h ↦ h ▸ hce.symm.trans hx)⟩
      · exact Or.inl ⟨heM, fun z hz ↦ (hz_xy z hz).elim (fun h ↦ h ▸ hx)
          (fun h h' ↦ hx (hce.trans (h ▸ h')))⟩
    have hdisj_e : Disjoint edgesRem edgesB := by
      refine Finset.disjoint_filter.mpr fun e he h1 h2 ↦ ?_
      obtain ⟨x, _, _, he_eq⟩ := Finset.card_eq_two.mp (M.1.card_eq_two e he)
      have hx_e : x ∈ e := by rw [he_eq]; simp
      exact h1 x hx_e (h2 x hx_e)
    have hcards : (edgesRem.biUnion id).card + (edgesB.biUnion id).card = S.card := by
      rw [hcover_split edgesRem (Finset.filter_subset _ _),
        hcover_split edgesB (Finset.filter_subset _ _),
        ← mul_add, ← Finset.card_union_of_disjoint hdisj_e, ← hpart_edges, M.1.two_mul_card]
    have hS_union : Srem ∪ Sb = S := by
      ext x; simp only [Srem, Sb, Finset.mem_union, Finset.mem_filter]; tauto
    have hScard : Srem.card + Sb.card = S.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hS_union]
    have hB_cov : edgesB.biUnion id = Sb := Finset.eq_of_subset_of_card_le hMB_sub (by
      have := Finset.card_le_card hMRem_sub; omega)
    have hRem_cov : edgesRem.biUnion id = Srem := Finset.eq_of_subset_of_card_le hMRem_sub (by
      have := Finset.card_le_card hMB_sub; omega)
    (⟨{ edges := edgesRem
        subset_ground := fun e he x hx ↦ hMRem_sub (Finset.mem_biUnion.mpr ⟨e, he, hx⟩)
        card_eq_two := fun e he ↦ M.1.card_eq_two e (Finset.mem_filter.mp he).1
        disjoint_edges := fun e₁ h₁ e₂ h₂ hne ↦
          M.1.disjoint_edges e₁ (Finset.mem_filter.mp h₁).1 e₂ (Finset.mem_filter.mp h₂).1 hne
        covered_eq := hRem_cov },
      fun e he x hx y hy ↦ M.2 e (Finset.mem_filter.mp he).1 x hx y hy⟩,
     { edges := edgesB
       subset_ground := fun e he x hx ↦ hMB_sub (Finset.mem_biUnion.mpr ⟨e, he, hx⟩)
       card_eq_two := fun e he ↦ M.1.card_eq_two e (Finset.mem_filter.mp he).1
       disjoint_edges := fun e₁ h₁ e₂ h₂ hne ↦
         M.1.disjoint_edges e₁ (Finset.mem_filter.mp h₁).1 e₂ (Finset.mem_filter.mp h₂).1 hne
       covered_eq := hB_cov })
  invFun p :=
    have hsubRem : S.filter (fun x ↦ c x ≠ b) ⊆ S := Finset.filter_subset _ _
    have hsubB : S.filter (fun x ↦ c x = b) ⊆ S := Finset.filter_subset _ _
    have hdisj : Disjoint (p.1.1.edges) (p.2.edges) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨x, _, _, hxy⟩ := Finset.card_eq_two.mp (p.1.1.card_eq_two e he1)
      have hx_e : x ∈ e := by rw [hxy]; simp
      have hx1 : x ∈ S.filter (fun z ↦ c z ≠ b) := p.1.1.subset_ground e he1 hx_e
      have hx2 : x ∈ S.filter (fun z ↦ c z = b) := p.2.subset_ground e he2 hx_e
      exact (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
    ⟨{ edges := p.1.1.edges ∪ p.2.edges
       subset_ground := fun e he ↦
         (Finset.mem_union.mp he).elim (fun h ↦ (p.1.1.subset_ground e h).trans hsubRem)
           (fun h ↦ (p.2.subset_ground e h).trans hsubB)
       card_eq_two := fun e he ↦
         (Finset.mem_union.mp he).elim (p.1.1.card_eq_two e) (p.2.card_eq_two e)
       disjoint_edges := fun e₁ h₁ e₂ h₂ hne ↦ by
         rcases Finset.mem_union.mp h₁ with h₁ | h₁ <;>
           rcases Finset.mem_union.mp h₂ with h₂ | h₂
         · exact p.1.1.disjoint_edges e₁ h₁ e₂ h₂ hne
         · rw [Finset.disjoint_left]; intro x hx1 hx2
           have h1 := (Finset.mem_filter.mp (p.1.1.subset_ground e₁ h₁ hx1)).2
           have h2 := (Finset.mem_filter.mp (p.2.subset_ground e₂ h₂ hx2)).2
           exact h1 h2
         · rw [Finset.disjoint_left]; intro x hx1 hx2
           have h1 := (Finset.mem_filter.mp (p.2.subset_ground e₁ h₁ hx1)).2
           have h2 := (Finset.mem_filter.mp (p.1.1.subset_ground e₂ h₂ hx2)).2
           exact h2 h1
         · exact p.2.disjoint_edges e₁ h₁ e₂ h₂ hne
       covered_eq := by
         change (p.1.1.edges ∪ p.2.edges).biUnion id = S
         rw [Finset.union_biUnion]
         change p.1.1.covered ∪ p.2.covered = S
         rw [p.1.1.covered_eq, p.2.covered_eq]
         ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto },
     fun e he x hx y hy ↦ by
       rcases Finset.mem_union.mp he with h₁ | h₂
       · exact p.1.2 e h₁ x hx y hy
       · have hxb := (Finset.mem_filter.mp (p.2.subset_ground e h₂ hx)).2
         have hyb := (Finset.mem_filter.mp (p.2.subset_ground e h₂ hy)).2
         exact hxb.trans hyb.symm⟩
  left_inv M := by
    apply Subtype.ext; apply PerfectMatching.ext
    ext e
    simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun heM ↦ ?_⟩
    obtain ⟨x, y, _, he_eq⟩ := Finset.card_eq_two.mp (M.1.card_eq_two e heM)
    have hx_e : x ∈ e := by rw [he_eq]; simp
    have hy_e : y ∈ e := by rw [he_eq]; simp
    have hce := M.2 e heM x hx_e y hy_e
    have hz_xy : ∀ z ∈ e, z = x ∨ z = y := fun z hz ↦ by
      rw [he_eq] at hz; simpa only [Finset.mem_insert, Finset.mem_singleton] using hz
    by_cases hx : c x = b
    · exact Or.inr ⟨heM, fun z hz ↦ (hz_xy z hz).elim (fun h ↦ h ▸ hx)
        (fun h ↦ h ▸ hce.symm.trans hx)⟩
    · exact Or.inl ⟨heM, fun z hz ↦ (hz_xy z hz).elim (fun h ↦ h ▸ hx)
        (fun h h' ↦ hx (hce.trans (h ▸ h')))⟩
  right_inv p := by
    refine Prod.ext (Subtype.ext (PerfectMatching.ext (Finset.ext fun e ↦ ?_)))
      (PerfectMatching.ext (Finset.ext fun e ↦ ?_))
    · change e ∈ (p.1.1.edges ∪ p.2.edges).filter (fun e ↦ ∀ x ∈ e, c x ≠ b) ↔ e ∈ p.1.1.edges
      simp only [Finset.mem_filter, Finset.mem_union]
      refine ⟨fun h ↦ ?_, fun h ↦ ⟨Or.inl h, fun x hx ↦
        (Finset.mem_filter.mp (p.1.1.subset_ground e h hx)).2⟩⟩
      rcases h with ⟨h₁ | h₂, hall⟩
      · exact h₁
      · obtain ⟨x, _, _, hxy⟩ := Finset.card_eq_two.mp (p.2.card_eq_two e h₂)
        have hx : x ∈ e := by rw [hxy]; simp
        exact False.elim (hall x hx (Finset.mem_filter.mp (p.2.subset_ground e h₂ hx)).2)
    · change e ∈ (p.1.1.edges ∪ p.2.edges).filter (fun e ↦ ∀ x ∈ e, c x = b) ↔ e ∈ p.2.edges
      simp only [Finset.mem_filter, Finset.mem_union]
      refine ⟨fun h ↦ ?_, fun h ↦ ⟨Or.inr h, fun x hx ↦
        (Finset.mem_filter.mp (p.2.subset_ground e h hx)).2⟩⟩
      rcases h with ⟨h₁ | h₂, hall⟩
      · obtain ⟨x, _, _, hxy⟩ := Finset.card_eq_two.mp (p.1.1.card_eq_two e h₁)
        have hx : x ∈ e := by rw [hxy]; simp
        exact False.elim ((Finset.mem_filter.mp (p.1.1.subset_ground e h₁ hx)).2 (hall x hx))
      · exact h₂

/-- Weight of a monochromatic matching edge determined by the color of an element. -/
@[expose] def edgeWeightByColor {α β : Type*} (c : α → β) (v : β → ℝ)
    (e : Finset α) : ℝ :=
  if h : e.Nonempty then v (c h.choose) else 1

theorem edgeWeightByColor_eq {α β : Type*} {c : α → β} (v : β → ℝ)
    {e : Finset α} (x : α) (hx : x ∈ e) (hcompat : ∀ a ∈ e, ∀ b ∈ e, c a = c b) :
    edgeWeightByColor c v e = v (c x) := by
  have hne : e.Nonempty := ⟨x, hx⟩
  dsimp only [edgeWeightByColor]
  rw [dite_eq_left hne]
  exact congrArg v (hcompat hne.choose hne.choose_spec x hx)

/-- `edgeWeightByColor` is nonnegative whenever all color weights are nonnegative. -/
theorem edgeWeightByColor_nonneg {α β : Type*} (c : α → β) {v : β → ℝ}
    (hv : ∀ b, 0 ≤ v b) (e : Finset α) : 0 ≤ edgeWeightByColor c v e := by
  dsimp only [edgeWeightByColor]
  split_ifs
  · exact hv _
  · exact zero_le_one

private lemma perfectMatching_fiber_prod {α : Type*} [DecidableEq α] (S : Finset α) (w : ℝ) :
    (∑ _M : PerfectMatching S, w ^ (S.card / 2)) =
      (Fintype.card (PerfectMatching (Finset.univ : Finset (Fin S.card))) : ℝ) * w ^ (S.card / 2)
        := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  norm_cast
  have equivS := S.equivFin
  let emb : Fin S.card ↪ α := equivS.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hemb : (Finset.univ : Finset (Fin S.card)).map emb = S := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, emb, Function.Embedding.trans_apply,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (equivS.symm j).2, fun hx ↦ ⟨equivS ⟨x, hx⟩, by simp⟩⟩
  exact (Fintype.card_congr (perfectMatchingEquivOfEmb emb hemb)).symm

theorem matchCompat_sum_prod {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (c : α → β) (v : β → ℝ≥0) :
    (∑ M : MatchCompat S c, ∏ e ∈ M.1.edges, edgeWeightByColor c (fun b ↦ (v b : ℝ)) e) =
      ∏ b ∈ S.image c, ∫ z : ℝ, z ^ (S.filter fun x ↦ c x = b).card ∂gaussianReal 0 (v b) := by
  classical
  have hgen : ∀ (B : Finset β) (S' : Finset α),
      (∀ x ∈ S', c x ∈ B) →
      (∑ M : MatchCompat S' c, ∏ e ∈ M.1.edges, edgeWeightByColor c (fun b ↦ (v b : ℝ)) e) =
        ∏ b ∈ S'.image c,
          ∫ z : ℝ, z ^ (S'.filter fun x ↦ c x = b).card ∂gaussianReal 0 (v b) := by
    intro B
    induction B using Finset.induction_on with
    | empty =>
      intro S' hS'
      have hS0 : S' = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        Finset.notMem_empty _ (hS' x hx)
      subst hS0
      simp only [Finset.image_empty, Finset.prod_empty]
      have hcard1 : Fintype.card (MatchCompat (∅ : Finset α) c) = 1 := by
        rw [Fintype.card_eq_one_iff]
        let emp : PerfectMatching (∅ : Finset α) :=
          { edges := ∅
            subset_ground := fun _ h ↦ False.elim (Finset.notMem_empty _ h)
            card_eq_two := fun _ h ↦ False.elim (Finset.notMem_empty _ h)
            disjoint_edges := fun _ h ↦ False.elim (Finset.notMem_empty _ h)
            covered_eq := by ext x; simp [PartialMatching.covered_eq] }
        refine ⟨⟨emp, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩, fun M ↦ ?_⟩
        apply Subtype.ext; apply PerfectMatching.ext; ext e
        change e ∈ M.1.edges ↔ e ∈ (∅ : Finset _)
        simp only [Finset.notMem_empty, iff_false]
        intro he
        obtain ⟨x, _, _, he_eq⟩ := Finset.card_eq_two.mp (M.1.card_eq_two e he)
        have hx_e : x ∈ e := by rw [he_eq]; simp
        exact Finset.notMem_empty x (M.1.subset_ground e he hx_e)
      have huniv : ∀ M : MatchCompat (∅ : Finset α) c, M.1.edges = ∅ := fun M ↦ by
        ext e; simp only [Finset.notMem_empty, iff_false]
        intro he
        obtain ⟨x, _, _, he_eq⟩ := Finset.card_eq_two.mp (M.1.card_eq_two e he)
        have hx_e : x ∈ e := by rw [he_eq]; simp
        exact Finset.notMem_empty x (M.1.subset_ground e he hx_e)
      simp_rw [huniv, Finset.prod_empty]
      simp [hcard1]
    | @insert b₀ B hb₀ ih =>
      intro S' hS'
      let Srem := S'.filter fun x ↦ c x ≠ b₀
      let Sb := S'.filter fun x ↦ c x = b₀
      have hSrem_sub : ∀ x ∈ Srem, c x ∈ B := fun x hx ↦ by
        have hx' := Finset.mem_filter.mp hx
        rcases Finset.mem_insert.mp (hS' x hx'.1) with h | h
        · exact False.elim (hx'.2 h)
        · exact h
      have ih' := ih Srem hSrem_sub
      have hsplit_sum :
          (∑ M : MatchCompat S' c, ∏ e ∈ M.1.edges, edgeWeightByColor c (fun b ↦ (v b : ℝ)) e) =
          (∑ p : MatchCompat Srem c × PerfectMatching Sb,
            (∏ e ∈ p.1.1.edges, edgeWeightByColor c (fun b ↦ (v b : ℝ)) e) *
              (v b₀ : ℝ) ^ (Sb.card / 2)) := by
        refine Finset.sum_bij (fun M _ ↦ matchCompatFiberEquiv c b₀ M)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ (matchCompatFiberEquiv c b₀).injective h)
          (fun p _ ↦ ⟨(matchCompatFiberEquiv c b₀).symm p, Finset.mem_univ _, by simp⟩)
          (fun M _ ↦ ?_)
        let Mrem := (matchCompatFiberEquiv c b₀ M).1
        let MB := (matchCompatFiberEquiv c b₀ M).2
        have hM_edges : M.1.edges = Mrem.1.edges ∪ MB.edges := by
          ext e
          simp only [Mrem, MB, matchCompatFiberEquiv, Equiv.coe_fn_mk, Finset.mem_union,
            Finset.mem_filter]
          refine ⟨fun heM ↦ ?_, fun h ↦ h.elim And.left And.left⟩
          obtain ⟨x, y, _, he_eq⟩ := Finset.card_eq_two.mp (M.1.card_eq_two e heM)
          have hx_e : x ∈ e := he_eq ▸ by simp
          have hy_e : y ∈ e := he_eq ▸ by simp
          have hce := M.2 e heM x hx_e y hy_e
          have hmem : ∀ z ∈ e, z = x ∨ z = y := fun z hz ↦ by
            rw [he_eq] at hz; simpa only [Finset.mem_insert, Finset.mem_singleton] using hz
          by_cases hx : c x = b₀
          · exact Or.inr ⟨heM, fun z hz ↦ (hmem z hz).elim (fun h ↦ h ▸ hx)
              (fun h ↦ h ▸ hce.symm.trans hx)⟩
          · exact Or.inl ⟨heM, fun z hz ↦ (hmem z hz).elim (fun h ↦ h ▸ hx)
              (fun h h' ↦ hx (hce.trans (h ▸ h')))⟩
        have hdisj : Disjoint Mrem.1.edges MB.edges := by
          refine Finset.disjoint_filter.mpr fun e he h1 h2 ↦ ?_
          obtain ⟨x, _, _, he_eq⟩ := Finset.card_eq_two.mp (M.1.card_eq_two e he)
          have hx_e : x ∈ e := he_eq ▸ by simp
          exact h1 x hx_e (h2 x hx_e)
        rw [hM_edges, Finset.prod_union hdisj]
        congr 1
        have hconst : ∀ e ∈ MB.edges,
            edgeWeightByColor c (fun b ↦ (v b : ℝ)) e = (v b₀ : ℝ) := fun e he ↦ by
          obtain ⟨x, y, _, he_eq⟩ := Finset.card_eq_two.mp (MB.card_eq_two e he)
          have hx_e : x ∈ e := he_eq ▸ by simp
          have hy_e : y ∈ e := he_eq ▸ by simp
          have hx_c : c x = b₀ := (Finset.mem_filter.mp (MB.subset_ground e he hx_e)).2
          have hy_c : c y = b₀ := (Finset.mem_filter.mp (MB.subset_ground e he hy_e)).2
          have hmem : ∀ z ∈ e, z = x ∨ z = y := fun z hz ↦ by
            rw [he_eq] at hz; simpa only [Finset.mem_insert, Finset.mem_singleton] using hz
          have hc_eq := edgeWeightByColor_eq (c := c) (fun b ↦ (v b : ℝ)) x hx_e
            (fun a ha d hd ↦ by
              rcases hmem a ha with rfl | rfl <;> rcases hmem d hd with rfl | rfl <;>
                simp [hx_c, hy_c])
          rw [hc_eq, hx_c]
        rw [Finset.prod_congr rfl hconst, Finset.prod_const]
        have h2c : 2 * MB.edges.card = Sb.card := MB.two_mul_card
        have hcard_eq : MB.edges.card = Sb.card / 2 := by omega
        rw [hcard_eq]
      rw [hsplit_sum, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [ih', perfectMatching_fiber_prod Sb (v b₀ : ℝ)]
      by_cases hSb : Sb.Nonempty
      · have himg_eq : S'.image c = insert b₀ (Srem.image c) := by
          ext b; simp only [Finset.mem_image, Finset.mem_insert, Srem, Finset.mem_filter]
          constructor
          · rintro ⟨x, hx, rfl⟩
            by_cases h : c x = b₀
            · exact Or.inl h
            · exact Or.inr ⟨x, ⟨hx, h⟩, rfl⟩
          · rintro (rfl | ⟨x, ⟨hx, _⟩, rfl⟩)
            · obtain ⟨x, hx⟩ := hSb
              exact ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
            · exact ⟨x, hx, rfl⟩
        have hb_not : b₀ ∉ Srem.image c := by
          simp only [Finset.mem_image, Srem, Finset.mem_filter, not_exists, not_and]
          intro x ⟨_, hne⟩ hEq; exact hne hEq
        have hprod_Srem :
            (∏ b ∈ Srem.image c, ∫ z : ℝ, z ^ (Srem.filter fun x ↦ c x =
              b).card ∂gaussianReal 0 (v b)) =
            ∏ b ∈ Srem.image c, ∫ z : ℝ, z ^ (S'.filter fun x ↦ c x =
              b).card ∂gaussianReal 0 (v b) := by
          refine Finset.prod_congr rfl fun b hb ↦ ?_
          have hne : b ≠ b₀ := fun hEq ↦ hb_not (hEq ▸ hb)
          have heq : (Srem.filter fun x ↦ c x = b) = (S'.filter fun x ↦ c x = b) := by
            ext x; simp only [Srem, Finset.mem_filter]
            refine ⟨fun ⟨⟨hx, _⟩, h⟩ ↦ ⟨hx, h⟩, fun ⟨hx, h⟩ ↦ ⟨⟨hx, h.symm ▸ hne⟩, h⟩⟩
          rw [heq]
        rw [hprod_Srem, himg_eq, Finset.prod_insert hb_not, mul_comm]
        congr 1
        rw [integral_pow_gaussianReal_eq_card_perfectMatching (v b₀) Sb.card]
        rcases Nat.even_or_odd' Sb.card with ⟨m, hm | hm⟩
        · rw [hm, pow_mul, Real.sq_sqrt (NNReal.coe_nonneg _), Nat.mul_div_right _ (by omega)]
        · have h0 : Fintype.card (PerfectMatching (Finset.univ : Finset (Fin Sb.card))) = 0 :=
            card_perfectMatching_odd (by simpa using hm ▸ odd_two_mul_add_one m)
          rw [h0, Nat.cast_zero, zero_mul, zero_mul]
      · have hSb0 : Sb = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSb
        have hSrem_eq : Srem = S' := by
          ext x; simp only [Srem, Finset.mem_filter]
          refine ⟨And.left, fun hx ↦ ⟨hx, fun hEq ↦ hSb ⟨x, Finset.mem_filter.mpr ⟨hx, hEq⟩⟩⟩⟩
        rw [hSb0, hSrem_eq, Finset.card_empty]
        have hcard0 : Fintype.card (PerfectMatching (∅ : Finset (Fin 0))) = 1 := by
          rw [Fintype.card_eq_one_iff]
          refine ⟨{ toPartialMatching := PartialMatching.empty ∅
                    covered_eq := by ext x; simp [PartialMatching.covered_eq] }, fun M ↦ ?_⟩
          apply PerfectMatching.ext; ext e
          simp only [PartialMatching.edges_empty, Finset.notMem_empty, iff_false]
          intro he
          obtain ⟨x, _, _, he_eq⟩ := Finset.card_eq_two.mp (M.card_eq_two e he)
          exact Finset.notMem_empty x (M.subset_ground e he (he_eq ▸ by simp))
        simp [integral_pow_gaussianReal_eq_card_perfectMatching, hcard0]
  exact hgen (S.image c) S fun x hx ↦ Finset.mem_image_of_mem c hx

theorem descFactorial_shift_lower {n a k : ℕ} (hn : 0 < n) :
    1 - ((k * (a + k) : ℕ) : ℝ) / (n : ℝ) ≤
      (((n - a).descFactorial k : ℕ) : ℝ) / (n : ℝ) ^ k := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hlt : a + (k + 1) ≤ n
    · have hfac_eq : ((n - a - k : ℕ) : ℝ) / (n : ℝ) =
          1 - ((a + k : ℕ) : ℝ) / (n : ℝ) := by
        have hsub : n - a - k + (a + k) = n := by omega
        have hsubR : ((n - a - k : ℕ) : ℝ) + ((a + k : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hsub
        rw [show ((n - a - k : ℕ) : ℝ) = (n : ℝ) - ((a + k : ℕ) : ℝ) by linarith,
          sub_div, div_self hnR.ne']
      have hfac_nn : 0 ≤ 1 - ((a + k : ℕ) : ℝ) / (n : ℝ) := by
        rw [← hfac_eq]; positivity
      have hstep : ((n - a).descFactorial (k + 1) : ℝ) / (n : ℝ) ^ (k + 1) =
          (((n - a).descFactorial k : ℕ) : ℝ) / (n : ℝ) ^ k *
            (1 - ((a + k : ℕ) : ℝ) / (n : ℝ)) := by
        rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ, ← hfac_eq]
        ring
      rw [hstep]
      have hmul := mul_le_mul_of_nonneg_right ih hfac_nn
      have htri : 1 - (((k + 1) * (a + (k + 1)) : ℕ) : ℝ) / (n : ℝ) ≤
          (1 - ((k * (a + k) : ℕ) : ℝ) / (n : ℝ)) * (1 - ((a + k : ℕ) : ℝ) / (n : ℝ)) := by
        have hprod_nn : 0 ≤ ((k * (a + k) : ℕ) : ℝ) / (n : ℝ) * (((a + k : ℕ) : ℝ) / (n : ℝ)) := by
          positivity
        have hsum_le : k * (a + k) + (a + k) ≤ (k + 1) * (a + (k + 1)) := by
          have : (k + 1) * (a + (k + 1)) = k * (a + k) + (a + k) + (k + 1) := by ring
          omega
        have hsum_leR : ((k * (a + k) : ℕ) : ℝ) / (n : ℝ) + ((a + k : ℕ) : ℝ) / (n : ℝ) ≤
            (((k + 1) * (a + (k + 1)) : ℕ) : ℝ) / (n : ℝ) := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hsum_le) hnR.le
        nlinarith
      exact htri.trans hmul
    · have hge : n ≤ (k + 1) * (a + (k + 1)) := by
        have h1 : n + 1 ≤ a + (k + 1) := by omega
        have h2 : 1 ≤ k + 1 := by omega
        nlinarith
      have hneg : 1 - (((k + 1) * (a + (k + 1)) : ℕ) : ℝ) / (n : ℝ) ≤ 0 := by
        rw [sub_nonpos, one_le_div hnR]
        exact_mod_cast hge
      exact hneg.trans (by positivity)

theorem descFactorial_shift_upper {n a k : ℕ} (hn : 0 < n) :
    (((n - a).descFactorial k : ℕ) : ℝ) / (n : ℝ) ^ k ≤ 1 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hle : (n - a).descFactorial k ≤ n ^ k := by
    calc (n - a).descFactorial k ≤ (n - a) ^ k := Nat.descFactorial_le_pow _ _
      _ ≤ n ^ k := Nat.pow_le_pow_left (Nat.sub_le n a) k
  rw [div_le_one (pow_pos hnR k)]
  exact_mod_cast hle

instance (a₁ a₂ : VectorDiagram) : Fintype (VectorDiagram.Iso a₁ a₂) :=
  Fintype.ofInjective
    (fun f : VectorDiagram.Iso a₁ a₂ ↦
      (f.toEquiv : Fin (a₁.numNonRoot + 1) → Fin (a₂.numNonRoot + 1)))
    fun _ _ h ↦ VectorDiagram.Iso.ext (Equiv.ext (congrFun h))

instance (b₁ b₂ : ScalarDiagram) : Fintype (ScalarDiagram.Iso b₁ b₂) :=
  Fintype.ofInjective
    (fun f : ScalarDiagram.Iso b₁ b₂ ↦ (f.toEquiv : Fin b₁.numVerts → Fin b₂.numVerts))
    fun _ _ h ↦ ScalarDiagram.Iso.ext (Equiv.ext (congrFun h))

theorem vectorDiagram_iso_autCard {a₁ a₂ : VectorDiagram}
    (hne : Nonempty (VectorDiagram.Iso a₁ a₂)) :
    Fintype.card (VectorDiagram.Iso a₁ a₂) = a₁.autCard := by
  obtain ⟨f₀⟩ := hne
  refine Fintype.card_congr
    ({ toFun := fun f ↦
         { toEquiv := f.toEquiv.trans f₀.toEquiv.symm
           map_root := by simp [f.map_root, f₀.toEquiv.symm_apply_eq.mpr f₀.map_root.symm]
           map_edges1 := by
             have h : a₁.edges1.map (Sym2.map ⇑(f.toEquiv.trans f₀.toEquiv.symm)) =
                 (a₁.edges1.map (Sym2.map f.toEquiv)).map (Sym2.map f₀.toEquiv.symm) := by
               rw [Multiset.map_map]; refine Multiset.map_congr rfl fun e _ ↦ ?_
               induction e using Sym2.ind with | _ x y => simp
             rw [h, f.map_edges1, ← f₀.map_edges1, Multiset.map_map]
             refine (Multiset.map_congr rfl fun e _ ↦ ?_).trans (Multiset.map_id _)
             induction e using Sym2.ind with | _ x y => simp
           map_edges2 := by
             have h : a₁.edges2.map (Sym2.map ⇑(f.toEquiv.trans f₀.toEquiv.symm)) =
                 (a₁.edges2.map (Sym2.map f.toEquiv)).map (Sym2.map f₀.toEquiv.symm) := by
               rw [Multiset.map_map]; refine Multiset.map_congr rfl fun e _ ↦ ?_
               induction e using Sym2.ind with | _ x y => simp
             rw [h, f.map_edges2, ← f₀.map_edges2, Multiset.map_map]
             refine (Multiset.map_congr rfl fun e _ ↦ ?_).trans (Multiset.map_id _)
             induction e using Sym2.ind with | _ x y => simp }
       invFun := fun g ↦
         { toEquiv := g.toEquiv.trans f₀.toEquiv
           map_root := by simp [g.map_root, f₀.map_root]
           map_edges1 := by
             have h : a₁.edges1.map (Sym2.map ⇑(g.toEquiv.trans f₀.toEquiv)) =
                 (a₁.edges1.map (Sym2.map g.toEquiv)).map (Sym2.map f₀.toEquiv) := by
               rw [Multiset.map_map]; refine Multiset.map_congr rfl fun e _ ↦ ?_
               induction e using Sym2.ind with | _ x y => simp
             rw [h, g.map_edges1, f₀.map_edges1]
           map_edges2 := by
             have h : a₁.edges2.map (Sym2.map ⇑(g.toEquiv.trans f₀.toEquiv)) =
                 (a₁.edges2.map (Sym2.map g.toEquiv)).map (Sym2.map f₀.toEquiv) := by
               rw [Multiset.map_map]; refine Multiset.map_congr rfl fun e _ ↦ ?_
               induction e using Sym2.ind with | _ x y => simp
             rw [h, g.map_edges2, f₀.map_edges2] }
       left_inv := fun f ↦ VectorDiagram.Iso.ext (Equiv.ext fun x ↦ by simp)
       right_inv := fun g ↦ VectorDiagram.Iso.ext (Equiv.ext fun x ↦ by simp) } :
      VectorDiagram.Iso a₁ a₂ ≃ a₁.Aut)

theorem scalarDiagram_iso_autCard {b₁ b₂ : ScalarDiagram}
    (hne : Nonempty (ScalarDiagram.Iso b₁ b₂)) :
    Fintype.card (ScalarDiagram.Iso b₁ b₂) = b₁.autCard := by
  obtain ⟨f₀⟩ := hne
  refine Fintype.card_congr
    ({ toFun := fun f ↦
         { toEquiv := f.toEquiv.trans f₀.toEquiv.symm
           map_edges1 := by
             have h : b₁.edges1.map (Sym2.map ⇑(f.toEquiv.trans f₀.toEquiv.symm)) =
                 (b₁.edges1.map (Sym2.map f.toEquiv)).map (Sym2.map f₀.toEquiv.symm) := by
               rw [Multiset.map_map]; refine Multiset.map_congr rfl fun e _ ↦ ?_
               induction e using Sym2.ind with | _ x y => simp
             rw [h, f.map_edges1, ← f₀.map_edges1, Multiset.map_map]
             refine (Multiset.map_congr rfl fun e _ ↦ ?_).trans (Multiset.map_id _)
             induction e using Sym2.ind with | _ x y => simp
           map_edges2 := by
             have h : b₁.edges2.map (Sym2.map ⇑(f.toEquiv.trans f₀.toEquiv.symm)) =
                 (b₁.edges2.map (Sym2.map f.toEquiv)).map (Sym2.map f₀.toEquiv.symm) := by
               rw [Multiset.map_map]; refine Multiset.map_congr rfl fun e _ ↦ ?_
               induction e using Sym2.ind with | _ x y => simp
             rw [h, f.map_edges2, ← f₀.map_edges2, Multiset.map_map]
             refine (Multiset.map_congr rfl fun e _ ↦ ?_).trans (Multiset.map_id _)
             induction e using Sym2.ind with | _ x y => simp }
       invFun := fun g ↦
         { toEquiv := g.toEquiv.trans f₀.toEquiv
           map_edges1 := by
             have h : b₁.edges1.map (Sym2.map ⇑(g.toEquiv.trans f₀.toEquiv)) =
                 (b₁.edges1.map (Sym2.map g.toEquiv)).map (Sym2.map f₀.toEquiv) := by
               rw [Multiset.map_map]; refine Multiset.map_congr rfl fun e _ ↦ ?_
               induction e using Sym2.ind with | _ x y => simp
             rw [h, g.map_edges1, f₀.map_edges1]
           map_edges2 := by
             have h : b₁.edges2.map (Sym2.map ⇑(g.toEquiv.trans f₀.toEquiv)) =
                 (b₁.edges2.map (Sym2.map g.toEquiv)).map (Sym2.map f₀.toEquiv) := by
               rw [Multiset.map_map]; refine Multiset.map_congr rfl fun e _ ↦ ?_
               induction e using Sym2.ind with | _ x y => simp
             rw [h, g.map_edges2, f₀.map_edges2] }
       left_inv := fun f ↦ ScalarDiagram.Iso.ext (Equiv.ext fun x ↦ by simp)
       right_inv := fun g ↦ ScalarDiagram.Iso.ext (Equiv.ext fun x ↦ by simp) } :
      ScalarDiagram.Iso b₁ b₂ ≃ b₁.Aut)

end Papers.arxiv_2404_07881
