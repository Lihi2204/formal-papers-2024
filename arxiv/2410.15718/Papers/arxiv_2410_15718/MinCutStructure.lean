module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianhang Lu, "Note about network
   decomposition by maximum flow", arXiv:2410.15718, https://arxiv.org/abs/2410.15718. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15718.NetworkDecomposition

/-!
# Minimum Cut Structure, Picard–Queyranne Closure, and Jumps

This module formalizes Section 4 of Tianhang Lu, "Note about network decomposition by maximum
flow" (`arXiv:2410.15718v1`):

* **Theorem 4.1 (`\label{Thm:PQ}`, Picard–Queyranne)**: For any maximum `s`–`t` flow `f`, an
  `s`–`t` cut `δ⁺(S)` (`s ∈ S`, `t ∉ S`) is a minimum `s`–`t` cut if and only if `S` is closed
  under positive-capacity edges of the residual network `D_f` (`isMinStCut_iff_residualClosed`).
* **Corollary 4.2**: Every minimum `s`–`t` cut `S` satisfies `s ∈ S`,
  `t ∉ S`, `u ∈ S → (u, v) ∈ E \ A → v ∈ S`, and `u ∈ S → (v, u) ∈ A → v ∈ S`
  (`isMinStCut_implies_essentialEdges_closed`). We also establish the exact bidirectional
  equivalence `isMinStCut_iff_nonEssential_and_nonDummyII_closed` (requiring backward closure
  for all `(v, u) ∈ A ∪ C = E \ R`) and provide a 5-vertex witness
  `not_isMinStCut_of_essentialEdges_closed_witness` showing that backward closure on `A` alone
  does not suffice when `C ≠ ∅` (`README.md#formalization-notes`).
* **Lemma 4.3**: `A = ⋃_{δ⁺(S) ∈ 𝒞} δ⁺(S)`
  (`essentialEdges_eq_iUnion_outCutEdges`).
* **Lemma 4.4**: Every minimum `s`–`t` cut side `S` is a union of
  components in `maxFlowSCCFamily` (`exists_subset_maxFlowSCCFamily_sUnion_eq`).
* **Definition 4.5 & Proposition 4.6**: Dummy paths `IsDummyPath` and jumps
  `IsJump` (dummy paths containing at least one dummy II edge), and the characterization that a
  dummy path from `u` to `v` is a jump if and only if some minimum `s`–`t` cut separates `u` and
  `v` with `u ∉ S` and `v ∈ S` (`isJump_iff_exists_isMinStCut`).
* **Corollary 4.7**: `R = ⋃_{δ⁺(S) ∈ 𝒞} δ⁻(S)`
  (`dummyIIEdges_eq_iUnion_inCutEdges`).

## Main declarations

* `Papers.arxiv_2410_15718.isMinStCut_iff_residualClosed`
* `Papers.arxiv_2410_15718.isMinStCut_implies_essentialEdges_closed`
* `Papers.arxiv_2410_15718.isMinStCut_iff_nonEssential_and_nonDummyII_closed`
* `Papers.arxiv_2410_15718.not_isMinStCut_of_essentialEdges_closed_witness`
* `Papers.arxiv_2410_15718.essentialEdges_eq_iUnion_outCutEdges`
* `Papers.arxiv_2410_15718.exists_subset_maxFlowSCCFamily_sUnion_eq`
* `Papers.arxiv_2410_15718.IsDummyPath`, `Papers.arxiv_2410_15718.IsJump`
* `Papers.arxiv_2410_15718.isJump_iff_exists_isMinStCut`
* `Papers.arxiv_2410_15718.dummyIIEdges_eq_iUnion_inCutEdges`

## Source correspondence

Tianhang Lu, "Note about network decomposition by maximum flow", `arXiv:2410.15718v1`:
* Theorem `\ref{Thm:PQ}` (lines 336–339): `isMinStCut_iff_residualClosed`.
* Corollary `\ref{Cor:dec-cut}` (lines 357–359): `isMinStCut_implies_essentialEdges_closed`,
  `isMinStCut_iff_nonEssential_and_nonDummyII_closed`,
  `not_isMinStCut_of_essentialEdges_closed_witness`.
* Lemma `\ref{Lem:A-cut}` (lines 368–370): `essentialEdges_eq_iUnion_outCutEdges`.
* Lemma `\ref{Lem:C-cut}` (lines 390–392): `exists_subset_maxFlowSCCFamily_sUnion_eq`.
* Jump definition and Proposition `\ref{Prop:jump}` (lines 403–413): `IsDummyPath`, `IsJump`,
  `isJump_iff_exists_isMinStCut`.
* Corollary `\ref{Cor:R-cut}` (lines 430–432): `dummyIIEdges_eq_iUnion_inCutEdges`.

## Formalization Notes

* In Corollary `\ref{Cor:dec-cut}` (lines 357–359), the forward implication holds unconditionally,
  whereas the converse requires `u ∈ S ∧ (v, u) ∈ A ∪ C → v ∈ S` (since backward residual edges
  in `E_f` arise from both `A` and `C`); a 5-vertex network with `C ≠ ∅` where `S = {s, u}`
  satisfies closure for `(u, v) ∈ E \ A` and `(v, u) ∈ A` yet is not a minimum cut is formalized in
  `not_isMinStCut_of_essentialEdges_closed_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2410_15718

open Finset TauCeti

universe u v w

/-! ### Theorem 4.1 (Picard–Queyranne) and Corollary 4.2 -/

section PicardQueyranne

variable {V : Type u} {Q : V → V → Type v} {K : Type w}
variable [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]

/-- For any ordinary `s`–`t` flow `f` and any `s`–`t` cut `S` (`s ∈ S`, `t ∉ S`), the flow value
equals `arrowSum f.toFun S Sᶜ - arrowSum f.toFun Sᶜ S`. -/
theorem flow_val_eq_arrowSum_sub [AddCommGroup K] [Preorder K]
    {cap : Assignment Q K} {s t : V} (f : Flow cap s t)
    {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    f.val = arrowSum f.toFun S Sᶜ - arrowSum f.toFun Sᶜ S := by
  have hsum : ∑ v ∈ S, excessAt f.toFun v = -f.val := by
    rw [Finset.sum_eq_single s
      (fun v hv hvs ↦ f.conserve v hvs fun hvt ↦ ht (hvt ▸ hv))
      (fun h ↦ (h hs).elim), f.excessAt_source]
  have h1 : (∑ v ∈ S, ∑ x : V, ∑ e : Q x v, f.toFun e) =
      arrowSum f.toFun S S + arrowSum f.toFun Sᶜ S := by
    calc (∑ v ∈ S, ∑ x : V, ∑ e : Q x v, f.toFun e)
        = ∑ x : V, ∑ v ∈ S, ∑ e : Q x v, f.toFun e := Finset.sum_comm
      _ = (∑ x ∈ S, ∑ v ∈ S, ∑ e : Q x v, f.toFun e) +
          (∑ x ∈ Sᶜ, ∑ v ∈ S, ∑ e : Q x v, f.toFun e) := by
            rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
      _ = arrowSum f.toFun S S + arrowSum f.toFun Sᶜ S := by
            simp only [arrowSum_def]
  have h2 : (∑ x ∈ S, ∑ y : V, ∑ e : Q x y, f.toFun e) =
      arrowSum f.toFun S S + arrowSum f.toFun S Sᶜ := by
    calc (∑ x ∈ S, ∑ y : V, ∑ e : Q x y, f.toFun e)
        = ∑ x ∈ S, ((∑ y ∈ S, ∑ e : Q x y, f.toFun e) +
            (∑ y ∈ Sᶜ, ∑ e : Q x y, f.toFun e)) :=
            Finset.sum_congr rfl fun x _ ↦ by
              rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
      _ = arrowSum f.toFun S S + arrowSum f.toFun S Sᶜ := by
            simp only [arrowSum_def, Finset.sum_add_distrib]
  have hsplit : ∑ v ∈ S, excessAt f.toFun v =
      arrowSum f.toFun Sᶜ S - arrowSum f.toFun S Sᶜ := by
    simp only [excessAt_def]
    rw [Finset.sum_sub_distrib, h1, h2]
    abel
  calc f.val = -(-f.val) := (neg_neg f.val).symm
    _ = -(arrowSum f.toFun Sᶜ S - arrowSum f.toFun S Sᶜ) := by rw [← hsum, hsplit]
    _ = arrowSum f.toFun S Sᶜ - arrowSum f.toFun Sᶜ S := neg_sub _ _

/-- The difference `arrowSum cap S Sᶜ - f.val` equals the residual capacity crossing `S` to `Sᶜ`.
-/
theorem arrowSum_sub_flow_val_eq_residualCapacity [AddCommGroup K] [Preorder K]
    {cap : Assignment Q K} {s t : V} (f : Flow cap s t)
    {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    arrowSum cap S Sᶜ - f.val = arrowSum (residualCapacity 0 cap f.toFun) S Sᶜ := by
  rw [flow_val_eq_arrowSum_sub f hs ht, arrowSum_residualCapacity]
  simp only [arrowSum_def, Pi.sub_apply, sub_zero, Finset.sum_sub_distrib]
  abel

/-- **Theorem 4.1 (`\label{Thm:PQ}`, Picard–Queyranne).** Let `f` be a maximum `s`–`t` flow with
`s ≠ t`. Then `S` is a minimum `s`–`t` cut side if and only if `s ∈ S`, `t ∉ S`, and `S` is closed
under positive-capacity residual arrows. -/
theorem isMinStCut_iff_residualClosed [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {cap : Assignment Q K} {s t : V} (hst : s ≠ t)
    {f : Flow cap s t} (hf : f.IsMaximum) (S : Finset V) :
    IsMinStCut cap s t S ↔
      s ∈ S ∧ t ∉ S ∧
        ∀ ⦃u v : V⦄ (a : ResidualHom Q u v),
          u ∈ S → 0 < residualCapacity 0 cap f.toFun a → v ∈ S := by
  have hres_nonneg : ∀ ⦃x y : V⦄ (a' : ResidualHom Q x y),
      0 ≤ residualCapacity 0 cap f.toFun a' := fun x y a' ↦ residualCapacity_nonneg f.mem_Icc x y a'
  constructor
  · intro hS
    obtain ⟨S₀, hS₀, hval₀⟩ := exists_isMinStCut_val_eq_of_isMaximum hst hf
    have heq_val : arrowSum cap S Sᶜ = f.val :=
      le_antisymm ((hS.arrowSum_le hS₀.mem_source hS₀.notMem_sink).trans hval₀.symm.le)
        (f.val_le_arrowSum hS.mem_source hS.notMem_sink)
    have hzero : arrowSum (residualCapacity 0 cap f.toFun) S Sᶜ = 0 := by
      rw [← arrowSum_sub_flow_val_eq_residualCapacity f hS.mem_source hS.notMem_sink,
        heq_val, sub_self]
    refine ⟨hS.mem_source, hS.notMem_sink, fun u v a hu ha ↦ ?_⟩
    by_contra hv
    have hvc : v ∈ Sᶜ := Finset.mem_compl.2 hv
    rw [arrowSum_def] at hzero
    have h1 : (∑ y ∈ Sᶜ, ∑ a' : ResidualHom Q u y, residualCapacity 0 cap f.toFun a') ≤ 0 :=
      hzero ▸ Finset.single_le_sum
        (f := fun x ↦ ∑ y ∈ Sᶜ, ∑ a' : ResidualHom Q x y, residualCapacity 0 cap f.toFun a')
        (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun a' _ ↦ hres_nonneg a') hu
    have h2 : (∑ a' : ResidualHom Q u v, residualCapacity 0 cap f.toFun a') ≤ 0 :=
      h1.trans' (Finset.single_le_sum
        (f := fun y ↦ ∑ a' : ResidualHom Q u y, residualCapacity 0 cap f.toFun a')
        (fun y _ ↦ Finset.sum_nonneg fun a' _ ↦ hres_nonneg a') hvc)
    have h3 : residualCapacity 0 cap f.toFun a ≤ 0 :=
      h2.trans' (Finset.single_le_sum
        (f := fun a' : ResidualHom Q u v ↦ residualCapacity 0 cap f.toFun a')
        (fun a' _ ↦ hres_nonneg a') (Finset.mem_univ a))
    exact not_lt_of_ge h3 ha
  · rintro ⟨hs, ht, hclosed⟩
    have hzero : arrowSum (residualCapacity 0 cap f.toFun) S Sᶜ = 0 := by
      rw [arrowSum_def]
      refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦
        Finset.sum_eq_zero fun a _ ↦ ?_
      have hv_not : v ∉ S := Finset.mem_compl.1 hv
      exact le_antisymm (not_lt.1 fun hpos ↦ hv_not (hclosed a hu hpos)) (hres_nonneg a)
    have heq_val : arrowSum cap S Sᶜ = f.val := by
      have := arrowSum_sub_flow_val_eq_residualCapacity f hs ht
      rw [hzero, sub_eq_zero] at this
      exact this
    exact isMinStCut_iff.2 ⟨hs, ht, fun T hsT htT ↦ heq_val.symm ▸ f.val_le_arrowSum hsT htT⟩

section CorollaryDecCut

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Corollary 4.2, forward direction.** If `S` is a minimum `s`–`t` cut
side under positive capacities, then `s ∈ S`, `t ∉ S`, `S` is forward-closed under `E \ A`, and
`S` is backward-closed under `A`. -/
theorem isMinStCut_implies_essentialEdges_closed
    {cap : Assignment Q K} (hcap : ∀ ⦃u v : V⦄ (e : Q u v), 0 < cap e) {s t : V} (hst : s ≠ t)
    {S : Finset V} (hS : IsMinStCut cap s t S) :
    s ∈ S ∧ t ∉ S ∧
      (∀ ⦃u v : V⦄ (e : Q u v), u ∈ S → ¬ IsEssentialEdge cap s t e → v ∈ S) ∧
      (∀ ⦃u v : V⦄ (e : Q v u), u ∈ S → IsEssentialEdge cap s t e → v ∈ S) := by
  have hcap0 : 0 ≤ cap := fun _ _ e' ↦ (hcap e').le
  obtain ⟨f, hf⟩ := Flow.exists_isMaximum (s := s) (t := t) hcap0
  obtain ⟨hs, ht, hclosed⟩ := (isMinStCut_iff_residualClosed hst hf S).1 hS
  refine ⟨hs, ht, fun u v e hu hnotA ↦ ?_, fun u v e hu hA ↦ ?_⟩
  · rcases isDummyEdge_iff_isDummyIEdge_or_isDummyIIEdge hcap0 (hcap e) |>.1 hnotA with hC | hR
    · obtain ⟨B, hB, hsub⟩ := (isDummyIEdge_iff_exists_mem_maxFlowSCCFamily hcap s t e).1 hC
      have hBf : B ∈ residualSCCFamily f := (mem_maxFlowSCCFamily_iff hcap0 hf).1 hB
      rw [edgeEndpoints_mk, Set.insert_subset_iff, Set.singleton_subset_iff] at hsub
      have huv := ((mem_and_mem_iff_of_mem_residualSCCFamily hBf hsub.1).1 hsub.2).1
      exact huv.mem_of_mem hu fun a b d ha hd ↦ hclosed d ha hd
    · exact hclosed (.inl e) hu (by simpa [residualCapacity_inl, hR f hf] using hcap e)
  · exact hclosed (.inr e) hu (by simpa [residualCapacity_inr, hA f hf] using hcap e)

/-- **Corollary 4.2, exact bidirectional form.** Under positive
capacities, `S` is a minimum `s`–`t` cut side if and only if `s ∈ S`, `t ∉ S`, `S` is
forward-closed under `E \ A`, and `S` is backward-closed under `A ∪ C = E \ R`. -/
theorem isMinStCut_iff_nonEssential_and_nonDummyII_closed
    {cap : Assignment Q K} (hcap : ∀ ⦃u v : V⦄ (e : Q u v), 0 < cap e) {s t : V} (hst : s ≠ t)
    (S : Finset V) :
    IsMinStCut cap s t S ↔
      s ∈ S ∧ t ∉ S ∧
        (∀ ⦃u v : V⦄ (e : Q u v), u ∈ S → ¬ IsEssentialEdge cap s t e → v ∈ S) ∧
        (∀ ⦃u v : V⦄ (e : Q v u), u ∈ S → ¬ IsDummyIIEdge cap s t e → v ∈ S) := by
  have hcap0 : 0 ≤ cap := fun _ _ e' ↦ (hcap e').le
  obtain ⟨f, hf⟩ := Flow.exists_isMaximum (s := s) (t := t) hcap0
  rw [isMinStCut_iff_residualClosed hst hf S]
  refine ⟨fun ⟨hs, ht, hclosed⟩ ↦ ⟨hs, ht, fun u v e hu hnotA ↦ ?_, fun u v e hu hnotR ↦ ?_⟩,
    fun ⟨hs, ht, hfwd, hbwd⟩ ↦ ⟨hs, ht, fun u v a hu ha ↦ ?_⟩⟩
  · rcases isDummyEdge_iff_isDummyIEdge_or_isDummyIIEdge hcap0 (hcap e) |>.1 hnotA with hC | hR
    · obtain ⟨B, hB, hsub⟩ := (isDummyIEdge_iff_exists_mem_maxFlowSCCFamily hcap s t e).1 hC
      have hBf : B ∈ residualSCCFamily f := (mem_maxFlowSCCFamily_iff hcap0 hf).1 hB
      rw [edgeEndpoints_mk, Set.insert_subset_iff, Set.singleton_subset_iff] at hsub
      exact ((mem_and_mem_iff_of_mem_residualSCCFamily hBf hsub.1).1 hsub.2).1.mem_of_mem
        hu fun _ _ d ha hd ↦ hclosed d ha hd
    · exact hclosed (.inl e) hu (by simpa [residualCapacity_inl, hR f hf] using hcap e)
  · rcases isEssentialEdge_or_isDummyIEdge_or_isDummyIIEdge hcap0 s t e with hA | hC | hR
    · exact hclosed (.inr e) hu (by simpa [residualCapacity_inr, hA f hf] using hcap e)
    · obtain ⟨B, hB, hsub⟩ := (isDummyIEdge_iff_exists_mem_maxFlowSCCFamily hcap s t e).1 hC
      have hBf : B ∈ residualSCCFamily f := (mem_maxFlowSCCFamily_iff hcap0 hf).1 hB
      rw [edgeEndpoints_mk, Set.insert_subset_iff, Set.singleton_subset_iff] at hsub
      exact ((mem_and_mem_iff_of_mem_residualSCCFamily hBf hsub.2).1 hsub.1).1.mem_of_mem
        hu fun _ _ d ha hd ↦ hclosed d ha hd
    · exact (hnotR hR).elim
  · cases a with
    | inl e =>
      simp only [residualCapacity_inl, sub_pos] at ha
      exact hfwd e hu fun hA ↦ ha.ne (hA f hf)
    | inr e =>
      simp only [residualCapacity_inr] at ha
      exact hbwd e hu fun hR ↦ ha.ne' (by simpa using hR f hf)

end CorollaryDecCut

end PicardQueyranne

/-! ### Lemma 4.3, Lemma 4.4, Jumps (Proposition 4.6), and Corollary 4.7 -/

section CutDecompositions

variable {V : Type u} {Q : V → V → Type v} {K : Type w}
variable [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Lemma 4.3.** Under positive capacities and `s ≠ t`, the essential edge
set `A` equals the union of `δ⁺(S)` over all minimum `s`–`t` cuts `S`. -/
theorem essentialEdges_eq_iUnion_outCutEdges
    {cap : Assignment Q K} (hcap : ∀ ⦃u v : V⦄ (e : Q u v), 0 < cap e) {s t : V} (hst : s ≠ t) :
    essentialEdges cap s t = ⋃ S ∈ minStCutSides cap s t, outCutEdges Q S := by
  classical
  have hcap0 : 0 ≤ cap := fun _ _ e' ↦ (hcap e').le
  obtain ⟨f, hf⟩ := Flow.exists_isMaximum (s := s) (t := t) hcap0
  ext ⟨u, v, e⟩
  simp only [mem_essentialEdges_iff, Set.mem_iUnion, mem_minStCutSides_iff, mem_outCutEdges_iff,
    exists_prop]
  constructor
  · intro hA
    obtain ⟨hnot_sv, hnot_ut⟩ := not_positiveReachable_of_isEssentialEdge hcap hst hf e hA
    let S : Finset V := Finset.univ.filter fun w ↦
      PositiveReachable (residualCapacity 0 cap f.toFun) s w ∨
      PositiveReachable (residualCapacity 0 cap f.toFun) u w
    have hsS : s ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ s, Or.inl (.refl _ s)⟩
    have huS : u ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ u, Or.inr (.refl _ u)⟩
    have htS : t ∉ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
      exact ⟨(Flow.isMaximum_iff_not_positiveReachable hst f).1 hf, hnot_ut⟩
    have hvS : v ∉ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
      refine ⟨hnot_sv, fun huv ↦ ?_⟩
      have hvu : PositiveReachable (residualCapacity 0 cap f.toFun) v u :=
        .single (.inr e) (by simpa [residualCapacity_inr, hA f hf] using hcap e)
      obtain ⟨B, ⟨hB, huB⟩, _⟩ := existsUnique_mem_residualSCCFamily f u
      have hvB : v ∈ B := (mem_and_mem_iff_of_mem_residualSCCFamily hB huB).2 ⟨huv, hvu⟩
      exact hA.not_isDummyIEdge ((isDummyIEdge_iff_exists_mem_maxFlowSCCFamily hcap s t e).2
        ⟨B, (mem_maxFlowSCCFamily_iff hcap0 hf).2 hB,
          (edgeEndpoints_subset_iff _ B).2 ⟨huB, hvB⟩⟩)
    have hS : IsMinStCut cap s t S := by
      rw [isMinStCut_iff_residualClosed hst hf S]
      refine ⟨hsS, htS, fun x y a hx ha ↦ Finset.mem_filter.2 ⟨Finset.mem_univ y, ?_⟩⟩
      rcases (Finset.mem_filter.1 hx).2 with hsx | hux
      · exact Or.inl (hsx.tail a ha)
      · exact Or.inr (hux.tail a ha)
    exact ⟨S, hS, huS, hvS⟩
  · rintro ⟨S, hS, huS, hvS⟩
    have hclosed := (isMinStCut_iff_residualClosed hst hf S).1 hS
    by_contra hnotA
    have hfe_lt : f.toFun e < cap e := by
      by_contra hge
      have heq : f.toFun e = cap e := le_antisymm (f.le_upper e) (not_lt.1 hge)
      simp only [isEssentialEdge_iff, not_forall] at hnotA
      obtain ⟨f', hf', hne⟩ := hnotA
      have hlt' : f'.toFun e < cap e := lt_of_le_of_ne (f'.le_upper e) hne
      have hclosed' := (isMinStCut_iff_residualClosed hst hf' S).1 hS
      exact hvS (hclosed'.2.2 (.inl e) huS (by simpa [residualCapacity_inl] using sub_pos.2 hlt'))
    exact hvS (hclosed.2.2 (.inl e) huS (by simpa [residualCapacity_inl] using sub_pos.2 hfe_lt))

/-- **Lemma 4.4.** If `S` is a minimum `s`–`t` cut side under positive
capacities and `s ≠ t`, then `S` is a union of components in `maxFlowSCCFamily`. -/
theorem exists_subset_maxFlowSCCFamily_sUnion_eq
    {cap : Assignment Q K} (hcap : ∀ ⦃u v : V⦄ (e : Q u v), 0 < cap e) {s t : V} (hst : s ≠ t)
    {S : Finset V} (hS : IsMinStCut cap s t S) :
    ∃ ℬ' ⊆ maxFlowSCCFamily cap (fun _ _ e' ↦ (hcap e').le) s t,
      (S : Set V) = ⋃₀ ℬ' := by
  have hcap0 : 0 ≤ cap := fun _ _ e' ↦ (hcap e').le
  obtain ⟨f, hf⟩ := Flow.exists_isMaximum (s := s) (t := t) hcap0
  have hclosed := (isMinStCut_iff_residualClosed hst hf S).1 hS
  refine ⟨{B ∈ maxFlowSCCFamily cap hcap0 s t | B ⊆ (S : Set V)}, fun _ hB ↦ hB.1, ?_⟩
  ext u
  simp only [Finset.mem_coe, Set.mem_sUnion, Set.mem_ofPred_eq]
  constructor
  · intro huS
    obtain ⟨B, ⟨hB, huB⟩, _⟩ := existsUnique_mem_residualSCCFamily f u
    refine ⟨B, ⟨(mem_maxFlowSCCFamily_iff hcap0 hf).2 hB, fun v hvB ↦ ?_⟩, huB⟩
    have huv := ((mem_and_mem_iff_of_mem_residualSCCFamily hB huB).1 hvB).1
    exact huv.mem_of_mem huS fun _ _ d hx hd ↦ hclosed.2.2 d hx hd
  · rintro ⟨B, ⟨_, hsub⟩, huB⟩
    exact hsub huB

/-- A directed walk `p : ArrowWalk Q u v` consists solely of dummy edges (`E \ A`). -/
def IsDummyPath (cap : Assignment Q K) (s t : V) {u v : V} (p : ArrowWalk Q u v) : Prop :=
  ∀ a ∈ p.arrows, IsDummyEdge cap s t a.2.2

/-- A directed walk `p : ArrowWalk Q u v` is a *jump* if it consists solely of dummy edges and
contains at least one dummy II edge. -/
def IsJump (cap : Assignment Q K) (s t : V) {u v : V} (p : ArrowWalk Q u v) : Prop :=
  IsDummyPath cap s t p ∧ ∃ a ∈ p.arrows, IsDummyIIEdge cap s t a.2.2

/-- **Proposition 4.6.** Under positive capacities, `s ≠ t`, and the standing
assumption `DummyIILiesOnStPath`, a dummy walk `p` from `u` to `v` is a jump if and only if there
exists a minimum `s`–`t` cut side `S` with `u ∉ S` and `v ∈ S`. -/
theorem isJump_iff_exists_isMinStCut
    {cap : Assignment Q K} (hcap : ∀ ⦃u v : V⦄ (e : Q u v), 0 < cap e) {s t : V} (hst : s ≠ t)
    (hpath : DummyIILiesOnStPath cap s t) {u v : V} {p : ArrowWalk Q u v}
    (hdummy : IsDummyPath cap s t p) :
    IsJump cap s t p ↔ ∃ S : Finset V, IsMinStCut cap s t S ∧ u ∉ S ∧ v ∈ S := by
  classical
  have hcap0 : 0 ≤ cap := fun _ _ e' ↦ (hcap e').le
  obtain ⟨f, hf⟩ := Flow.exists_isMaximum (s := s) (t := t) hcap0
  have hBs_ex := existsUnique_mem_maxFlowSCCFamily cap hcap0 s t s
  obtain ⟨Bs, ⟨hBs, hsBs⟩, _⟩ := hBs_ex
  have hBsf : Bs ∈ residualSCCFamily f := (mem_maxFlowSCCFamily_iff hcap0 hf).1 hBs
  constructor
  · rintro ⟨_, ⟨⟨a, b, d⟩, hd_mem, hdR⟩⟩
    obtain ⟨p₁, p₂, hp⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows hd_mem
    have hdummy_res : ∀ {x y : V} (w : ArrowWalk Q x y),
        (∀ r ∈ w.arrows, IsDummyEdge cap s t r.2.2) →
          PositiveReachable (residualCapacity 0 cap f.toFun) x y := by
      intro x y w hw
      induction w with
      | nil => exact .refl _ x
      | @cons z₁ z₂ w' e ih =>
        change ArrowWalk Q x z₁ at w'
        change Q z₁ z₂ at e
        have hw' : ∀ r ∈ w'.arrows, IsDummyEdge cap s t r.2.2 := fun r hr ↦
          hw r (by simp [ArrowWalk.arrows_cons, hr])
        have he_dummy : IsDummyEdge cap s t e :=
          hw ⟨z₁, z₂, e⟩ (by simp [ArrowWalk.arrows_cons])
        refine (ih hw').trans ?_
        rcases (isDummyEdge_iff_isDummyIEdge_or_isDummyIIEdge hcap0 (hcap e)).1 he_dummy with
          hC | hR
        · obtain ⟨B, hB, hsub⟩ := (isDummyIEdge_iff_exists_mem_maxFlowSCCFamily hcap s t e).1 hC
          have hBf : B ∈ residualSCCFamily f := (mem_maxFlowSCCFamily_iff hcap0 hf).1 hB
          rw [edgeEndpoints_mk, Set.insert_subset_iff, Set.singleton_subset_iff] at hsub
          exact ((mem_and_mem_iff_of_mem_residualSCCFamily hBf hsub.1).1 hsub.2).1
        · exact .single (.inl e) (by simpa [residualCapacity_inl, hR f hf] using hcap e)
    have hup : PositiveReachable (residualCapacity 0 cap f.toFun) u a := by
      refine hdummy_res p₁ fun r hr ↦ hdummy r ?_
      rw [hp, ArrowWalk.arrows_comp]; exact List.mem_append_left _ hr
    have hbv : PositiveReachable (residualCapacity 0 cap f.toFun) b v := by
      refine hdummy_res p₂ fun r hr ↦ hdummy r ?_
      rw [hp, ArrowWalk.arrows_comp, ArrowWalk.arrows_comp]
      exact List.mem_append_right _ (List.mem_append_right _ hr)
    let S : Finset V := Finset.univ.filter fun w ↦
      PositiveReachable (residualCapacity 0 cap f.toFun) s w ∨
      PositiveReachable (residualCapacity 0 cap f.toFun) b w
    have hsS : s ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ s, Or.inl (.refl _ s)⟩
    have hvS : v ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ v, Or.inr hbv⟩
    have ha_not : a ∉ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
      refine ⟨(not_positiveReachable_of_isDummyIIEdge hcap hst hpath hf d hdR).1, fun hba ↦ ?_⟩
      have hab : PositiveReachable (residualCapacity 0 cap f.toFun) a b :=
        .single (.inl d) (by simpa [residualCapacity_inl, hdR f hf] using hcap d)
      obtain ⟨B, ⟨hB, haB⟩, _⟩ := existsUnique_mem_residualSCCFamily f a
      have hbB : b ∈ B := (mem_and_mem_iff_of_mem_residualSCCFamily hB haB).2 ⟨hab, hba⟩
      exact ((isDummyIEdge_iff_exists_mem_maxFlowSCCFamily hcap s t d).2
        ⟨B, (mem_maxFlowSCCFamily_iff hcap0 hf).2 hB,
          (edgeEndpoints_subset_iff _ B).2 ⟨haB, hbB⟩⟩).not_isDummyIIEdge hdR
    have ht_not : t ∉ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
      exact ⟨(Flow.isMaximum_iff_not_positiveReachable hst f).1 hf,
        (not_positiveReachable_of_isDummyIIEdge hcap hst hpath hf d hdR).2⟩
    have hS : IsMinStCut cap s t S := by
      rw [isMinStCut_iff_residualClosed hst hf S]
      refine ⟨hsS, ht_not, fun x y r hx hr ↦ Finset.mem_filter.2 ⟨Finset.mem_univ y, ?_⟩⟩
      rcases (Finset.mem_filter.1 hx).2 with hsx | hbx
      · exact Or.inl (hsx.tail r hr)
      · exact Or.inr (hbx.tail r hr)
    have hu_not : u ∉ S := by
      intro huS
      have hclosed := (isMinStCut_iff_residualClosed hst hf S).1 hS
      exact ha_not (hup.mem_of_mem huS fun _ _ r hx hr ↦ hclosed.2.2 r hx hr)
    exact ⟨S, hS, hu_not, hvS⟩
  · rintro ⟨S, hS, huS, hvS⟩
    refine ⟨hdummy, ?_⟩
    by_contra hnoR
    push Not at hnoR
    obtain ⟨ℬ', hℬ', hS_eq⟩ := exists_subset_maxFlowSCCFamily_sUnion_eq hcap hst hS
    have hwalk_iff : ∀ {x y : V} (w : ArrowWalk Q x y),
        (∀ r ∈ w.arrows, IsDummyEdge cap s t r.2.2) →
        (∀ r ∈ w.arrows, ¬ IsDummyIIEdge cap s t r.2.2) →
        (x ∈ S ↔ y ∈ S) := by
      intro x y w hw hnoR_w
      induction w with
      | nil => exact Iff.rfl
      | @cons z₁ z₂ w' e ih =>
        change ArrowWalk Q x z₁ at w'
        change Q z₁ z₂ at e
        have hw' : ∀ r ∈ w'.arrows, IsDummyEdge cap s t r.2.2 := fun r hr ↦
          hw r (by simp [ArrowWalk.arrows_cons, hr])
        have hnoR' : ∀ r ∈ w'.arrows, ¬ IsDummyIIEdge cap s t r.2.2 := fun r hr ↦
          hnoR_w r (by simp [ArrowWalk.arrows_cons, hr])
        have he_dummy : IsDummyEdge cap s t e :=
          hw ⟨z₁, z₂, e⟩ (by simp [ArrowWalk.arrows_cons])
        have he_notR : ¬ IsDummyIIEdge cap s t e :=
          hnoR_w ⟨z₁, z₂, e⟩ (by simp [ArrowWalk.arrows_cons])
        have heC : IsDummyIEdge cap s t e :=
          ((isDummyEdge_iff_isDummyIEdge_or_isDummyIIEdge hcap0 (hcap e)).1 he_dummy).resolve_right
            he_notR
        obtain ⟨B, hB, hsub⟩ := (isDummyIEdge_iff_exists_mem_maxFlowSCCFamily hcap s t e).1 heC
        rw [edgeEndpoints_mk, Set.insert_subset_iff, Set.singleton_subset_iff] at hsub
        have hz_iff : z₁ ∈ S ↔ z₂ ∈ S := by
          constructor
          · intro hz1
            have hz1' : z₁ ∈ (S : Set V) := hz1
            rw [hS_eq] at hz1'
            obtain ⟨B', hB', hz1B'⟩ := Set.mem_sUnion.1 hz1'
            have hBB' : B = B' := by
              by_contra hne
              exact Set.disjoint_left.1
                (pairwise_disjoint_maxFlowSCCFamily cap hcap0 s t hB (hℬ' hB') hne)
                hsub.1 hz1B'
            have hz2' : z₂ ∈ (S : Set V) := hS_eq ▸ Set.mem_sUnion.2 ⟨B', hB', hBB' ▸ hsub.2⟩
            exact hz2'
          · intro hz2
            have hz2' : z₂ ∈ (S : Set V) := hz2
            rw [hS_eq] at hz2'
            obtain ⟨B', hB', hz2B'⟩ := Set.mem_sUnion.1 hz2'
            have hBB' : B = B' := by
              by_contra hne
              exact Set.disjoint_left.1
                (pairwise_disjoint_maxFlowSCCFamily cap hcap0 s t hB (hℬ' hB') hne)
                hsub.2 hz2B'
            have hz1' : z₁ ∈ (S : Set V) := hS_eq ▸ Set.mem_sUnion.2 ⟨B', hB', hBB' ▸ hsub.1⟩
            exact hz1'
        exact (ih hw' hnoR').trans hz_iff
    exact huS ((hwalk_iff p hdummy fun r hr ↦ hnoR r hr).2 hvS)

/-- **Corollary 4.7.** Under positive capacities, `s ≠ t`, and the standing
assumption `DummyIILiesOnStPath`, the dummy II edge set `R` equals the union of `δ⁻(S)` over all
minimum `s`–`t` cuts `S`. -/
theorem dummyIIEdges_eq_iUnion_inCutEdges
    {cap : Assignment Q K} (hcap : ∀ ⦃u v : V⦄ (e : Q u v), 0 < cap e) {s t : V} (hst : s ≠ t)
    (hpath : DummyIILiesOnStPath cap s t) :
    dummyIIEdges cap s t = ⋃ S ∈ minStCutSides cap s t, inCutEdges Q S := by
  have hcap0 : 0 ≤ cap := fun _ _ e' ↦ (hcap e').le
  ext ⟨u, v, e⟩
  simp only [mem_dummyIIEdges_iff, Set.mem_iUnion, mem_minStCutSides_iff, mem_inCutEdges_iff,
    exists_prop]
  constructor
  · intro hR
    let p : ArrowWalk Q u v := (ArrowWalk.nil u).cons e
    have hdummy : IsDummyPath cap s t p := by
      intro a ha
      simp only [p, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
        List.mem_singleton] at ha
      subst ha
      exact fun hA ↦ IsEssentialEdge.not_isDummyIIEdge hcap0 (hcap e) hA hR
    have hjump : IsJump cap s t p :=
      ⟨hdummy, ⟨u, v, e⟩, by simp [p, ArrowWalk.arrows_cons], hR⟩
    exact (isJump_iff_exists_isMinStCut hcap hst hpath hdummy).1 hjump
  · rintro ⟨S, hS, huS, hvS⟩
    rcases isEssentialEdge_or_isDummyIEdge_or_isDummyIIEdge hcap0 s t e with hA | hC | hR
    · have hbwd := (isMinStCut_implies_essentialEdges_closed hcap hst hS).2.2.2 e hvS hA
      exact (huS hbwd).elim
    · obtain ⟨ℬ', hℬ', hS_eq⟩ := exists_subset_maxFlowSCCFamily_sUnion_eq hcap hst hS
      obtain ⟨B, hB, hsub⟩ := (isDummyIEdge_iff_exists_mem_maxFlowSCCFamily hcap s t e).1 hC
      rw [edgeEndpoints_mk, Set.insert_subset_iff, Set.singleton_subset_iff] at hsub
      have hvS' : v ∈ (S : Set V) := hvS
      rw [hS_eq] at hvS'
      obtain ⟨B', hB', hvB'⟩ := Set.mem_sUnion.1 hvS'
      have hBB' : B = B' := by
        by_contra hne
        exact Set.disjoint_left.1
          (pairwise_disjoint_maxFlowSCCFamily cap hcap0 s t hB (hℬ' hB') hne) hsub.2 hvB'
      have huS' : u ∈ (S : Set V) := hS_eq ▸ Set.mem_sUnion.2 ⟨B', hB', hBB' ▸ hsub.1⟩
      exact (huS huS').elim
    · exact hR

end CutDecompositions

/-! ### Counterexample to the Converse of Corollary 4.2 -/

section CorollaryDecCutCounterexample

/-- **Counterexample witness to the converse of Corollary 4.2.** On a
5-vertex network `V = Fin 5` (`s = 0`, `t = 4`) with positive capacities where `C ≠ ∅`, the cut
`S = {0, 2}` satisfies `s ∈ S`, `t ∉ S`, forward closure for `(x, y) ∈ E \ A`, and backward
closure for `(y, x) ∈ A`, yet `S` is not a minimum `s`–`t` cut (`cap(δ⁺(S)) = 4 > 3`). -/
theorem not_isMinStCut_of_essentialEdges_closed_witness :
    ∃ (Q : Fin 5 → Fin 5 → Type) (_ : ∀ u v, Fintype (Q u v))
      (cap : Assignment Q ℝ) (_ : ∀ ⦃u v : Fin 5⦄ (e : Q u v), 0 < cap e),
      let S : Finset (Fin 5) := {0, 2}
      (0 : Fin 5) ∈ S ∧ (4 : Fin 5) ∉ S ∧
      (∀ ⦃u v : Fin 5⦄ (e : Q u v), u ∈ S → ¬ IsEssentialEdge cap 0 4 e → v ∈ S) ∧
      (∀ ⦃u v : Fin 5⦄ (e : Q v u), u ∈ S → IsEssentialEdge cap 0 4 e → v ∈ S) ∧
      ¬ IsMinStCut cap 0 4 S := by
  let P : Fin 5 → Fin 5 → Prop := fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 1) ∨
    (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 4) ∨ (u = 1 ∧ v = 2)
  let Q : Fin 5 → Fin 5 → Type := fun u v ↦ PLift (P u v)
  let cap : Assignment Q ℝ := fun u v _ ↦
    if (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 4) then 2 else 1
  have hcap : ∀ ⦃u v : Fin 5⦄ (e : Q u v), 0 < cap e := fun u v _ ↦ by
    dsimp [cap]; split_ifs <;> norm_num
  have hcap0 : 0 ≤ cap := fun _ _ e' ↦ (hcap e').le
  have hsum_f : ∀ (g : Assignment Q ℝ) (a b : Fin 5),
      (∑ e : Q a b, g e) = if h : P a b then g ⟨h⟩ else 0 := by
    intro g a b
    split_ifs with h
    · exact Finset.sum_eq_single_of_mem (⟨h⟩ : Q a b) (Finset.mem_univ _)
        fun b' _ hb ↦ absurd (Subsingleton.elim b' _) hb
    · exact Finset.sum_eq_zero fun e _ ↦ (h e.down).elim
  have harrow_fin5 : ∀ (g : Assignment Q ℝ) (T : Finset (Fin 5)),
      arrowSum g T Tᶜ = ∑ x : Fin 5, ∑ y : Fin 5,
        if x ∈ T ∧ y ∉ T then (if h : P x y then g ⟨h⟩ else 0) else 0 := fun g T ↦ by
    simp [arrowSum_eq_sum_ite, hsum_f]
  let g₁ : Assignment Q ℝ := fun u v _ ↦
    if (u = 0 ∧ v = 1) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 1) ∨ (u = 2 ∧ v = 4) then 1
    else if (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 4) then 2 else 0
  let f₁ : Flow cap 0 4 := {
    toFun := g₁
    mem_Icc := ⟨fun u v _ ↦ by dsimp [g₁]; split_ifs <;> norm_num,
      fun u v _ ↦ by fin_cases u <;> fin_cases v <;> simp [cap, g₁]⟩
    conserve := fun v hv0 hv4 ↦ by
      fin_cases v
      · exact (hv0 rfl).elim
      · simp only [excessAt_def, Fin.sum_univ_five, hsum_f]; simp [g₁, P]; norm_num
      · simp only [excessAt_def, Fin.sum_univ_five, hsum_f]; simp [g₁, P]
      · simp only [excessAt_def, Fin.sum_univ_five, hsum_f]; simp [g₁, P]; norm_num
      · exact (hv4 rfl).elim
    excessAt_sink_nonneg := by
      simp only [excessAt_def, Fin.sum_univ_five, hsum_f]; simp [g₁, P]; norm_num
  }
  let g₂ : Assignment Q ℝ := fun u v _ ↦
    if (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 4) ∨ (u = 1 ∧ v = 2) then 1
    else if (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 4) then 2 else 0
  let f₂ : Flow cap 0 4 := {
    toFun := g₂
    mem_Icc := ⟨fun u v _ ↦ by dsimp [g₂]; split_ifs <;> norm_num,
      fun u v _ ↦ by fin_cases u <;> fin_cases v <;> simp [cap, g₂]⟩
    conserve := fun v hv0 hv4 ↦ by
      fin_cases v
      · exact (hv0 rfl).elim
      · simp only [excessAt_def, Fin.sum_univ_five, hsum_f]; simp [g₂, P]
      · simp only [excessAt_def, Fin.sum_univ_five, hsum_f]; simp [g₂, P]
      · simp only [excessAt_def, Fin.sum_univ_five, hsum_f]; simp [g₂, P]
      · exact (hv4 rfl).elim
    excessAt_sink_nonneg := by
      simp only [excessAt_def, Fin.sum_univ_five, hsum_f]; simp [g₂, P]; norm_num
  }
  have hf₁_val : f₁.val = 3 := by
    rw [← flow_val_eq_arrowSum_source f₁]
    simp only [arrowSum_def, Fin.sum_univ_five, hsum_f]; simp [f₁, g₁, P]; norm_num
  have hval_le : ∀ f : Flow cap 0 4, f.val ≤ 3 := by
    intro f
    have h1 := f.val_le_arrowSum (S := {0}) (by decide) (by decide)
    have hcap_s : arrowSum cap {0} {0}ᶜ = 3 := by
      rw [harrow_fin5]; simp [Fin.sum_univ_five, cap, P]; norm_num
    linarith
  have hf₁_max : f₁.IsMaximum := by
    rw [Flow.isMaximum_iff]; intro f; rw [hf₁_val]; exact hval_le f
  have hf₂_val : f₂.val = 3 := by
    rw [← flow_val_eq_arrowSum_source f₂]
    simp only [arrowSum_def, Fin.sum_univ_five, hsum_f]; simp [f₂, g₂, P]; norm_num
  have hf₂_max : f₂.IsMaximum := by
    rw [Flow.isMaximum_iff]; intro f; rw [hf₂_val]; exact hval_le f
  have hnotA_mid : ∀ ⦃u v : Fin 5⦄ (e : Q u v),
      ¬ ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 4)) →
      ¬ IsEssentialEdge cap 0 4 e := by
    intro u v e hnot hA
    have h1 := hA f₁ hf₁_max
    have h2 := hA f₂ hf₂_max
    rcases e with ⟨he⟩
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp at hnot
    · simp at hnot
    · simp [f₂, g₂, cap] at h2
    · simp [f₁, g₁, cap] at h1
    · simp at hnot
    · simp at hnot
    · simp [f₁, g₁, cap] at h1
  have hA_src_sink : ∀ ⦃u v : Fin 5⦄ (e : Q u v),
      ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 4)) →
      IsEssentialEdge cap 0 4 e := by
    intro u v e hcase f hf
    have hval3 : f.val = 3 := (isMaximum_flow_val_eq hf hf₁_max).trans hf₁_val
    have hsrc : f.val = arrowSum f.toFun {0} {0}ᶜ - arrowSum f.toFun {0}ᶜ {0} :=
      flow_val_eq_arrowSum_sub f (by decide) (by decide)
    have hsink : f.val = arrowSum f.toFun {4}ᶜ {4} - arrowSum f.toFun {4} {4}ᶜ :=
      flow_val_eq_arrowSum_sub f (by decide) (by decide)
    have hle01 := f.le_upper (⟨by simp [P]⟩ : Q 0 1)
    have hle03 := f.le_upper (⟨by simp [P]⟩ : Q 0 3)
    have hle14 := f.le_upper (⟨by simp [P]⟩ : Q 1 4)
    have hle24 := f.le_upper (⟨by simp [P]⟩ : Q 2 4)
    simp only [arrowSum_def, hsum_f] at hsrc hsink
    have hsrc' : f.val = f.toFun (⟨by simp [P]⟩ : Q 0 1) + f.toFun (⟨by simp [P]⟩ : Q 0 3) := by
      calc f.val = ∑ x ∈ ({0}ᶜ : Finset (Fin 5)),
              if h : P 0 x then f.toFun ⟨h⟩ else 0 := by simpa [P] using hsrc
        _ = ∑ x : Fin 5, if h : P 0 x then f.toFun ⟨h⟩ else 0 :=
              Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ by
                have hx0 : x = 0 := by simpa using hx
                subst hx0; simp [P]
        _ = f.toFun (⟨by simp [P]⟩ : Q 0 1) + f.toFun (⟨by simp [P]⟩ : Q 0 3) := by
              simp [Fin.sum_univ_five, P]
    have hsink' : f.val = f.toFun (⟨by simp [P]⟩ : Q 1 4) + f.toFun (⟨by simp [P]⟩ : Q 2 4) := by
      calc f.val = ∑ x ∈ ({4}ᶜ : Finset (Fin 5)),
              if h : P x 4 then f.toFun ⟨h⟩ else 0 := by simpa [P] using hsink
        _ = ∑ x : Fin 5, if h : P x 4 then f.toFun ⟨h⟩ else 0 :=
              Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ by
                have hx4 : x = 4 := by simpa using hx
                subst hx4; simp [P]
        _ = f.toFun (⟨by simp [P]⟩ : Q 1 4) + f.toFun (⟨by simp [P]⟩ : Q 2 4) := by
              simp [Fin.sum_univ_five, P]
    simp only [cap] at hle01 hle03 hle14 hle24
    norm_num at hle01 hle03 hle14 hle24
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · simp [cap]; linarith
  let S : Finset (Fin 5) := {0, 2}
  refine ⟨Q, inferInstance, cap, hcap, by decide, by decide, ?_, ?_, ?_⟩
  · intro u v e hu hnotA
    have hu02 : u = 0 ∨ u = 2 := by simpa [S] using hu
    have heP : P u v := e.down
    rcases hu02 with rfl | rfl
    · rcases heP with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd (hA_src_sink e (by simp)) hnotA
      · exact absurd (hA_src_sink e (by simp)) hnotA
      · simp at h1
      · simp at h1
      · simp at h1
      · simp at h1
      · simp at h1
    · rcases heP with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨h1, _⟩
      · simp at h1
      · simp at h1
      · simp at h1
      · simp at h1
      · simp at h1
      · exact absurd (hA_src_sink e (by simp)) hnotA
      · simp at h1
  · intro u v e hu hA
    have hu02 : u = 0 ∨ u = 2 := by simpa [S] using hu
    have heP : P v u := e.down
    rcases hu02 with rfl | rfl
    · rcases heP with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;>
        simp at h2
    · rcases heP with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨rfl, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨rfl, _⟩
      · simp at h2
      · simp at h2
      · exact absurd hA (hnotA_mid e (by simp))
      · simp at h2
      · simp at h2
      · simp at h2
      · exact absurd hA (hnotA_mid e (by simp))
  · intro hmin
    have hle := hmin.arrowSum_le (T := {0}) (by decide) (by decide)
    have hS_cap : arrowSum cap S Sᶜ = 4 := by
      rw [harrow_fin5]; simp [S, Fin.sum_univ_five, cap, P]; norm_num
    have h0_cap : arrowSum cap {0} {0}ᶜ = 3 := by
      rw [harrow_fin5]; simp [Fin.sum_univ_five, cap, P]; norm_num
    linarith

end CorollaryDecCutCounterexample

end Papers.arxiv_2410_15718
