module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhixiao Xiong, Fangyu Zong, Huigen Ye, Hua
   Xu, "NeuralQP: A General Hypergraph-based Optimization Framework for Large-scale QCQPs",
   arXiv:2410.03720, https://arxiv.org/abs/2410.03720. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03720.UniEGNN

/-!
# VRH Workspace, Power-Sum Multiset Decoding, and Role Uniformity

Formalizes bounded-cardinality power-sum multiset decoding, role-degree uniformity on
`fullVarRelHypergraph`, distributed `K`-register workspaces, slot packing/unpacking, and the
`VRHSimulates` contract lifting register-machine state transitions to `SUM`+`MEAN` `UniEGNNNet`s
from `arXiv:2410.03720v1` (`main.tex`, Appendix B.3) under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2410.03720».multiset_eq_of_pow_sum_eq`,
  `Papers.«arxiv-2410.03720».decodeMultisetInf`,
  `Papers.«arxiv-2410.03720».decodeMultisetInf_pow_sum`: bounded-cardinality multiset recovery.
- `Papers.«arxiv-2410.03720».vrhRole`, `Papers.«arxiv-2410.03720».vrhRoleDeg`,
  `Papers.«arxiv-2410.03720».card_edgeNbrMultiset_fullVarRelHypergraph`: role uniformity.
- `Papers.«arxiv-2410.03720».VRHWorkspace`, `Papers.«arxiv-2410.03720».vrhHiddenDim`,
  `Papers.«arxiv-2410.03720».vrhEmbedVertex`, `Papers.«arxiv-2410.03720».vrhEmbedEdge`,
  `Papers.«arxiv-2410.03720».VRHEdgeValid`, `Papers.«arxiv-2410.03720».VRHSimulates`,
  `Papers.«arxiv-2410.03720».UniEGNNNet.ofVRHSimulates`: `SUM`+`MEAN` register simulation.

## Source correspondence

- Appendix B.3 (`main.tex:804-875`): `multiset_eq_of_pow_sum_eq`, `decodeMultisetInf`,
  `decodeMultisetInf_pow_sum`, `vrhRole`, `vrhRoleDeg`, `VRHWorkspace`, `VRHSimulates`,
  `UniEGNNNet.ofVRHSimulates`.
-/

public section

namespace Papers.arxiv_2410_03720

open Matrix
open scoped Hypergraph

/-! ### Power-sum multiset injectivity and bounded-cardinality `Finset.inf'` decoding -/

private theorem sum_map_eq_sum_count {U : Finset ℝ} {m : Multiset ℝ} (hm : ∀ x ∈ m, x ∈ U)
    (f : ℝ → ℝ) : (m.map f).sum = ∑ u ∈ U, (m.count u : ℝ) * f u := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ∈ U := hm a (Multiset.mem_cons_self a s)
    rw [Multiset.map_cons, Multiset.sum_cons, ih fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx)]
    have hsplit : ∀ u ∈ U, ((a ::ₘ s).count u : ℝ) * f u =
        (if u = a then f u else 0) + (s.count u : ℝ) * f u := fun u _ ↦ by
      rw [Multiset.count_cons]; split_ifs <;> push_cast <;> ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' U a f,
      ite_eq_left_iff.mpr fun hna ↦ absurd ha hna]

private theorem eq_zero_of_sum_pow_eq_zero :
    ∀ (U : Finset ℝ) (d : ℝ → ℝ) (K : ℕ), U.card ≤ K + 1 →
      (∀ k ≤ K, ∑ u ∈ U, d u * u ^ k = 0) → ∀ u ∈ U, d u = 0 := by
  classical
  intro U; induction U using Finset.induction_on with
  | empty => exact fun _ _ _ _ _ hu ↦ False.elim (Finset.notMem_empty _ hu)
  | insert a s ha ih =>
    intro d K hcard hsum; rw [Finset.card_insert_of_notMem ha] at hcard
    cases K with
    | zero =>
      have hs0 : s = ∅ := Finset.card_eq_zero.mp (by omega); subst hs0
      have h0 := hsum 0 (le_refl 0)
      simp only [Finset.sum_insert ha, Finset.sum_empty, add_zero, pow_zero, mul_one] at h0
      exact fun u hu ↦ (Finset.mem_singleton.mp hu) ▸ h0
    | succ K' =>
      have hshift : ∀ k ≤ K', ∑ u ∈ s, (d u * (u - a)) * u ^ k = 0 := fun k hk ↦ by
        have h1 := hsum (k + 1) (by omega); have h0 := hsum k (by omega)
        rw [Finset.sum_insert ha] at h1 h0
        have ha_c : d a * a ^ (k + 1) - a * (d a * a ^ k) = 0 := by rw [pow_succ']; ring
        have hsub : (∑ x ∈ s, d x * x ^ (k + 1)) - a * ∑ x ∈ s, d x * x ^ k =
            ∑ u ∈ s, (d u * (u - a)) * u ^ k := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun u _ ↦ by rw [pow_succ']; ring
        linear_combination h1 - a * h0 - ha_c - hsub
      have hd_s : ∀ u ∈ s, d u = 0 := fun u hu ↦
        (mul_eq_zero.mp (ih (fun x ↦ d x * (x - a)) K' (by omega) hshift u hu)).resolve_right
          (sub_ne_zero.mpr (ne_of_mem_of_not_mem hu ha))
      have h0 := hsum 0 (by omega)
      rw [Finset.sum_insert ha, pow_zero, mul_one,
        Finset.sum_eq_zero fun u hu ↦ by simp [hd_s u hu], add_zero] at h0
      exact fun u hu ↦ (Finset.mem_insert.mp hu).elim (fun h ↦ h ▸ h0) (hd_s u)

/-- Two real multisets of cardinality at most `N` with identical power sums of degrees `0..2N`
are equal. -/
theorem multiset_eq_of_pow_sum_eq {N : ℕ} {s t : Multiset ℝ} (hs : s.card ≤ N) (ht : t.card ≤ N)
    (hpow : ∀ k : Fin (2 * N + 1), (s.map (· ^ (k : ℕ))).sum = (t.map (· ^ (k : ℕ))).sum) :
    s = t := by
  classical
  let U : Finset ℝ := (s + t).toFinset
  have hUcard : U.card ≤ 2 * N + 1 := by
    have hle : U.card ≤ (s + t).card := Multiset.toFinset_card_le (s + t)
    rw [Multiset.card_add] at hle; omega
  have hsU : ∀ x ∈ s, x ∈ U := fun x hx ↦
    Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl hx))
  have htU : ∀ x ∈ t, x ∈ U := fun x hx ↦
    Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inr hx))
  have hdiff : ∀ k ≤ 2 * N, ∑ u ∈ U, ((s.count u : ℝ) - (t.count u : ℝ)) * u ^ k = 0 := by
    intro k hk; have heq := hpow ⟨k, by omega⟩
    rw [sum_map_eq_sum_count hsU, sum_map_eq_sum_count htU] at heq
    have hsub := sub_eq_zero.mpr heq; rw [← Finset.sum_sub_distrib] at hsub
    simpa [sub_mul] using hsub
  have hzero := eq_zero_of_sum_pow_eq_zero U (fun u ↦ (s.count u : ℝ) - (t.count u : ℝ))
    (2 * N) hUcard hdiff
  rw [Multiset.ext]; intro u; by_cases hu : u ∈ U
  · exact Nat.cast_inj (R := ℝ).mp (sub_eq_zero.mp (hzero u hu))
  · rw [Multiset.count_eq_zero_of_notMem fun h ↦ hu (hsU u h),
      Multiset.count_eq_zero_of_notMem fun h ↦ hu (htU u h)]

/-- Decodes the minimum element of a nonempty real multiset of size at most `N` from its power
sums of degrees `0..2N`, defaulting to `0` outside the valid power-sum image. -/
noncomputable def decodeMultisetInf (N : ℕ) (p : Fin (2 * N + 1) → ℝ) : ℝ := by
  classical
  exact if h : ∃ ms : Multiset ℝ, ms.card ≤ N ∧ ms ≠ 0 ∧
      ∀ k : Fin (2 * N + 1), (ms.map (· ^ (k : ℕ))).sum = p k then
    let ms := Classical.choose h
    have hne : ms.toFinset.Nonempty := by
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero (Classical.choose_spec h).2.1
      exact ⟨x, Multiset.mem_toFinset.mpr hx⟩
    ms.toFinset.inf' hne id
  else 0

/-- Exact `Finset.inf'` recovery from the power sums of degrees `0..2N` on any nonempty `Finset`
of cardinality at most `N`. -/
theorem decodeMultisetInf_pow_sum {N : ℕ} {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (hcard : s.card ≤ N) (f : ι → ℝ) :
    decodeMultisetInf N (fun k ↦ ∑ i ∈ s, (f i) ^ (k : ℕ)) = s.inf' hs f := by
  classical
  let ms₀ : Multiset ℝ := s.val.map f
  have hms₀ : ms₀.card ≤ N ∧ ms₀ ≠ 0 ∧
      ∀ k : Fin (2 * N + 1), (ms₀.map (· ^ (k : ℕ))).sum = ∑ i ∈ s, (f i) ^ (k : ℕ) := by
    obtain ⟨i₀, hi₀⟩ := hs
    refine ⟨by simpa [ms₀] using hcard, fun h0 ↦ ?_, fun k ↦ ?_⟩
    · have hm : f i₀ ∈ ms₀ := Multiset.mem_map.mpr ⟨i₀, hi₀, rfl⟩
      rw [h0] at hm; exact Multiset.notMem_zero _ hm
    · change ((s.val.map f).map (· ^ (k : ℕ))).sum = (s.val.map fun i ↦ (f i) ^ (k : ℕ)).sum
      rw [Multiset.map_map]; rfl
  have hex : ∃ ms : Multiset ℝ, ms.card ≤ N ∧ ms ≠ 0 ∧
      ∀ k : Fin (2 * N + 1), (ms.map (· ^ (k : ℕ))).sum = ∑ i ∈ s, (f i) ^ (k : ℕ) := ⟨ms₀, hms₀⟩
  rw [decodeMultisetInf, dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨hc, _, hp⟩ := Classical.choose_spec hex
  have heq : Classical.choose hex = ms₀ :=
    multiset_eq_of_pow_sum_eq hc hms₀.1 fun k ↦ (hp k).trans (hms₀.2.2 k).symm
  apply le_antisymm
  · rw [Finset.le_inf'_iff]; intro i hi; refine Finset.inf'_le id ?_
    rw [Multiset.mem_toFinset, heq]; exact Multiset.mem_map.mpr ⟨i, hi, rfl⟩
  · rw [Finset.le_inf'_iff]; intro x hx
    rw [Multiset.mem_toFinset, heq, Multiset.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx; exact Finset.inf'_le f hi

/-! ### Role-degree uniformity on `fullVarRelHypergraph` -/

/-- Five-role vertex classification on `VRHVertex n m`. -/
def vrhRole {n m : ℕ} : VRHVertex n m → Fin 5
  | .var _ => 0 | .degZero => 1 | .degTwo => 2 | .constraint _ => 3 | .obj => 4

@[simp, grind =] theorem vrhRole_var {n m : ℕ} (i : Fin n) :
    vrhRole (.var i : VRHVertex n m) = 0 := by unfold vrhRole; rfl
@[simp, grind =] theorem vrhRole_degZero {n m : ℕ} :
    vrhRole (.degZero : VRHVertex n m) = 1 := by unfold vrhRole; rfl
@[simp, grind =] theorem vrhRole_degTwo {n m : ℕ} :
    vrhRole (.degTwo : VRHVertex n m) = 2 := by unfold vrhRole; rfl
@[simp, grind =] theorem vrhRole_constraint {n m : ℕ} (k : Fin m) :
    vrhRole (.constraint k : VRHVertex n m) = 3 := by unfold vrhRole; rfl
@[simp, grind =] theorem vrhRole_obj {n m : ℕ} :
    vrhRole (.obj : VRHVertex n m) = 4 := by unfold vrhRole; rfl

@[simp] theorem vrhInitVertexFeat_zero {n m : ℕ} (I : QCQP n m) (v : VRHVertex n m) :
    vrhInitVertexFeat I v 0 = ((vrhRole v : ℕ) : ℝ) := by cases v <;> simp

private def vrhPerm {n m : ℕ} (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) :
    VRHVertex n m ≃ VRHVertex n m where
  toFun | .var i => .var (σ i) | .degZero => .degZero | .degTwo => .degTwo
        | .constraint k => .constraint (τ k) | .obj => .obj
  invFun | .var i => .var (σ.symm i) | .degZero => .degZero | .degTwo => .degTwo
         | .constraint k => .constraint (τ.symm k) | .obj => .obj
  left_inv v := by cases v <;> simp
  right_inv v := by cases v <;> simp

private theorem image_vrhPerm_mem_full {n m : ℕ} (σ : Equiv.Perm (Fin n))
    (τ : Equiv.Perm (Fin m)) {e : Set (VRHVertex n m)}
    (he : e ∈ E(fullVarRelHypergraph n m)) : (vrhPerm σ τ '' e) ∈ E(fullVarRelHypergraph n m) := by
  rw [mem_fullVarRelHypergraph_edgeSet_iff] at he ⊢
  rcases he with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, j, hij, rfl⟩) |
      ((⟨k, i, rfl⟩ | ⟨k, i, rfl⟩) | ⟨k, i, j, hij, rfl⟩)
  · exact Or.inl (Or.inl (Or.inl ⟨σ i, by simp [vrhPerm]⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨σ i, by simp [vrhPerm]⟩))
  · exact Or.inl (Or.inr ⟨σ i, σ j, σ.injective.ne hij, by simp [vrhPerm]⟩)
  · exact Or.inr (Or.inl (Or.inl ⟨τ k, σ i, by simp [vrhPerm]⟩))
  · exact Or.inr (Or.inl (Or.inr ⟨τ k, σ i, by simp [vrhPerm]⟩))
  · exact Or.inr (Or.inr ⟨τ k, σ i, σ j, σ.injective.ne hij, by simp [vrhPerm]⟩)

private theorem card_edgeNbr_vrhPerm {n m : ℕ} (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    {D₁ D₂ : Type*} (hE₁ : E(fullVarRelHypergraph n m) → D₁)
    (hE₂ : E(fullVarRelHypergraph n m) → D₂) (v : VRHVertex n m) :
    (edgeNbrMultiset (fullVarRelHypergraph n m) hE₁ (vrhPerm σ τ v)).card =
      (edgeNbrMultiset (fullVarRelHypergraph n m) hE₂ v).card := by
  classical
  let H₀ := fullVarRelHypergraph n m; let _ : Fintype E(H₀) := Fintype.ofFinite E(H₀)
  let g := vrhPerm σ τ; have hg_symm : ⇑g.symm = ⇑(vrhPerm σ.symm τ.symm) := rfl
  rw [edgeNbrMultiset_def, edgeNbrMultiset_def, Multiset.card_map, Multiset.card_map,
    ← Finset.card_def, ← Finset.card_def]; symm
  refine Finset.card_bij (fun e _ ↦ ⟨g '' (e : Set _), image_vrhPerm_mem_full σ τ e.2⟩)
    (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext
      (Set.image_injective.mpr g.injective (Subtype.ext_iff.mp h))) (fun e' he' ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_hyperedgeNeighborhood_iff] at he ⊢
    exact ⟨image_vrhPerm_mem_full σ τ e.2, Set.mem_image_of_mem _ he.2⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      mem_hyperedgeNeighborhood_iff] at he' ⊢
    have hmem' : (g.symm '' (e' : Set _)) ∈ E(H₀) :=
      hg_symm ▸ image_vrhPerm_mem_full σ.symm τ.symm e'.2
    exact ⟨⟨g.symm '' (e' : Set _), hmem'⟩, ⟨hmem', ⟨g v, he'.2, g.symm_apply_apply v⟩⟩,
      Subtype.ext (by ext x; simp)⟩

/-- Incident hyperedge degree of each of the 5 vertex roles in `fullVarRelHypergraph n m`. -/
noncomputable def vrhRoleDeg (n m : ℕ) [NeZero n] [NeZero m] (r : Fin 5) : ℕ :=
  (edgeNbrMultiset (fullVarRelHypergraph n m) (fun _ ↦ ())
    (![.var 0, .degZero, .degTwo, .constraint 0, .obj] r)).card

/-- Vertex degree in `fullVarRelHypergraph n m` depends only on `(n, m, vrhRole v)`. -/
theorem card_edgeNbrMultiset_fullVarRelHypergraph {n m : ℕ} [NeZero n] [NeZero m] {D : Type*}
    (hE : E(fullVarRelHypergraph n m) → D) (v : VRHVertex n m) :
    (edgeNbrMultiset (fullVarRelHypergraph n m) hE v).card = vrhRoleDeg n m (vrhRole v) := by
  cases v with
  | var i => simpa [vrhRoleDeg, vrhPerm] using card_edgeNbr_vrhPerm (Equiv.swap 0 i) 1 hE _ (.var 0)
  | degZero => simpa [vrhRoleDeg, vrhPerm] using card_edgeNbr_vrhPerm 1 1 hE _ .degZero
  | degTwo => simpa [vrhRoleDeg, vrhPerm] using card_edgeNbr_vrhPerm 1 1 hE _ .degTwo
  | constraint k =>
    simpa [vrhRoleDeg, vrhPerm] using card_edgeNbr_vrhPerm 1 (Equiv.swap 0 k) hE _ (.constraint 0)
  | obj => simpa [vrhRoleDeg, vrhPerm] using card_edgeNbr_vrhPerm 1 1 hE _ .obj

/-- Every vertex role has strictly positive hyperedge degree when `n > 0` and `m > 0`. -/
theorem vrhRoleDeg_pos (n m : ℕ) [NeZero n] [NeZero m] (r : Fin 5) : 0 < vrhRoleDeg n m r := by
  classical
  let H₀ := fullVarRelHypergraph n m; let _ : Fintype E(H₀) := Fintype.ofFinite E(H₀)
  have hpos : ∀ (v : VRHVertex n m) (e : Set (VRHVertex n m)), e ∈ E(H₀) → v ∈ e →
      0 < (edgeNbrMultiset H₀ (fun _ ↦ ()) v).card := fun v e he hv ↦ by
    rw [edgeNbrMultiset_def, Multiset.card_map, ← Finset.card_def, Finset.card_pos]
    exact ⟨⟨e, he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      mem_hyperedgeNeighborhood_iff.mpr ⟨he, hv⟩⟩⟩
  have he0 : ({.var 0, .degZero, .obj} : Set (VRHVertex n m)) ∈ E(H₀) :=
    mem_fullVarRelHypergraph_edgeSet_iff.mpr (Or.inl (Or.inl (Or.inl ⟨0, rfl⟩)))
  have he2 : ({.var 0, .degTwo, .obj} : Set (VRHVertex n m)) ∈ E(H₀) :=
    mem_fullVarRelHypergraph_edgeSet_iff.mpr (Or.inl (Or.inl (Or.inr ⟨0, rfl⟩)))
  have hec : ({.var 0, .degZero, .constraint 0} : Set (VRHVertex n m)) ∈ E(H₀) :=
    mem_fullVarRelHypergraph_edgeSet_iff.mpr (Or.inr (Or.inl (Or.inl ⟨0, 0, rfl⟩)))
  fin_cases r
  · exact hpos (.var 0) _ he0 (by simp)
  · exact hpos .degZero _ he0 (by simp)
  · exact hpos .degTwo _ he2 (by simp)
  · exact hpos (.constraint 0) _ hec (by simp)
  · exact hpos .obj _ he0 (by simp)

/-! ### Distributed workspace, hidden-state slot packing, and `VRHSimulates` -/

/-- Distributed `K`-register workspace on variable, constraint, and objective nodes. -/
@[ext] structure VRHWorkspace (n m K : ℕ) : Type where
  /-- Per-variable `K`-dimensional register file. -/
  varReg : Fin n → Fin K → ℝ
  /-- Per-constraint `K`-dimensional register file. -/
  conReg : Fin m → Fin K → ℝ
  /-- Objective-node `K`-dimensional register file. -/
  objReg : Fin K → ℝ

/-- Hidden embedding dimension supporting `K`-register `SUM`+`MEAN` state machines on `(n, m)`. -/
def vrhHiddenDim (n m K : ℕ) : ℕ := 6 + 3 * K + (2 * max n m + 3)

theorem vrhHiddenDim_def (n m K : ℕ) :
    vrhHiddenDim n m K = 6 + 3 * K + (2 * max n m + 3) := by rfl

/-- Scratchpad vector type of size `2 * max n m + 3` used inside hyperedge message slots. -/
abbrev VRHScratch (n m : ℕ) : Type := Fin (2 * max n m + 3) → ℝ

/-- Scratchpad channel index `0`. -/
def vrhSIdx0 {n m : ℕ} : Fin (2 * max n m + 3) := ⟨0, by omega⟩
/-- Scratchpad channel index `1`. -/
def vrhSIdx1 {n m : ℕ} : Fin (2 * max n m + 3) := ⟨1, by omega⟩
/-- Scratchpad channel index `2`. -/
def vrhSIdx2 {n m : ℕ} : Fin (2 * max n m + 3) := ⟨2, by omega⟩

theorem vrhSIdx_ne {n m : ℕ} :
    (vrhSIdx0 (n := n) (m := m) ≠ vrhSIdx1) ∧ (vrhSIdx0 (n := n) (m := m) ≠ vrhSIdx2) ∧
      (vrhSIdx1 (n := n) (m := m) ≠ vrhSIdx2) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [vrhSIdx0, vrhSIdx1, vrhSIdx2]

/-- Extracts the 5-dimensional vertex role indicator slot from a hidden embedding. -/
def vrhSlotRole {n m K : ℕ} (x : Fin (vrhHiddenDim n m K) → ℝ) : Fin 5 → ℝ :=
  fun r ↦ x ⟨r.1, by simp [vrhHiddenDim_def]; omega⟩
/-- Extracts the scalar weight/feature slot `index 5` from a hidden embedding. -/
def vrhSlotW {n m K : ℕ} (x : Fin (vrhHiddenDim n m K) → ℝ) : ℝ :=
  x ⟨5, by simp [vrhHiddenDim_def]; omega⟩
/-- Extracts the variable `K`-register slot from a hidden embedding. -/
def vrhSlotVar {n m K : ℕ} (x : Fin (vrhHiddenDim n m K) → ℝ) : Fin K → ℝ :=
  fun j ↦ x ⟨6 + j.1, by simp [vrhHiddenDim_def]; omega⟩
/-- Extracts the constraint `K`-register slot from a hidden embedding. -/
def vrhSlotCon {n m K : ℕ} (x : Fin (vrhHiddenDim n m K) → ℝ) : Fin K → ℝ :=
  fun j ↦ x ⟨6 + K + j.1, by simp [vrhHiddenDim_def]; omega⟩
/-- Extracts the objective `K`-register slot from a hidden embedding. -/
def vrhSlotObj {n m K : ℕ} (x : Fin (vrhHiddenDim n m K) → ℝ) : Fin K → ℝ :=
  fun j ↦ x ⟨6 + 2 * K + j.1, by simp [vrhHiddenDim_def]; omega⟩
/-- Extracts the scratchpad slot from a hidden embedding. -/
def vrhSlotScr {n m K : ℕ} (x : Fin (vrhHiddenDim n m K) → ℝ) : VRHScratch n m :=
  fun j ↦ x ⟨6 + 3 * K + j.1, by simp [vrhHiddenDim_def]⟩

theorem vrhSlotScr_apply {n m K : ℕ} (x : Fin (vrhHiddenDim n m K) → ℝ)
    (j : Fin (2 * max n m + 3)) :
    vrhSlotScr x j = x ⟨6 + 3 * K + j.1, by simp [vrhHiddenDim_def]⟩ := by rfl

theorem vrhSlotAdd3 {n m K : ℕ} (a b c : Fin (vrhHiddenDim n m K) → ℝ) :
    (vrhSlotVar (a + b + c) = vrhSlotVar a + vrhSlotVar b + vrhSlotVar c) ∧
    (vrhSlotCon (a + b + c) = vrhSlotCon a + vrhSlotCon b + vrhSlotCon c) ∧
    (vrhSlotObj (a + b + c) = vrhSlotObj a + vrhSlotObj b + vrhSlotObj c) ∧
    (vrhSlotScr (a + b + c) = vrhSlotScr a + vrhSlotScr b + vrhSlotScr c) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem vrhSlotRole_add3 {n m K : ℕ} (a b c : Fin (vrhHiddenDim n m K) → ℝ) :
    vrhSlotRole (a + b + c) = vrhSlotRole a + vrhSlotRole b + vrhSlotRole c := by
  unfold vrhSlotRole; rfl

/-- Packs role, scalar weight, variable/constraint/objective registers, and scratchpad into
`ℝ^(vrhHiddenDim n m K)`. -/
def vrhPack {n m K : ℕ} (role : Fin 5 → ℝ) (w : ℝ)
    (vR cR oR : Fin K → ℝ) (scr : VRHScratch n m) : Fin (vrhHiddenDim n m K) → ℝ :=
  fun idx ↦
    if h0 : idx.1 < 5 then role ⟨idx.1, h0⟩
    else if h1 : idx.1 = 5 then w
    else if h2 : idx.1 < 6 + K then vR ⟨idx.1 - 6, by omega⟩
    else if h3 : idx.1 < 6 + 2 * K then cR ⟨idx.1 - (6 + K), by omega⟩
    else if h4 : idx.1 < 6 + 3 * K then oR ⟨idx.1 - (6 + 2 * K), by omega⟩
    else scr ⟨idx.1 - (6 + 3 * K), by have hi := idx.isLt; simp [vrhHiddenDim_def] at hi; omega⟩

@[simp] theorem vrhSlotRole_vrhPack {n m K : ℕ} (r : Fin 5 → ℝ) (w : ℝ)
    (vR cR oR : Fin K → ℝ) (s : VRHScratch n m) : vrhSlotRole (vrhPack r w vR cR oR s) = r := by
  ext j; simp [vrhSlotRole, vrhPack, j.isLt]

@[simp] theorem vrhSlotW_vrhPack {n m K : ℕ} (r : Fin 5 → ℝ) (w : ℝ)
    (vR cR oR : Fin K → ℝ) (s : VRHScratch n m) : vrhSlotW (vrhPack r w vR cR oR s) = w := by
  simp [vrhSlotW, vrhPack]

@[simp] theorem vrhSlotVar_vrhPack {n m K : ℕ} (r : Fin 5 → ℝ) (w : ℝ)
    (vR cR oR : Fin K → ℝ) (s : VRHScratch n m) : vrhSlotVar (vrhPack r w vR cR oR s) = vR := by
  ext j; dsimp [vrhSlotVar, vrhPack]
  split_ifs <;> first | omega | exact congrArg vR (Fin.ext (by dsimp; omega))

@[simp] theorem vrhSlotCon_vrhPack {n m K : ℕ} (r : Fin 5 → ℝ) (w : ℝ)
    (vR cR oR : Fin K → ℝ) (s : VRHScratch n m) : vrhSlotCon (vrhPack r w vR cR oR s) = cR := by
  ext j; dsimp [vrhSlotCon, vrhPack]
  split_ifs <;> first | omega | exact congrArg cR (Fin.ext (by dsimp; omega))

@[simp] theorem vrhSlotObj_vrhPack {n m K : ℕ} (r : Fin 5 → ℝ) (w : ℝ)
    (vR cR oR : Fin K → ℝ) (s : VRHScratch n m) : vrhSlotObj (vrhPack r w vR cR oR s) = oR := by
  ext j; dsimp [vrhSlotObj, vrhPack]
  split_ifs <;> first | omega | exact congrArg oR (Fin.ext (by dsimp; omega))

@[simp] theorem vrhSlotScr_vrhPack {n m K : ℕ} (r : Fin 5 → ℝ) (w : ℝ)
    (vR cR oR : Fin K → ℝ) (s : VRHScratch n m) : vrhSlotScr (vrhPack r w vR cR oR s) = s := by
  ext j; dsimp [vrhSlotScr, vrhPack]
  split_ifs <;> first | omega | exact congrArg s (Fin.ext (by dsimp; omega))

/-- Internal vertex embedding of `(I, ws, scr)` into `ℝ^(vrhHiddenDim n m K)`. -/
noncomputable def vrhVertexCode {n m K : ℕ} (I : QPInstance n m) (ws : VRHWorkspace n m K)
    (scr : VRHScratch n m) (v : VRHVertex n m) : Fin (vrhHiddenDim n m K) → ℝ :=
  vrhPack (Pi.single (vrhRole v) 1) (vrhInitVertexFeat I.toQCQP v 1)
    (match v with | .var i => ws.varReg i | _ => 0)
    (match v with | .constraint k => ws.conReg k | _ => 0)
    (match v with | .obj => ws.objReg | _ => 0)
    (match v with | .degZero => scr | _ => 0)

@[simp] theorem vrhVertexCode_var {n m K : ℕ} (I : QPInstance n m) (ws : VRHWorkspace n m K)
    (scr : VRHScratch n m) (i : Fin n) : vrhVertexCode I ws scr (.var i) =
      vrhPack (Pi.single 0 1) 0 (ws.varReg i) 0 0 0 := by
  unfold vrhVertexCode; simp [vrhRole]
@[simp] theorem vrhVertexCode_degZero {n m K : ℕ} (I : QPInstance n m) (ws : VRHWorkspace n m K)
    (scr : VRHScratch n m) : vrhVertexCode I ws scr .degZero =
      vrhPack (Pi.single 1 1) 0 0 0 0 scr := by
  unfold vrhVertexCode; simp [vrhRole]
@[simp] theorem vrhVertexCode_degTwo {n m K : ℕ} (I : QPInstance n m) (ws : VRHWorkspace n m K)
    (scr : VRHScratch n m) : vrhVertexCode I ws scr .degTwo =
      vrhPack (Pi.single 2 1) 0 0 0 0 0 := by
  unfold vrhVertexCode; simp [vrhRole]
@[simp] theorem vrhVertexCode_constraint {n m K : ℕ} (I : QPInstance n m) (ws : VRHWorkspace n m K)
    (scr : VRHScratch n m) (k : Fin m) : vrhVertexCode I ws scr (.constraint k) =
      vrhPack (Pi.single 3 1) (-I.b k) 0 (ws.conReg k) 0 0 := by
  unfold vrhVertexCode; simp [vrhRole]
@[simp] theorem vrhVertexCode_obj {n m K : ℕ} (I : QPInstance n m) (ws : VRHWorkspace n m K)
    (scr : VRHScratch n m) : vrhVertexCode I ws scr .obj =
      vrhPack (Pi.single 4 1) 0 0 0 ws.objReg 0 := by
  unfold vrhVertexCode; simp [vrhRole]

/-- Canonical vertex embedding of `(I, ws)` into `ℝ^(vrhHiddenDim n m K)`. -/
noncomputable def vrhEmbedVertex {n m K : ℕ} (I : QPInstance n m) (ws : VRHWorkspace n m K)
    (v : VRHVertex n m) : Fin (vrhHiddenDim n m K) → ℝ :=
  vrhVertexCode I ws 0 v

theorem vrhEmbedVertex_def {n m K : ℕ} (I : QPInstance n m) (ws : VRHWorkspace n m K) :
    vrhEmbedVertex I ws = vrhVertexCode I ws 0 := by rfl

/-- Canonical initial hyperedge embedding encoding `vrhEdgeWeight I.toQCQP`. -/
noncomputable def vrhEmbedEdge {n m K : ℕ} (I : QPInstance n m)
    (e : E(fullVarRelHypergraph n m)) : Fin (vrhHiddenDim n m K) → ℝ :=
  vrhPack 0 (vrhEdgeWeight I.toQCQP (e : Set _)) 0 0 0 0

/-- Hyperedge state invariant preserving `vrhEdgeWeight I.toQCQP` in the static edge slot. -/
def VRHEdgeValid {n m K : ℕ} (I : QPInstance n m)
    (hE : E(fullVarRelHypergraph n m) → Fin (vrhHiddenDim n m K) → ℝ) : Prop :=
  ∀ e, vrhSlotW (hE e) = vrhEdgeWeight I.toQCQP (e : Set _)

@[simp, grind =] theorem vrhEdgeValid_iff {n m K : ℕ} {I : QPInstance n m}
    {hE : E(fullVarRelHypergraph n m) → Fin (vrhHiddenDim n m K) → ℝ} :
    VRHEdgeValid I hE ↔ ∀ e, vrhSlotW (hE e) = vrhEdgeWeight I.toQCQP (e : Set _) := Iff.rfl

theorem vrhEdgeValid_vrhEmbedEdge {n m K : ℕ} (I : QPInstance n m) :
    VRHEdgeValid I (vrhEmbedEdge (K := K) I) := fun e ↦ by
  simp [vrhEmbedEdge]

/-- Decodes the active role index in `Fin 5` from a one-hot role vector. -/
noncomputable def vrhDecodeRole (r : Fin 5 → ℝ) : Fin 5 :=
  if r 0 = 1 then 0 else if r 1 = 1 then 1 else if r 2 = 1 then 2 else if r 3 = 1 then 3 else 4

@[simp] theorem vrhDecodeRole_single (r : Fin 5) : vrhDecodeRole (Pi.single r 1) = r := by
  fin_cases r <;> simp [vrhDecodeRole]

/-- Simulation predicate: a uniform `SUM`+`MEAN` layer stack realizes `step I` across all
`I` satisfying `P I` and all workspaces `ws` on `fullVarRelHypergraph n m`. -/
def VRHSimulates {n m K : ℕ} (P : QPInstance n m → Prop)
    (step : QPInstance n m → VRHWorkspace n m K → VRHWorkspace n m K) : Prop :=
  ∃ layers : List (UniEGNNLayer (Fin (vrhHiddenDim n m K) → ℝ)),
    (∀ L ∈ layers, L.IsSumMean) ∧
    ∀ (I : QPInstance n m), P I → ∀ (ws : VRHWorkspace n m K)
      (hE : E(fullVarRelHypergraph n m) → Fin (vrhHiddenDim n m K) → ℝ), VRHEdgeValid I hE →
      let st' := layers.foldl (fun st L ↦ L.eval (fullVarRelHypergraph n m) st)
        (vrhEmbedVertex I ws, hE)
      st'.1 = vrhEmbedVertex I (step I ws) ∧ VRHEdgeValid I st'.2

theorem vrhSimulates_iff {n m K : ℕ} {P : QPInstance n m → Prop}
    {step : QPInstance n m → VRHWorkspace n m K → VRHWorkspace n m K} :
    VRHSimulates P step ↔
      ∃ layers : List (UniEGNNLayer (Fin (vrhHiddenDim n m K) → ℝ)),
        (∀ L ∈ layers, L.IsSumMean) ∧
        ∀ (I : QPInstance n m), P I → ∀ (ws : VRHWorkspace n m K)
          (hE : E(fullVarRelHypergraph n m) → Fin (vrhHiddenDim n m K) → ℝ),
          VRHEdgeValid I hE →
          let st' := layers.foldl (fun st L ↦ L.eval (fullVarRelHypergraph n m) st)
            (vrhEmbedVertex I ws, hE)
          st'.1 = vrhEmbedVertex I (step I ws) ∧ VRHEdgeValid I st'.2 := Iff.rfl

theorem VRHSimulates.id {n m K : ℕ} (P : QPInstance n m → Prop) :
    VRHSimulates P (fun _ (ws : VRHWorkspace n m K) ↦ ws) :=
  ⟨[], by simp, fun _ _ _ _ hE ↦ ⟨rfl, hE⟩⟩

theorem VRHSimulates.mono {n m K : ℕ} {P Q : QPInstance n m → Prop}
    {step : QPInstance n m → VRHWorkspace n m K → VRHWorkspace n m K}
    (hPQ : ∀ I, Q I → P I) (h : VRHSimulates P step) : VRHSimulates Q step := by
  obtain ⟨ls, hSM, hEv⟩ := h; exact ⟨ls, hSM, fun I hQ ↦ hEv I (hPQ I hQ)⟩

theorem VRHSimulates.congr {n m K : ℕ} {P : QPInstance n m → Prop}
    {s₁ s₂ : QPInstance n m → VRHWorkspace n m K → VRHWorkspace n m K}
    (heq : ∀ I, P I → ∀ ws, s₁ I ws = s₂ I ws) (h : VRHSimulates P s₁) : VRHSimulates P s₂ := by
  obtain ⟨ls, hSM, hEv⟩ := h
  exact ⟨ls, hSM, fun I hP ws hE hv ↦ by rw [← heq I hP ws]; exact hEv I hP ws hE hv⟩

theorem VRHSimulates.append {n m K : ℕ} {P : QPInstance n m → Prop}
    {s₁ s₂ : QPInstance n m → VRHWorkspace n m K → VRHWorkspace n m K}
    (h₁ : VRHSimulates P s₁) (h₂ : VRHSimulates P s₂) :
    VRHSimulates P (fun I ws ↦ s₂ I (s₁ I ws)) := by
  obtain ⟨L₁, hSM₁, hEv₁⟩ := h₁; obtain ⟨L₂, hSM₂, hEv₂⟩ := h₂
  refine ⟨L₁ ++ L₂, fun L hL ↦ (List.mem_append.mp hL).elim (hSM₁ L) (hSM₂ L),
    fun I hP ws hE hv ↦ ?_⟩
  obtain ⟨hv₁, he₁⟩ := hEv₁ I hP ws hE hv
  dsimp only; rw [List.foldl_append]
  have hp : L₁.foldl (fun st L ↦ L.eval (fullVarRelHypergraph n m) st) (vrhEmbedVertex I ws, hE) =
      (vrhEmbedVertex I (s₁ I ws),
        (L₁.foldl (fun st L ↦ L.eval (fullVarRelHypergraph n m) st) (vrhEmbedVertex I ws, hE)).2) :=
    Prod.ext hv₁ rfl
  rw [hp]; exact hEv₂ I hP (s₁ I ws) _ he₁

theorem VRHSimulates.replicate {n m K : ℕ} {P : QPInstance n m → Prop}
    {s : QPInstance n m → VRHWorkspace n m K → VRHWorkspace n m K}
    (T : ℕ) (h : VRHSimulates P s) : VRHSimulates P (fun I ws ↦ (s I)^[T] ws) := by
  induction T with
  | zero => exact VRHSimulates.id P
  | succ T' ih => exact (ih.append h).congr fun _ _ _ ↦ (Function.iterate_succ_apply' _ T' _).symm

/-- Packages any `VRHSimulates` witness into a concrete `SUM`+`MEAN` `UniEGNNNet` acting on
`vrhInitVertexFeat I.toQCQP`, `vrhEdgeWeight I.toQCQP`, and dynamic node inputs. -/
noncomputable def UniEGNNNet.ofVRHSimulates {n m K dIn dOut : ℕ} {P : QPInstance n m → Prop}
    {step : QPInstance n m → VRHWorkspace n m K → VRHWorkspace n m K}
    (hSim : VRHSimulates P step) (initVar initCon initObj : (Fin dIn → ℝ) → Fin K → ℝ)
    (outVar outCon outObj : (Fin K → ℝ) → Fin dOut → ℝ) :
    UniEGNNNet (6 + dIn) 1 (vrhHiddenDim n m K) dOut where
  encV z :=
    let xS : Fin 6 → ℝ := fun j ↦ z (Fin.castAdd dIn j)
    let xD : Fin dIn → ℝ := fun j ↦ z (Fin.natAdd 6 j)
    vrhPack (fun r ↦ if xS 0 = ((r : ℕ) : ℝ) then 1 else 0) (xS 1)
      (if xS 0 = 0 then initVar xD else 0) (if xS 0 = 3 then initCon xD else 0)
      (if xS 0 = 4 then initObj xD else 0) 0
  encE z := vrhPack 0 (z 0) 0 0 0 0
  layers := hSim.choose
  decV y :=
    let r := vrhDecodeRole (vrhSlotRole y)
    if r = 0 then outVar (vrhSlotVar y) else if r = 3 then outCon (vrhSlotCon y) else
      if r = 4 then outObj (vrhSlotObj y) else 0

theorem UniEGNNNet.isSumMean_ofVRHSimulates {n m K dIn dOut : ℕ} {P : QPInstance n m → Prop}
    {step : QPInstance n m → VRHWorkspace n m K → VRHWorkspace n m K}
    (hSim : VRHSimulates P step) (initVar initCon initObj : (Fin dIn → ℝ) → Fin K → ℝ)
    (outVar outCon outObj : (Fin K → ℝ) → Fin dOut → ℝ) :
    (UniEGNNNet.ofVRHSimulates hSim initVar initCon initObj outVar outCon outObj).IsSumMean := by
  rw [UniEGNNNet.isSumMean_iff]
  intro L hL
  have hSM := hSim.choose_spec.1 L hL
  rwa [UniEGNNLayer.isSumMean_iff] at hSM

theorem UniEGNNNet.run_ofVRHSimulates {n m K dIn dOut : ℕ} {P : QPInstance n m → Prop}
    {step : QPInstance n m → VRHWorkspace n m K → VRHWorkspace n m K}
    (hSim : VRHSimulates P step) (initVar initCon initObj : (Fin dIn → ℝ) → Fin K → ℝ)
    (outVar outCon outObj : (Fin K → ℝ) → Fin dOut → ℝ) {I : QPInstance n m} (hP : P I)
    (xDyn : VRHVertex n m → Fin dIn → ℝ) :
    let net := UniEGNNNet.ofVRHSimulates hSim initVar initCon initObj outVar outCon outObj
    let xV := fun v ↦ Fin.append (vrhInitVertexFeat I.toQCQP v) (xDyn v)
    let xE : E(fullVarRelHypergraph n m) → Fin 1 → ℝ :=
      fun e ↦ ![vrhEdgeWeight I.toQCQP (e : Set _)]
    let wsF := step I ⟨fun i ↦ initVar (xDyn (.var i)),
      fun k ↦ initCon (xDyn (.constraint k)), initObj (xDyn .obj)⟩
    (∀ i, net.run (fullVarRelHypergraph n m) xV xE (.var i) = outVar (wsF.varReg i)) ∧
    (∀ k, net.run (fullVarRelHypergraph n m) xV xE (.constraint k) = outCon (wsF.conReg k)) ∧
    net.run (fullVarRelHypergraph n m) xV xE .obj = outObj wsF.objReg := by
  intro net xV xE wsF
  let ws₀ : VRHWorkspace n m K := ⟨fun i ↦ initVar (xDyn (.var i)),
    fun k ↦ initCon (xDyn (.constraint k)), initObj (xDyn .obj)⟩
  have hEncV : net.encV ∘ xV = vrhEmbedVertex I ws₀ := by
    ext v : 1; simp only [Function.comp_apply, net, UniEGNNNet.ofVRHSimulates, xV, Fin.append_left,
      Fin.append_right, vrhEmbedVertex, vrhVertexCode]
    congr 1
    · ext r; cases v <;> (fin_cases r <;> simp [vrhRole])
    all_goals cases v <;> simp [ws₀]
  have hEv₀ : VRHEdgeValid I (net.encE ∘ xE) := fun e ↦ by
    simp [VRHEdgeValid, net, UniEGNNNet.ofVRHSimulates, xE]
  have hFold := (hSim.choose_spec.2 I hP ws₀ (net.encE ∘ xE) hEv₀).1
  rw [← hEncV] at hFold
  have hOut : ∀ v, net.run (fullVarRelHypergraph n m) xV xE v = net.decV (vrhEmbedVertex I wsF v) :=
    fun v ↦ by
      rw [UniEGNNNet.run_apply]
      change net.decV ((hSim.choose.foldl _ (net.encV ∘ xV, _)).1 v) = _
      exact congrArg net.decV (congrFun hFold v)
  refine ⟨fun i ↦ ?_, fun k ↦ ?_, ?_⟩
  · rw [hOut (.var i), vrhEmbedVertex_def, vrhVertexCode_var]
    dsimp only [net, UniEGNNNet.ofVRHSimulates]
    simp only [vrhSlotRole_vrhPack, vrhDecodeRole_single, ↓reduceIte, vrhSlotVar_vrhPack]
  · rw [hOut (.constraint k), vrhEmbedVertex_def, vrhVertexCode_constraint]
    dsimp only [net, UniEGNNNet.ofVRHSimulates]
    simp only [vrhSlotRole_vrhPack, vrhDecodeRole_single, Fin.reduceEq, ↓reduceIte,
      vrhSlotCon_vrhPack]
  · rw [hOut .obj, vrhEmbedVertex_def, vrhVertexCode_obj]
    dsimp only [net, UniEGNNNet.ofVRHSimulates]
    simp only [vrhSlotRole_vrhPack, vrhDecodeRole_single, Fin.reduceEq, ↓reduceIte,
      vrhSlotObj_vrhPack]

end Papers.arxiv_2410_03720
