/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Combinatorics.Network.GesselViennot
public import Papers.arxiv_2404_00281.LGVAndOrthogonal

/-!
# Discrete-Time Vicious Random Walkers on the Step Lattice

Formalization of the discrete-time vicious random walkers model in Section 2 (`\label{sec2}`,
lines 278–284) of Zong-Jun Yao and Shi-Hao Li, *Non-intersecting path explanation for block
Pfaffians and applications into skew-orthogonal polynomials* (`arXiv:2404.00281v1`,
`stembridge_Mar29.tex`):

1. **Finite step-lattice DAG and LGV binomial-determinant formula**:
   `ViciousWalkers.stepLattice`, `ViciousWalkers.stepLattice_isAcyclic`,
   `ViciousWalkers.totalPathWeight_stepLattice_eq_choose`,
   `ViciousWalkers.totalPathWeight_stepLattice_eq_ite_choose`,
   `ViciousWalkers.stepLattice_isDCompatible`,
   `ViciousWalkers.nonIntersecting_count_eq_det_choose`, and
   `ViciousWalkers.nonIntersecting_count_eq_det_choose_shift` (bridging to the shifted
   binomial entries $\binom{2T}{T + y_k - x_j}$).
2. **Symmetric `±1` simple random walk lattice**:
   `ViciousWalkers.pmWalkLattice` on $\mathrm{Fin}(T+1) \times [-B, B]$ with `±1` steps,
   `ViciousWalkers.totalPathWeight_pmWalkLattice_eq_choose`,
   `ViciousWalkers.pmWalkLattice_isDCompatible`, and
   `ViciousWalkers.viciousWalkers_count_eq_det_choose` showing that the number of
   non-intersecting `2T`-step `±1` paths from `(0, 2 * x_j)` to `(2 * T, 2 * y_k)` equals
   $\det\bigl[\binom{2T}{T + y_k - x_j}\bigr]_{j,k}$.

Unit-circle contour integrals and orthogonal polynomials on the unit circle
are formalized in `Papers.arxiv_2404_00281.UnitCircleOPUC`.

## Main declarations

* `ViciousWalkers.stepLattice`, `ViciousWalkers.stepLattice_adj_iff`,
  `ViciousWalkers.stepLattice_isAcyclic`,
  `ViciousWalkers.totalPathWeight_stepLattice_eq_choose`,
  `ViciousWalkers.totalPathWeight_stepLattice_eq_zero_of_lt`,
  `ViciousWalkers.totalPathWeight_stepLattice_eq_ite_choose`,
  `ViciousWalkers.stepLattice_isDCompatible`,
  `ViciousWalkers.nonIntersecting_count_eq_det_choose`,
  `ViciousWalkers.nonIntersecting_count_eq_det_ite_choose`,
  `ViciousWalkers.nonIntersecting_count_eq_det_choose_shift`
* `ViciousWalkers.pmWalkLattice`, `ViciousWalkers.pmWalkLattice_adj_iff`,
  `ViciousWalkers.pmWalkLattice_isAcyclic`,
  `ViciousWalkers.totalPathWeight_pmWalkLattice_eq_choose`,
  `ViciousWalkers.pmWalkLattice_isDCompatible`,
  `ViciousWalkers.viciousWalkers_count_eq_det_choose`,
  `ViciousWalkers.viciousWalkers_count_eq_det_choose_of_reach`

## Source correspondence

From `stembridge_Mar29.tex` Section 2 (`\label{sec2}`,
lines 278–284):
* `ViciousWalkers.stepLattice`, `ViciousWalkers.totalPathWeight_stepLattice_eq_choose`,
  `ViciousWalkers.stepLattice_isDCompatible`, `ViciousWalkers.nonIntersecting_count_eq_det_choose`,
  `ViciousWalkers.nonIntersecting_count_eq_det_choose_shift`, `ViciousWalkers.pmWalkLattice`,
  `ViciousWalkers.viciousWalkers_count_eq_det_choose`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_00281

open scoped BigOperators Matrix

/-! ### 1. Discrete-Time Vicious Random Walkers on the Step Lattice -/

namespace ViciousWalkers

open TauCeti

section TimeLayeredHelpers

private def castWalkEnd {V : Type*} {Q : V → V → Type*} {u v w : V} (h : v = w)
    (p : ArrowWalk Q u v) : ArrowWalk Q u w := h ▸ p

private lemma castWalkEnd_vertices {V : Type*} {Q : V → V → Type*} {u v w : V} (h : v = w)
    (p : ArrowWalk Q u v) : (castWalkEnd h p).vertices = p.vertices := by
  cases h; rfl

private lemma timeLayered_isAcyclic {T : ℕ} {α : Type*} (D : _root_.Digraph (Fin (T + 1) × α))
    (hTime : ∀ {u v : Fin (T + 1) × α}, D.Adj u v → u.1.val + 1 = v.1.val) :
    D.IsAcyclic := by
  have hlt : ∀ {u v : Fin (T + 1) × α}, D.Adj u v → u.1.val < v.1.val := fun h ↦ by
    have h1 := hTime h; omega
  have htrans : ∀ {u v : Fin (T + 1) × α},
      Relation.TransGen D.Adj u v → u.1.val < v.1.val := by
    intro u v huv
    induction huv with
    | single h => exact hlt h
    | tail _ h ih => exact ih.trans (hlt h)
  exact fun u hu ↦ lt_irrefl u.1.val (htrans hu)

private lemma timeWalk_mem_le {T : ℕ} {α : Type*} {D : _root_.Digraph (Fin (T + 1) × α)}
    (hTime : ∀ {u v : Fin (T + 1) × α}, D.Adj u v → u.1.val + 1 = v.1.val)
    {u v : Fin (T + 1) × α} (p : ArrowWalk D.AdjHom u v) :
    ∀ {w : Fin (T + 1) × α}, w ∈ p.vertices → u.1.val ≤ w.1.val ∧ w.1.val ≤ v.1.val := by
  let _ : _root_.Quiver (Fin (T + 1) × α) := ⟨D.AdjHom⟩
  induction p with
  | nil =>
    intro w hw
    simp only [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hw
    rw [hw]; exact ⟨le_rfl, le_rfl⟩
  | @cons a b p' e ih =>
    intro w hw
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hw
    have ht : a.1.val + 1 = b.1.val := hTime e.down
    have hpa : u.1.val ≤ a.1.val := (ih (_root_.Quiver.Path.end_mem_vertices p')).1
    rcases hw with hw' | rfl
    · obtain ⟨h1, h2⟩ := ih hw'; exact ⟨h1, by omega⟩
    · exact ⟨by omega, le_rfl⟩

private lemma exists_mem_timeVertices {T : ℕ} {α : Type*} {D : _root_.Digraph (Fin (T + 1) × α)}
    (hTime : ∀ {u v : Fin (T + 1) × α}, D.Adj u v → u.1.val + 1 = v.1.val)
    {u v : Fin (T + 1) × α} (p : ArrowWalk D.AdjHom u v) (t : Fin (T + 1))
    (ht₁ : u.1.val ≤ t.val) (ht₂ : t.val ≤ v.1.val) :
    ∃ a : α, (t, a) ∈ p.vertices := by
  let _ : _root_.Quiver (Fin (T + 1) × α) := ⟨D.AdjHom⟩
  induction p with
  | nil =>
    have ht_eq : t = u.1 := Fin.ext (by omega)
    subst ht_eq; exact ⟨u.2, _root_.Quiver.Path.start_mem_vertices _⟩
  | @cons a b p' e ih =>
    have ht : a.1.val + 1 = b.1.val := hTime e.down
    by_cases htb : t.val = b.1.val
    · rw [Fin.ext htb]; exact ⟨b.2, _root_.Quiver.Path.end_mem_vertices _⟩
    · obtain ⟨x, hx⟩ := ih (by omega)
      refine ⟨x, ?_⟩
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]; exact Or.inl hx

private lemma timeWalk_unique_at_time {T : ℕ} {α : Type*} {D : _root_.Digraph (Fin (T + 1) × α)}
    (hTime : ∀ {u v : Fin (T + 1) × α}, D.Adj u v → u.1.val + 1 = v.1.val)
    {u v : Fin (T + 1) × α} (p : ArrowWalk D.AdjHom u v) :
    ∀ {t : Fin (T + 1)} {a₁ a₂ : α},
      (t, a₁) ∈ p.vertices → (t, a₂) ∈ p.vertices → a₁ = a₂ := by
  induction p with
  | nil =>
    intro t a₁ a₂ h1 h2
    simp only [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at h1 h2
    exact (congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm
  | @cons x y p' e ih =>
    intro t a₁ a₂ h1 h2
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at h1 h2
    have htime : x.1.val + 1 = y.1.val := hTime e.down
    rcases h1 with h1' | h1eq <;> rcases h2 with h2' | h2eq
    · exact ih h1' h2'
    · have hle := (timeWalk_mem_le hTime p' h1').2
      have hty : t.val = y.1.val := congrArg (fun w ↦ w.1.val) h2eq
      change t.val ≤ x.1.val at hle; omega
    · have hle := (timeWalk_mem_le hTime p' h2').2
      have hty : t.val = y.1.val := congrArg (fun w ↦ w.1.val) h1eq
      change t.val ≤ x.1.val at hle; omega
    · exact (congrArg Prod.snd h1eq).trans (congrArg Prod.snd h2eq).symm

private lemma timeWalk_adj_at_time {T : ℕ} {α : Type*} {D : _root_.Digraph (Fin (T + 1) × α)}
    (hTime : ∀ {u v : Fin (T + 1) × α}, D.Adj u v → u.1.val + 1 = v.1.val)
    {u v : Fin (T + 1) × α} (p : ArrowWalk D.AdjHom u v) :
    ∀ {t t' : Fin (T + 1)} {a₁ a₂ : α},
      (t, a₁) ∈ p.vertices → (t', a₂) ∈ p.vertices → t.val + 1 = t'.val →
      D.Adj (t, a₁) (t', a₂) := by
  let _ : _root_.Quiver (Fin (T + 1) × α) := ⟨D.AdjHom⟩
  induction p with
  | nil =>
    intro t t' a₁ a₂ h1 h2 htt'
    simp only [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at h1 h2
    have h1t : t.val = u.1.val := congrArg (fun w ↦ w.1.val) h1
    have h2t : t'.val = u.1.val := congrArg (fun w ↦ w.1.val) h2
    omega
  | @cons x y p' e ih =>
    intro t t' a₁ a₂ h1 h2 htt'
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at h1 h2
    have htime : x.1.val + 1 = y.1.val := hTime e.down
    rcases h1 with h1' | h1eq <;> rcases h2 with h2' | h2eq
    · exact ih h1' h2' htt'
    · have ht' : t'.val = y.1.val := congrArg (fun w ↦ w.1.val) h2eq
      have htx : t = x.1 := Fin.ext (by omega)
      have ha1 : a₁ = x.2 :=
        timeWalk_unique_at_time hTime p' (htx ▸ h1') (_root_.Quiver.Path.end_mem_vertices p')
      have ha2 : a₂ = y.2 := congrArg Prod.snd h2eq
      have hxy : (t, a₁) = x := Prod.ext htx ha1
      have hyz : (t', a₂) = y := Prod.ext (Fin.ext ht') ha2
      rw [hxy, hyz]; exact e.down
    · have hle := (timeWalk_mem_le hTime p' h2').2
      have ht1 : t.val = y.1.val := congrArg (fun w ↦ w.1.val) h1eq
      change t'.val ≤ x.1.val at hle; omega
    · have ht1 : t.val = y.1.val := congrArg (fun w ↦ w.1.val) h1eq
      have ht2 : t'.val = y.1.val := congrArg (fun w ↦ w.1.val) h2eq
      omega

private lemma timeLayered_isDCompatible {T N : ℕ} {α : Type*}
    (D : _root_.Digraph (Fin (T + 1) × α))
    (hTime : ∀ {u v : Fin (T + 1) × α}, D.Adj u v → u.1.val + 1 = v.1.val)
    (val : α → ℤ) {a b : Fin N → α}
    (ha : StrictMono (val ∘ a)) (hb : StrictMono (val ∘ b))
    (hCross : ∀ ⦃i i' j j' : Fin N⦄
      (p : ArrowWalk D.AdjHom ((0 : Fin (T + 1)), a i) (Fin.last T, b j))
      (q : ArrowWalk D.AdjHom ((0 : Fin (T + 1)), a i') (Fin.last T, b j'))
      {tPrev t₀ : Fin (T + 1)} {zp1 zp2 zq1 zq2 : α},
      tPrev.val + 1 = t₀.val →
      (tPrev, zp1) ∈ p.vertices → (t₀, zp2) ∈ p.vertices →
      (tPrev, zq1) ∈ q.vertices → (t₀, zq2) ∈ q.vertices →
      D.Adj (tPrev, zp1) (t₀, zp2) → D.Adj (tPrev, zq1) (t₀, zq2) →
      val zp1 < val zq1 → val zq2 ≤ val zp2 → zp2 = zq2) :
    Digraph.IsDCompatible D (fun i ↦ ((0 : Fin (T + 1)), a i)) (fun i ↦ (Fin.last T, b i)) := by
  let _ : _root_.Quiver (Fin (T + 1) × α) := ⟨D.AdjHom⟩
  intro i i' j j' hii' hj'j p q hdisj
  have ha_lt : val (a i) < val (a i') := ha hii'
  have hb_lt : val (b j') < val (b j) := hb hj'j
  have hmem_p : ∀ t : Fin (T + 1), ∃ kp : α, (t, kp) ∈ p.vertices := fun t ↦
    exists_mem_timeVertices hTime p t (Nat.zero_le t.val) (Fin.is_le t)
  have hmem_q : ∀ t : Fin (T + 1), ∃ kq : α, (t, kq) ∈ q.vertices := fun t ↦
    exists_mem_timeVertices hTime q t (Nat.zero_le t.val) (Fin.is_le t)
  let kp : Fin (T + 1) → α := fun t ↦ Classical.choose (hmem_p t)
  let kq : Fin (T + 1) → α := fun t ↦ Classical.choose (hmem_q t)
  have hkp_mem : ∀ t, (t, kp t) ∈ p.vertices := fun t ↦ Classical.choose_spec (hmem_p t)
  have hkq_mem : ∀ t, (t, kq t) ∈ q.vertices := fun t ↦ Classical.choose_spec (hmem_q t)
  have hkp0 : kp 0 = a i :=
    timeWalk_unique_at_time hTime p (hkp_mem 0) (_root_.Quiver.Path.start_mem_vertices p)
  have hkq0 : kq 0 = a i' :=
    timeWalk_unique_at_time hTime q (hkq_mem 0) (_root_.Quiver.Path.start_mem_vertices q)
  have hkpT : kp (Fin.last T) = b j :=
    timeWalk_unique_at_time hTime p (hkp_mem (Fin.last T)) (_root_.Quiver.Path.end_mem_vertices p)
  have hkqT : kq (Fin.last T) = b j' :=
    timeWalk_unique_at_time hTime q (hkq_mem (Fin.last T)) (_root_.Quiver.Path.end_mem_vertices q)
  have hex : ∃ t : Fin (T + 1), val (kq t) ≤ val (kp t) :=
    ⟨Fin.last T, by rw [hkpT, hkqT]; omega⟩
  classical
  let t₀ := Fin.find (fun t : Fin (T + 1) ↦ val (kq t) ≤ val (kp t)) hex
  have ht₀_spec : val (kq t₀) ≤ val (kp t₀) := Fin.find_spec hex
  have ht₀_pos : 0 < t₀.val := by
    by_contra! h0
    have hz : t₀ = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    rw [hz, hkp0, hkq0] at ht₀_spec; omega
  let tPrev : Fin (T + 1) := ⟨t₀.val - 1, by omega⟩
  have htPrev_not : ¬ val (kq tPrev) ≤ val (kp tPrev) :=
    Fin.find_min hex (by change t₀.val - 1 < t₀.val; omega)
  have htstep : tPrev.val + 1 = t₀.val := by change t₀.val - 1 + 1 = t₀.val; omega
  have heq_k : kp t₀ = kq t₀ := hCross p q htstep (hkp_mem tPrev) (hkp_mem t₀)
    (hkq_mem tPrev) (hkq_mem t₀)
    (timeWalk_adj_at_time hTime p (hkp_mem tPrev) (hkp_mem t₀) htstep)
    (timeWalk_adj_at_time hTime q (hkq_mem tPrev) (hkq_mem t₀) htstep)
    (by omega) ht₀_spec
  exact areVertexDisjoint_iff.mp hdisj (t₀, kp t₀) (hkp_mem t₀) (heq_k ▸ hkq_mem t₀)

private def finsetOfListBool (t : ℕ) (l : List Bool) : Finset (Fin t) :=
  Finset.univ.filter fun i : Fin t ↦ l[i.val]?.getD false = true

private def listBoolOfFinset (t : ℕ) (S : Finset (Fin t)) : List Bool :=
  List.ofFn fun i : Fin t ↦ decide (i ∈ S)

private lemma listBoolOfFinset_length (t : ℕ) (S : Finset (Fin t)) :
    (listBoolOfFinset t S).length = t := by simp [listBoolOfFinset]

private lemma listBoolOfFinset_count (t : ℕ) (S : Finset (Fin t)) :
    (listBoolOfFinset t S).count true = S.card := by
  simp [listBoolOfFinset, List.count_eq_countP, List.countP_ofFn]

private lemma finsetOfListBool_listBoolOfFinset (t : ℕ) (S : Finset (Fin t)) :
    finsetOfListBool t (listBoolOfFinset t S) = S := by
  ext i; simp [finsetOfListBool, listBoolOfFinset]

private lemma listBoolOfFinset_finsetOfListBool (t : ℕ) (l : List Bool) (hl : l.length = t) :
    listBoolOfFinset t (finsetOfListBool t l) = l := by
  refine List.ext_getElem (by simp [listBoolOfFinset, hl]) fun i _ hi2 ↦ ?_
  simp only [listBoolOfFinset, finsetOfListBool, List.getElem_ofFn, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rw [List.getElem?_eq_getElem hi2, Option.getD_some]
  cases l[i] <;> simp

private lemma totalPathWeight_const_one_eq_card {V : Type*} [Finite V] {D : _root_.Digraph V}
    (hD : D.IsAcyclic) (u v : V) :
    totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) (fun _ _ _ ↦ (1 : ℤ)) u v =
      ((arrowWalkFinset (D.isAcyclic_iff_quiverIsAcyclic.mp hD) u v).card : ℤ) := by
  have hconst_one : ∀ (p : ArrowWalk D.AdjHom u v),
      pathWeight (fun _ _ _ ↦ (1 : ℤ)) p = 1 := fun p ↦ by
    induction p with
    | nil => exact pathWeight_nil _ _
    | cons _ _ ihp => rw [pathWeight_cons, ihp, one_mul]
  rw [totalPathWeight_def]
  simp_rw [hconst_one, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma sum_nonIntersecting_const_one {V : Type*} [Finite V] {D : _root_.Digraph V}
    (hD : D.IsAcyclic) {r : ℕ} (u v : Fin r → V) :
    ∑ P ∈ nonIntersectingFinset (D.isAcyclic_iff_quiverIsAcyclic.mp hD) u v 1,
        pathTupleWeight (fun _ _ _ ↦ (1 : ℤ)) P =
      ((nonIntersectingFinset (D.isAcyclic_iff_quiverIsAcyclic.mp hD) u v 1).card : ℤ) := by
  have hconst : ∀ P : PathTuple D.AdjHom u v 1,
      pathTupleWeight (fun _ _ _ ↦ (1 : ℤ)) P = 1 := fun P ↦ by
    rw [pathTupleWeight_def]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hpw : ∀ {x y : V} (p : ArrowWalk D.AdjHom x y),
        pathWeight (fun _ _ _ ↦ (1 : ℤ)) p = 1 := fun p ↦ by
      induction p with
      | nil => exact pathWeight_nil _ _
      | cons _ _ ih => rw [pathWeight_cons, ih, one_mul]
    exact hpw (P i)
  simp_rw [hconst]; simp

end TimeLayeredHelpers

/-- Finite space-time step lattice on `Fin (T + 1) × Fin M` with directed edges advancing time
by `1` and space by `0` or `+1` (`(t, k) → (t + 1, k)` or `(t + 1, k + 1)`).
Under the shear `(t, k) ↦ (t, 2 * k - t)`, this is isomorphic to the symmetric nearest-neighbor
`±1` random walk lattice, with `totalPathWeight = Nat.choose T (b - a)`. -/
def stepLattice (T M : ℕ) : _root_.Digraph (Fin (T + 1) × Fin M) where
  Adj u v := u.1.val + 1 = v.1.val ∧ (u.2.val = v.2.val ∨ u.2.val + 1 = v.2.val)

/-- Definitional characterization of adjacency in `stepLattice`. -/
theorem stepLattice_adj_iff (T M : ℕ) (u v : Fin (T + 1) × Fin M) :
    (stepLattice T M).Adj u v ↔
      u.1.val + 1 = v.1.val ∧ (u.2.val = v.2.val ∨ u.2.val + 1 = v.2.val) := Iff.rfl

/-- `stepLattice T M` is acyclic because time strictly increases along every edge. -/
theorem stepLattice_isAcyclic (T M : ℕ) : (stepLattice T M).IsAcyclic :=
  timeLayered_isAcyclic (stepLattice T M) (fun h ↦ h.1)

private lemma stepWalk_space_le {T M : ℕ} {u v : Fin (T + 1) × Fin M}
    (p : ArrowWalk (stepLattice T M).AdjHom u v) :
    u.1.val ≤ v.1.val ∧ u.2.val ≤ v.2.val ∧ v.2.val ≤ u.2.val + (v.1.val - u.1.val) := by
  induction p with
  | nil => exact ⟨le_rfl, le_rfl, by omega⟩
  | @cons a b _ e ih =>
    rcases ih with ⟨ht, hk₁, hk₂⟩
    have hadj : (stepLattice T M).Adj a b := e.down
    have htime : a.1.val + 1 = b.1.val := hadj.1
    rcases hadj.2 with hsame | hup <;> exact ⟨by omega, by omega, by omega⟩

private def stepWalkToList {T M : ℕ} {a : Fin M} {v : Fin (T + 1) × Fin M}
    (p : ArrowWalk (stepLattice T M).AdjHom ((0 : Fin (T + 1)), a) v) : List Bool :=
  @Quiver.Path.rec (Fin (T + 1) × Fin M) ⟨(stepLattice T M).AdjHom⟩ ((0 : Fin (T + 1)), a)
    (fun _ _ ↦ List Bool) []
    (fun {x y} _ _ acc ↦ (if x.2.val = y.2.val then false else true) :: acc) v p

private lemma stepWalkToList_nil {T M : ℕ} {a : Fin M} :
    stepWalkToList (ArrowWalk.nil ((0 : Fin (T + 1)), a) :
      ArrowWalk (stepLattice T M).AdjHom ((0 : Fin (T + 1)), a) ((0 : Fin (T + 1)), a)) = [] :=
  rfl

private lemma stepWalkToList_cons {T M : ℕ} {a : Fin M} {x y : Fin (T + 1) × Fin M}
    (p' : ArrowWalk (stepLattice T M).AdjHom ((0 : Fin (T + 1)), a) x)
    (ed : (stepLattice T M).AdjHom x y) :
    stepWalkToList (p'.cons ed) =
      (if x.2.val = y.2.val then false else true) :: stepWalkToList p' := rfl

private lemma stepWalkToList_spec {T M : ℕ} {a : Fin M} :
    ∀ {v : Fin (T + 1) × Fin M}
      (p : ArrowWalk (stepLattice T M).AdjHom ((0 : Fin (T + 1)), a) v),
      (stepWalkToList p).length = v.1.val ∧
        v.2.val = a.val + (stepWalkToList p).count true := by
  intro v p
  induction p with
  | nil => simp [stepWalkToList_nil]
  | @cons x y _ ed ih =>
    rcases ih with ⟨hlen, hk⟩
    have hadj : (stepLattice T M).Adj x y := ed.down
    have htime : x.1.val + 1 = y.1.val := hadj.1
    rw [stepWalkToList_cons]
    split_ifs with hsame
    · refine ⟨by simp [hlen, htime], ?_⟩; rw [List.count_cons_of_ne (by decide)]; omega
    · have hup : x.2.val + 1 = y.2.val := hadj.2.resolve_left hsame
      refine ⟨by simp [hlen, htime], ?_⟩; rw [List.count_cons_self]; omega

private lemma stepWalkToList_injective {T M : ℕ} {a : Fin M} {v : Fin (T + 1) × Fin M} :
    Function.Injective (@stepWalkToList T M a v) := by
  intro p q hpq
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons _ _ => exfalso; rw [stepWalkToList_nil, stepWalkToList_cons] at hpq; cases hpq
  | @cons x₁ y₁ _ e₁ ih =>
    cases q with
    | nil => exfalso; rw [stepWalkToList_cons, stepWalkToList_nil] at hpq; cases hpq
    | @cons x₂ _ _ e₂ =>
      have hadj1 : (stepLattice T M).Adj x₁ y₁ := e₁.down
      have hadj2 : (stepLattice T M).Adj x₂ y₁ := e₂.down
      rw [stepWalkToList_cons, stepWalkToList_cons] at hpq
      obtain ⟨hhead, htail⟩ := List.cons.inj hpq
      have hx1_t : x₁.1 = x₂.1 := Fin.ext (by have h1 := hadj1.1; have h2 := hadj2.1; omega)
      have hx1_k : x₁.2 = x₂.2 := by
        by_cases h1 : x₁.2.val = y₁.2.val <;> by_cases h2 : x₂.2.val = y₁.2.val
        · exact Fin.ext (by omega)
        · simp [h1, h2] at hhead
        · simp [h1, h2] at hhead
        · have hu1 := hadj1.2.resolve_left h1; have hu2 := hadj2.2.resolve_left h2
          exact Fin.ext (by omega)
      have hx : x₁ = x₂ := Prod.ext hx1_t hx1_k
      subst hx
      have he : e₁ = e₂ := by rcases e₁; rcases e₂; rfl
      subst he; congr 1; exact ih htail

private def listToStepWalk {T M : ℕ} (a : Fin M) :
    ∀ (t : ℕ) (ht : t ≤ T) (l : List Bool) (_ : l.length = t) (hb : a.val + l.count true < M),
      ArrowWalk (stepLattice T M).AdjHom ((0 : Fin (T + 1)), a)
        (⟨t, Nat.lt_succ_of_le ht⟩, ⟨a.val + l.count true, hb⟩)
  | 0, _, [], _, _ =>
    castWalkEnd (Prod.ext rfl (Fin.ext (by simp))) (ArrowWalk.nil ((0 : Fin (T + 1)), a))
  | 0, _, _ :: _, hl, _ => False.elim (by simp at hl)
  | _ + 1, _, [], hl, _ => False.elim (by simp at hl)
  | t + 1, ht, false :: l, hl, hb =>
    (listToStepWalk a t (Nat.le_of_succ_le ht) l (by simpa using hl)
      (by simpa using hb)).cons ⟨⟨rfl, Or.inl (by simp)⟩⟩
  | t + 1, ht, true :: l, hl, hb =>
    (listToStepWalk a t (Nat.le_of_succ_le ht) l (by simpa using hl)
      (by simp at hb; omega)).cons ⟨⟨rfl, Or.inr (by simp; omega)⟩⟩

private lemma stepWalkToList_listToStepWalk {T M : ℕ} (a : Fin M) :
    ∀ (t : ℕ) (ht : t ≤ T) (l : List Bool) (hl : l.length = t) (hb : a.val + l.count true < M),
      stepWalkToList (listToStepWalk a t ht l hl hb) = l
  | 0, _, [], _, _ => by
    dsimp only [listToStepWalk, castWalkEnd]
    have hfin : ((0 : Fin (T + 1)), a) =
        ((⟨0, Nat.lt_succ_of_le (Nat.zero_le T)⟩ : Fin (T + 1)),
          (⟨a.val + ([] : List Bool).count true, by simp⟩ : Fin M)) :=
      Prod.ext rfl (Fin.ext (by simp))
    cases hfin; exact stepWalkToList_nil
  | 0, _, _ :: _, hl, _ => False.elim (by simp at hl)
  | _ + 1, _, [], hl, _ => False.elim (by simp at hl)
  | t + 1, ht, false :: l, hl, hb => by
    dsimp only [listToStepWalk]; rw [stepWalkToList_cons]
    have heq : a.val + l.count true = a.val + (false :: l).count true := by simp
    rw [ite_eq_left heq, stepWalkToList_listToStepWalk a t (Nat.le_of_succ_le ht) l
      (by simpa using hl) (by simpa using hb)]
  | t + 1, ht, true :: l, hl, hb => by
    dsimp only [listToStepWalk]; rw [stepWalkToList_cons]
    have hne : a.val + l.count true ≠ a.val + (true :: l).count true := by simp
    rw [ite_eq_right hne, stepWalkToList_listToStepWalk a t (Nat.le_of_succ_le ht) l
      (by simpa using hl) (by simp at hb; omega)]

private lemma totalPathWeight_stepLattice_aux {T M : ℕ} (t : ℕ) (ht : t ≤ T) (a b : Fin M)
    (hab : a.val ≤ b.val) :
    totalPathWeight ((stepLattice T M).isAcyclic_iff_quiverIsAcyclic.mp
      (stepLattice_isAcyclic T M)) (fun _ _ _ ↦ (1 : ℤ))
      ((0 : Fin (T + 1)), a) (⟨t, Nat.lt_succ_of_le ht⟩, b) =
      (Nat.choose t (b.val - a.val) : ℤ) := by
  have hacyc := (stepLattice T M).isAcyclic_iff_quiverIsAcyclic.mp (stepLattice_isAcyclic T M)
  rw [totalPathWeight_const_one_eq_card (stepLattice_isAcyclic T M)]
  let targetFinset := Finset.powersetCard (b.val - a.val) (Finset.univ : Finset (Fin t))
  have hcard_eq : (arrowWalkFinset hacyc ((0 : Fin (T + 1)), a)
      (⟨t, Nat.lt_succ_of_le ht⟩, b)).card = targetFinset.card := by
    refine Finset.card_nbij (fun p ↦ finsetOfListBool t (stepWalkToList p)) ?_ ?_ ?_
    · intro p _
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      obtain ⟨hlen, hk⟩ := stepWalkToList_spec p
      change (stepWalkToList p).length = t at hlen
      change b.val = a.val + (stepWalkToList p).count true at hk
      have hcnt : (stepWalkToList p).count true = (finsetOfListBool t (stepWalkToList p)).card := by
        have hrec := listBoolOfFinset_count t (finsetOfListBool t (stepWalkToList p))
        rw [listBoolOfFinset_finsetOfListBool t _ hlen] at hrec; exact hrec
      rw [← hcnt]; omega
    · intro p₁ _ p₂ _ h
      dsimp only at h
      apply stepWalkToList_injective
      rw [← listBoolOfFinset_finsetOfListBool t (stepWalkToList p₁) (stepWalkToList_spec p₁).1,
        ← listBoolOfFinset_finsetOfListBool t (stepWalkToList p₂) (stepWalkToList_spec p₂).1, h]
    · intro S hS
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hS
      have hcnt_S : a.val + (listBoolOfFinset t S).count true = b.val := by
        rw [listBoolOfFinset_count t S, hS.2]; omega
      have hb' : a.val + (listBoolOfFinset t S).count true < M := hcnt_S ▸ b.isLt
      have hfin : (⟨a.val + (listBoolOfFinset t S).count true, hb'⟩ : Fin M) = b := Fin.ext hcnt_S
      have hprod : ((⟨t, Nat.lt_succ_of_le ht⟩,
          (⟨a.val + (listBoolOfFinset t S).count true, hb'⟩ : Fin M)) :
          Fin (T + 1) × Fin M) = (⟨t, Nat.lt_succ_of_le ht⟩, b) := Prod.ext rfl hfin
      let p : ArrowWalk (stepLattice T M).AdjHom ((0 : Fin (T + 1)), a)
          (⟨t, Nat.lt_succ_of_le ht⟩, b) :=
        castWalkEnd hprod
          (listToStepWalk a t ht (listBoolOfFinset t S) (listBoolOfFinset_length t S) hb')
      refine ⟨p, mem_arrowWalkFinset hacyc p, ?_⟩
      have hstep : stepWalkToList p = listBoolOfFinset t S := by
        dsimp only [p, castWalkEnd]; cases hfin
        exact stepWalkToList_listToStepWalk a t ht (listBoolOfFinset t S)
          (listBoolOfFinset_length t S) hb'
      dsimp only; rw [hstep, finsetOfListBool_listBoolOfFinset t S]
  rw [hcard_eq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The unit-weight path count in `stepLattice T M` from `(0, a)` to `(T, b)` equals
`Nat.choose T (b.val - a.val)` when `a.val ≤ b.val`. -/
theorem totalPathWeight_stepLattice_eq_choose {T M : ℕ} (a b : Fin M) (hab : a.val ≤ b.val) :
    totalPathWeight ((stepLattice T M).isAcyclic_iff_quiverIsAcyclic.mp
      (stepLattice_isAcyclic T M)) (fun _ _ _ ↦ (1 : ℤ))
      ((0 : Fin (T + 1)), a) (Fin.last T, b) =
      (Nat.choose T (b.val - a.val) : ℤ) := by
  simpa [Fin.last] using totalPathWeight_stepLattice_aux T le_rfl a b hab

/-- The unit-weight path count in `stepLattice T M` from `(0, a)` to `(T, b)` vanishes when
`b.val < a.val`. -/
theorem totalPathWeight_stepLattice_eq_zero_of_lt {T M : ℕ} (a b : Fin M)
    (hba : b.val < a.val) :
    totalPathWeight ((stepLattice T M).isAcyclic_iff_quiverIsAcyclic.mp
      (stepLattice_isAcyclic T M)) (fun _ _ _ ↦ (1 : ℤ))
      ((0 : Fin (T + 1)), a) (Fin.last T, b) = 0 := by
  refine totalPathWeight_eq_zero_of_isEmpty _ _ ⟨fun p ↦ ?_⟩
  have hle := (stepWalk_space_le p).2.1
  change a.val ≤ b.val at hle
  omega

/-- Complete unit-weight path count in `stepLattice T M` from `(0, a)` to `(T, b)` without an
order restriction between `a` and `b`. -/
theorem totalPathWeight_stepLattice_eq_ite_choose {T M : ℕ} (a b : Fin M) :
    totalPathWeight ((stepLattice T M).isAcyclic_iff_quiverIsAcyclic.mp
      (stepLattice_isAcyclic T M)) (fun _ _ _ ↦ (1 : ℤ))
      ((0 : Fin (T + 1)), a) (Fin.last T, b) =
      if a.val ≤ b.val then (Nat.choose T (b.val - a.val) : ℤ) else 0 := by
  by_cases hab : a.val ≤ b.val
  · rw [ite_eq_left hab]; exact totalPathWeight_stepLattice_eq_choose a b hab
  · rw [ite_eq_right hab]
    exact totalPathWeight_stepLattice_eq_zero_of_lt a b (Nat.lt_of_not_ge hab)

/-- Discrete intermediate value / crossing property: `stepLattice T M` is `D`-compatible for any
strictly increasing initial tuple `a : Fin N → Fin M` at `t = 0` and strictly increasing final
tuple `b : Fin N → Fin M` at `t = T`. -/
theorem stepLattice_isDCompatible {T M N : ℕ} {a b : Fin N → Fin M}
    (ha : StrictMono a) (hb : StrictMono b) :
    Digraph.IsDCompatible (stepLattice T M) (fun i ↦ ((0 : Fin (T + 1)), a i))
      (fun i ↦ (Fin.last T, b i)) := by
  refine timeLayered_isDCompatible (stepLattice T M) (fun h ↦ h.1)
    (fun k : Fin M ↦ (k.val : ℤ))
    (fun i j hij ↦ by dsimp only [Function.comp_apply]; exact Nat.cast_lt.mpr (ha hij))
    (fun i j hij ↦ by dsimp only [Function.comp_apply]; exact Nat.cast_lt.mpr (hb hij)) ?_
  intro i i' j j' p q tPrev t₀ zp1 zp2 zq1 zq2 _ _ _ _ _ hadj_p hadj_q hlt hle
  refine Fin.ext ?_
  rcases hadj_p.2 with hp | hp <;> rcases hadj_q.2 with hq | hq <;>
    dsimp only at hp hq hlt hle <;> omega

/-- **Vicious Random Walkers LGV Determinant Formula (general form on `stepLattice`)**:
without any order restriction between `a` and `b`, the number of non-intersecting
`N`-tuples of `2 * T`-step lattice walks from `(0, a_i)` to `(2 * T, b_i)` equals
`det(if a_i ≤ b_j then Nat.choose (2 * T) (b_j - a_i) else 0)`. -/
theorem nonIntersecting_count_eq_det_ite_choose {T M N : ℕ} {a b : Fin N → Fin M}
    (ha : StrictMono a) (hb : StrictMono b) :
    ((nonIntersectingFinset ((stepLattice (2 * T) M).isAcyclic_iff_quiverIsAcyclic.mp
      (stepLattice_isAcyclic (2 * T) M))
      (fun i ↦ ((0 : Fin (2 * T + 1)), a i)) (fun i ↦ (Fin.last (2 * T), b i)) 1).card : ℤ) =
      (Matrix.of fun i j : Fin N ↦
        if (a i).val ≤ (b j).val then
          (Nat.choose (2 * T) ((b j).val - (a i).val) : ℤ)
        else 0).det := by
  have hcomp := stepLattice_isDCompatible (T := 2 * T) ha hb
  have hlgv := Digraph.IsAcyclic.det_totalPathWeight_eq_sum_nonIntersecting_of_isDCompatible
    (stepLattice_isAcyclic (2 * T) M) (fun _ _ _ ↦ (1 : ℤ)) hcomp
  rw [← sum_nonIntersecting_const_one (stepLattice_isAcyclic (2 * T) M) _ _, ← hlgv]
  congr 1; ext i j; simp only [Matrix.of_apply]
  exact totalPathWeight_stepLattice_eq_ite_choose (a i) (b j)

/-- **Vicious Random Walkers LGV Determinant Formula**:
for `0 ≤ a_0 < ⋯ < a_{N-1}` and `0 ≤ b_0 < ⋯ < b_{N-1}` in `Fin M` with `a_i ≤ b_j` for all
`i, j`, the number of non-intersecting `N`-tuples of `2 * T`-step lattice walks from `(0, a_i)` to
`(2 * T, b_i)` equals `det(Nat.choose (2 * T) (b_j - a_i))`. -/
theorem nonIntersecting_count_eq_det_choose {T M N : ℕ} {a b : Fin N → Fin M}
    (ha : StrictMono a) (hb : StrictMono b) (hab : ∀ i j : Fin N, a i ≤ b j) :
    ((nonIntersectingFinset ((stepLattice (2 * T) M).isAcyclic_iff_quiverIsAcyclic.mp
      (stepLattice_isAcyclic (2 * T) M))
      (fun i ↦ ((0 : Fin (2 * T + 1)), a i)) (fun i ↦ (Fin.last (2 * T), b i)) 1).card : ℤ) =
      (Matrix.of fun i j : Fin N ↦ (Nat.choose (2 * T) ((b j).val - (a i).val) : ℤ)).det := by
  rw [nonIntersecting_count_eq_det_ite_choose ha hb]
  congr 1; ext i j; simp [hab i j]

/-- Direct shifted bridge to the paper's binomial determinant
$\det\bigl[\binom{2T}{T + y_k - x_j}\bigr]_{j,k}$: taking $a_j = x_j + C$ and
$b_k = y_k + T + C$ in `stepLattice (2 * T) M`, the non-intersecting path count equals the
determinant of `(if 0 ≤ T + y k - x j then choose (2*T) (T + y k - x j) else 0)`. -/
theorem nonIntersecting_count_eq_det_choose_shift {T M N : ℕ} (C : ℤ) {x y : Fin N → ℤ}
    (hx : StrictMono x) (hy : StrictMono y)
    (hx0 : ∀ j, 0 ≤ x j + C) (hxM : ∀ j, (x j + C).toNat < M)
    (hy0 : ∀ k, 0 ≤ y k + (T : ℤ) + C) (hyM : ∀ k, (y k + (T : ℤ) + C).toNat < M) :
    let a : Fin N → Fin M := fun j ↦ ⟨(x j + C).toNat, hxM j⟩
    let b : Fin N → Fin M := fun k ↦ ⟨(y k + (T : ℤ) + C).toNat, hyM k⟩
    ((nonIntersectingFinset ((stepLattice (2 * T) M).isAcyclic_iff_quiverIsAcyclic.mp
      (stepLattice_isAcyclic (2 * T) M))
      (fun j ↦ ((0 : Fin (2 * T + 1)), a j)) (fun k ↦ (Fin.last (2 * T), b k)) 1).card : ℤ) =
      (Matrix.of fun j k : Fin N ↦
        if 0 ≤ (T : ℤ) + y k - x j then
          (Nat.choose (2 * T) ((T : ℤ) + y k - x j).toNat : ℤ)
        else 0).det := by
  intro a b
  have ha : StrictMono a := fun i j hij ↦ by
    change (x i + C).toNat < (x j + C).toNat
    have hlt := hx hij; have hi := hx0 i; have hj := hx0 j; omega
  have hb : StrictMono b := fun i j hij ↦ by
    change (y i + (T : ℤ) + C).toNat < (y j + (T : ℤ) + C).toNat
    have hlt := hy hij; have hi := hy0 i; have hj := hy0 j; omega
  rw [nonIntersecting_count_eq_det_ite_choose ha hb]
  congr 1; ext j k; simp only [Matrix.of_apply, a, b]
  have hj0 := hx0 j; have hk0 := hy0 k
  by_cases hle : (x j + C).toNat ≤ (y k + (T : ℤ) + C).toNat
  · have hpos : 0 ≤ (T : ℤ) + y k - x j := by omega
    rw [ite_eq_left hle, ite_eq_left hpos]; congr 2; omega
  · have hneg : ¬ 0 ≤ (T : ℤ) + y k - x j := by omega
    rw [ite_eq_right hle, ite_eq_right hneg]

/-- Finite spatial-box symmetric `±1` simple random walk digraph on
`Fin (T + 1) × Set.Icc (-(B : ℤ)) (B : ℤ)`: edges advance time by `1` and space by `±1`. -/
def pmWalkLattice (T B : ℕ) : _root_.Digraph (Fin (T + 1) × Set.Icc (-(B : ℤ)) (B : ℤ)) where
  Adj u v := u.1.val + 1 = v.1.val ∧ (v.2.1 = u.2.1 - 1 ∨ v.2.1 = u.2.1 + 1)

/-- Definitional characterization of adjacency in `pmWalkLattice`. -/
theorem pmWalkLattice_adj_iff (T B : ℕ)
    (u v : Fin (T + 1) × Set.Icc (-(B : ℤ)) (B : ℤ)) :
    (pmWalkLattice T B).Adj u v ↔
      u.1.val + 1 = v.1.val ∧ (v.2.1 = u.2.1 - 1 ∨ v.2.1 = u.2.1 + 1) := Iff.rfl

/-- `pmWalkLattice T B` is acyclic because time strictly increases along every edge. -/
theorem pmWalkLattice_isAcyclic (T B : ℕ) : (pmWalkLattice T B).IsAcyclic :=
  timeLayered_isAcyclic (pmWalkLattice T B) (fun h ↦ h.1)

private lemma pmWalk_parity {T B : ℕ}
    {u v : Fin (T + 1) × Set.Icc (-(B : ℤ)) (B : ℤ)}
    (p : ArrowWalk (pmWalkLattice T B).AdjHom u v) :
    (v.2.1 + (v.1.val : ℤ)) % 2 = (u.2.1 + (u.1.val : ℤ)) % 2 := by
  induction p with
  | nil => rfl
  | @cons a b _ e ih =>
    have hadj : (pmWalkLattice T B).Adj a b := e.down
    have htime : (b.1.val : ℤ) = (a.1.val : ℤ) + 1 := by exact_mod_cast hadj.1.symm
    rcases hadj.2 with hdown | hup
    · rw [← ih, htime, hdown]; omega
    · rw [← ih, htime, hup]; omega

private def pmWalkToList {T B : ℕ} {u₀ v : Fin (T + 1) × Set.Icc (-(B : ℤ)) (B : ℤ)}
    (p : ArrowWalk (pmWalkLattice T B).AdjHom u₀ v) : List Bool :=
  @Quiver.Path.rec _ ⟨(pmWalkLattice T B).AdjHom⟩ u₀ (fun _ _ ↦ List Bool) []
    (fun {a b} _ _ acc ↦ decide (b.2.1 = a.2.1 + 1) :: acc) v p

private lemma pmWalkToList_nil {T B : ℕ} {u₀ : Fin (T + 1) × Set.Icc (-(B : ℤ)) (B : ℤ)} :
    pmWalkToList (ArrowWalk.nil u₀ : ArrowWalk (pmWalkLattice T B).AdjHom u₀ u₀) = [] := rfl

private lemma pmWalkToList_cons {T B : ℕ}
    {u₀ a b : Fin (T + 1) × Set.Icc (-(B : ℤ)) (B : ℤ)}
    (p' : ArrowWalk (pmWalkLattice T B).AdjHom u₀ a) (ed : (pmWalkLattice T B).AdjHom a b) :
    pmWalkToList (p'.cons ed) = decide (b.2.1 = a.2.1 + 1) :: pmWalkToList p' := rfl

private lemma pmWalkToList_spec {T B : ℕ} {z₀ : Set.Icc (-(B : ℤ)) (B : ℤ)} :
    ∀ {v : Fin (T + 1) × Set.Icc (-(B : ℤ)) (B : ℤ)}
      (p : ArrowWalk (pmWalkLattice T B).AdjHom ((0 : Fin (T + 1)), z₀) v),
      (pmWalkToList p).length = v.1.val ∧
        v.2.1 = z₀.1 + 2 * ((pmWalkToList p).count true : ℤ) - (v.1.val : ℤ) := by
  intro v p
  induction p with
  | nil => simp [pmWalkToList_nil]
  | @cons a b _ ed ih =>
    rcases ih with ⟨hlen, hz⟩
    have hadj : (pmWalkLattice T B).Adj a b := ed.down
    have htime : a.1.val + 1 = b.1.val := hadj.1
    rw [pmWalkToList_cons]
    by_cases hup : b.2.1 = a.2.1 + 1
    · rw [decide_eq_true hup, List.length_cons, List.count_cons_self]
      refine ⟨by omega, by omega⟩
    · have hdown : b.2.1 = a.2.1 - 1 := hadj.2.resolve_right hup
      rw [decide_eq_false hup, List.length_cons, List.count_cons_of_ne (by decide)]
      refine ⟨by omega, by omega⟩

private lemma pmWalkToList_injective {T B : ℕ} {z₀ v : _} :
    Function.Injective (@pmWalkToList T B z₀ v) := by
  intro p q hpq
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons _ _ => exfalso; rw [pmWalkToList_nil, pmWalkToList_cons] at hpq; cases hpq
  | @cons a₁ _ _ e₁ ih =>
    cases q with
    | nil => exfalso; rw [pmWalkToList_cons, pmWalkToList_nil] at hpq; cases hpq
    | @cons a₂ _ _ e₂ =>
      have hadj1 : (pmWalkLattice T B).Adj a₁ _ := e₁.down
      have hadj2 : (pmWalkLattice T B).Adj a₂ _ := e₂.down
      rw [pmWalkToList_cons, pmWalkToList_cons] at hpq
      obtain ⟨hhead, htail⟩ := List.cons.inj hpq
      have ha_t : a₁.1 = a₂.1 := Fin.ext (by have h1 := hadj1.1; have h2 := hadj2.1; omega)
      have ha_z : a₁.2 = a₂.2 := Subtype.ext (by
        rcases hadj1.2 with h1 | h1 <;> rcases hadj2.2 with h2 | h2 <;> simp_all)
      have ha : a₁ = a₂ := Prod.ext ha_t ha_z
      subst ha
      have he : e₁ = e₂ := by rcases e₁; rcases e₂; rfl
      subst he; congr 1; exact ih htail

private lemma pmWalkToList_castWalkEnd {T B : ℕ}
    {u v w : Fin (T + 1) × Set.Icc (-(B : ℤ)) (B : ℤ)} (h : v = w)
    (p : ArrowWalk (pmWalkLattice T B).AdjHom u v) :
    pmWalkToList (castWalkEnd h p) = pmWalkToList p := by
  cases h; rfl

private def listToPmWalk {T R : ℕ} (x : ℤ) (hx : -(R : ℤ) + T ≤ x ∧ x + T ≤ R) :
    ∀ (t : ℕ) (ht : t ≤ 2 * T) (l : List Bool) (_ : l.length = t),
      ArrowWalk (pmWalkLattice (2 * T) (2 * R)).AdjHom
        ((0 : Fin (2 * T + 1)), ⟨2 * x, Set.mem_Icc.mpr (by omega)⟩)
        (⟨t, Nat.lt_succ_of_le ht⟩,
          ⟨2 * x + 2 * (l.count true : ℤ) - (t : ℤ), Set.mem_Icc.mpr (by
            have hcnt : l.count true ≤ t := by
              calc l.count true ≤ l.length := List.count_le_length
                _ = t := ‹_›
            push_cast; omega)⟩)
  | 0, _, [], _ =>
    let u₀ : Fin (2 * T + 1) × Set.Icc (-((2 * R : ℕ) : ℤ)) ((2 * R : ℕ) : ℤ) :=
      ((0 : Fin (2 * T + 1)), ⟨2 * x, Set.mem_Icc.mpr (by omega)⟩)
    castWalkEnd (v := u₀) (Prod.ext (Fin.ext rfl) (Subtype.ext (by simp [u₀]))) (ArrowWalk.nil u₀)
  | 0, _, _ :: _, hl => False.elim (by simp at hl)
  | _ + 1, _, [], hl => False.elim (by simp at hl)
  | t + 1, ht, false :: l, hl =>
    (listToPmWalk x hx t (Nat.le_of_succ_le ht) l (by simpa using hl)).cons
      ⟨⟨rfl, Or.inl (by simp; omega)⟩⟩
  | t + 1, ht, true :: l, hl =>
    (listToPmWalk x hx t (Nat.le_of_succ_le ht) l (by simpa using hl)).cons
      ⟨⟨rfl, Or.inr (by simp; omega)⟩⟩

private lemma pmWalkToList_listToPmWalk {T R : ℕ} (x : ℤ) (hx : -(R : ℤ) + T ≤ x ∧ x + T ≤ R) :
    ∀ (t : ℕ) (ht : t ≤ 2 * T) (l : List Bool) (hl : l.length = t),
      pmWalkToList (listToPmWalk x hx t ht l hl) = l
  | 0, _, [], _ => by
    dsimp only [listToPmWalk]
    rw [pmWalkToList_castWalkEnd]
    exact pmWalkToList_nil
  | 0, _, _ :: _, hl => False.elim (by simp at hl)
  | _ + 1, _, [], hl => False.elim (by simp at hl)
  | t + 1, ht, false :: l, hl => by
    dsimp only [listToPmWalk]; rw [pmWalkToList_cons]
    have hf : decide (2 * x + 2 * ((false :: l).count true : ℤ) - ((t + 1 : ℕ) : ℤ) =
        2 * x + 2 * (l.count true : ℤ) - (t : ℤ) + 1) = false :=
      decide_eq_false (by simp; omega)
    rw [hf, pmWalkToList_listToPmWalk x hx t (Nat.le_of_succ_le ht) l (by simpa using hl)]
  | t + 1, ht, true :: l, hl => by
    dsimp only [listToPmWalk]; rw [pmWalkToList_cons]
    have ht' : decide (2 * x + 2 * ((true :: l).count true : ℤ) - ((t + 1 : ℕ) : ℤ) =
        2 * x + 2 * (l.count true : ℤ) - (t : ℤ) + 1) = true :=
      decide_eq_true (by simp; omega)
    rw [ht', pmWalkToList_listToPmWalk x hx t (Nat.le_of_succ_le ht) l (by simpa using hl)]

/-- Total unit-weight path count in `pmWalkLattice (2 * T) (2 * R)` from `(0, 2 * x)` to
`(2 * T, 2 * y)` equals `if 0 ≤ T + y - x then Nat.choose (2 * T) (T + y - x).toNat else 0`
when `-(R : ℤ) + T ≤ x ≤ R - T` and `-(R : ℤ) ≤ y ≤ R`. -/
theorem totalPathWeight_pmWalkLattice_eq_choose {T R : ℕ} {x y : ℤ}
    (hxR : -(R : ℤ) + T ≤ x ∧ x + T ≤ R) (hyR : -(R : ℤ) ≤ y ∧ y ≤ R) :
    let u0 : Fin (2 * T + 1) × Set.Icc (-((2 * R : ℕ) : ℤ)) ((2 * R : ℕ) : ℤ) :=
      (0, ⟨2 * x, Set.mem_Icc.mpr (by omega)⟩)
    let v0 : Fin (2 * T + 1) × Set.Icc (-((2 * R : ℕ) : ℤ)) ((2 * R : ℕ) : ℤ) :=
      (Fin.last (2 * T), ⟨2 * y, Set.mem_Icc.mpr (by omega)⟩)
    totalPathWeight ((pmWalkLattice (2 * T) (2 * R)).isAcyclic_iff_quiverIsAcyclic.mp
      (pmWalkLattice_isAcyclic (2 * T) (2 * R))) (fun _ _ _ ↦ (1 : ℤ)) u0 v0 =
      if 0 ≤ (T : ℤ) + y - x then
        (Nat.choose (2 * T) ((T : ℤ) + y - x).toNat : ℤ)
      else 0 := by
  intro u0 v0
  have hacyc := (pmWalkLattice (2 * T) (2 * R)).isAcyclic_iff_quiverIsAcyclic.mp
    (pmWalkLattice_isAcyclic (2 * T) (2 * R))
  by_cases hreach : 0 ≤ (T : ℤ) + y - x ∧ (T : ℤ) + y - x ≤ 2 * T
  · have hpos : 0 ≤ (T : ℤ) + y - x := hreach.1
    rw [ite_eq_left hpos,
      totalPathWeight_const_one_eq_card (pmWalkLattice_isAcyclic (2 * T) (2 * R))]
    let targetFinset :=
      Finset.powersetCard ((T : ℤ) + y - x).toNat (Finset.univ : Finset (Fin (2 * T)))
    have hcard_eq : (arrowWalkFinset hacyc u0 v0).card = targetFinset.card := by
      refine Finset.card_nbij (fun p ↦ finsetOfListBool (2 * T) (pmWalkToList p)) ?_ ?_ ?_
      · intro p _
        rw [Finset.mem_coe, Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        obtain ⟨hlen, hz⟩ := pmWalkToList_spec p
        change (pmWalkToList p).length = 2 * T at hlen
        change 2 * y = 2 * x + 2 * ((pmWalkToList p).count true : ℤ) - (2 * T : ℤ) at hz
        have hcnt : (pmWalkToList p).count true =
            (finsetOfListBool (2 * T) (pmWalkToList p)).card := by
          have hrec := listBoolOfFinset_count (2 * T) (finsetOfListBool (2 * T) (pmWalkToList p))
          rw [listBoolOfFinset_finsetOfListBool (2 * T) _ hlen] at hrec; exact hrec
        rw [← hcnt]; omega
      · intro p₁ _ p₂ _ h
        dsimp only at h; apply pmWalkToList_injective
        rw [← listBoolOfFinset_finsetOfListBool (2 * T) (pmWalkToList p₁) (pmWalkToList_spec p₁).1,
          ← listBoolOfFinset_finsetOfListBool (2 * T) (pmWalkToList p₂) (pmWalkToList_spec p₂).1,
          h]
      · intro S hS
        rw [Finset.mem_coe, Finset.mem_powersetCard] at hS
        have hcnt_eq : (listBoolOfFinset (2 * T) S).count true = ((T : ℤ) + y - x).toNat := by
          rw [listBoolOfFinset_count, hS.2]
        have hcnt_le : (listBoolOfFinset (2 * T) S).count true ≤ 2 * T := by omega
        have hfin : ((⟨2 * T, Nat.lt_succ_of_le le_rfl⟩ : Fin (2 * T + 1)),
            (⟨2 * x + 2 * ((listBoolOfFinset (2 * T) S).count true : ℤ) - (2 * T : ℤ),
              Set.mem_Icc.mpr (by push_cast; omega)⟩ :
              Set.Icc (-((2 * R : ℕ) : ℤ)) ((2 * R : ℕ) : ℤ))) = v0 := by
          refine Prod.ext (Fin.ext rfl) (Subtype.ext ?_)
          change 2 * x + 2 * ((listBoolOfFinset (2 * T) S).count true : ℤ) - (2 * T : ℤ) = 2 * y
          rw [hcnt_eq]; omega
        let p : ArrowWalk (pmWalkLattice (2 * T) (2 * R)).AdjHom u0 v0 :=
          castWalkEnd hfin (listToPmWalk x hxR (2 * T) le_rfl (listBoolOfFinset (2 * T) S)
            (listBoolOfFinset_length (2 * T) S))
        refine ⟨p, mem_arrowWalkFinset hacyc p, ?_⟩
        dsimp only [p]
        rw [pmWalkToList_castWalkEnd, pmWalkToList_listToPmWalk,
          finsetOfListBool_listBoolOfFinset]
    rw [hcard_eq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · have hempty : IsEmpty (ArrowWalk (pmWalkLattice (2 * T) (2 * R)).AdjHom u0 v0) := ⟨fun p ↦ by
      obtain ⟨hlen, hz⟩ := pmWalkToList_spec p
      have hcnt : (pmWalkToList p).count true ≤ (pmWalkToList p).length := List.count_le_length
      change (pmWalkToList p).length = 2 * T at hlen
      change 2 * y = 2 * x + 2 * ((pmWalkToList p).count true : ℤ) - (2 * T : ℤ) at hz
      omega⟩
    rw [totalPathWeight_eq_zero_of_isEmpty _ _ hempty]
    by_cases hpos : 0 ≤ (T : ℤ) + y - x
    · rw [ite_eq_left hpos]
      rw [Nat.choose_eq_zero_of_lt (by omega : 2 * T < ((T : ℤ) + y - x).toNat), Nat.cast_zero]
    · rw [ite_eq_right hpos]

/-- `pmWalkLattice (2 * T) (2 * R)` is `D`-compatible for strictly increasing even starting
points `(0, 2 * x_i)` and ending points `(2 * T, 2 * y_j)`. -/
theorem pmWalkLattice_isDCompatible {T R N : ℕ} {x y : Fin N → ℤ}
    (hx : StrictMono x) (hy : StrictMono y)
    (hxR : ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R) (hyR : ∀ j, -(R : ℤ) ≤ y j ∧ y j ≤ R) :
    Digraph.IsDCompatible (pmWalkLattice (2 * T) (2 * R))
      (fun i ↦ ((0 : Fin (2 * T + 1)), ⟨2 * x i, Set.mem_Icc.mpr (by have := hxR i; omega)⟩))
      (fun j ↦ (Fin.last (2 * T), ⟨2 * y j, Set.mem_Icc.mpr (by have := hyR j; omega)⟩)) := by
  refine timeLayered_isDCompatible (pmWalkLattice (2 * T) (2 * R)) (fun h ↦ h.1) Subtype.val
    (fun i j hij ↦ by dsimp only [Function.comp_apply]; have := hx hij; omega)
    (fun i j hij ↦ by dsimp only [Function.comp_apply]; have := hy hij; omega) ?_
  let _ : _root_.Quiver (Fin (2 * T + 1) × Set.Icc (-((2 * R : ℕ) : ℤ)) ((2 * R : ℕ) : ℤ)) :=
    ⟨(pmWalkLattice (2 * T) (2 * R)).AdjHom⟩
  intro i i' j j' p q tPrev t₀ zp1 zp2 zq1 zq2 _ hp1 _ hq1 _ hadj_p hadj_q hlt hle
  have hpar_p : (zp1.1 + (tPrev.val : ℤ)) % 2 = 0 := by
    obtain ⟨p₁, _, _⟩ := _root_.Quiver.Path.exists_eq_comp_of_mem_vertices p hp1
    exact (pmWalk_parity p₁).trans (by simp)
  have hpar_q : (zq1.1 + (tPrev.val : ℤ)) % 2 = 0 := by
    obtain ⟨q₁, _, _⟩ := _root_.Quiver.Path.exists_eq_comp_of_mem_vertices q hq1
    exact (pmWalk_parity q₁).trans (by simp)
  refine Subtype.ext ?_
  rcases hadj_p.2 with hp | hp <;> rcases hadj_q.2 with hq | hq <;>
    dsimp only at hp hq hlt hle <;> omega

/-- **Discrete-time vicious random walkers theorem**:
the number of non-intersecting `N`-tuples of `2 * T`-step `±1` random walks on
`pmWalkLattice (2 * T) (2 * R)` starting at `(0, 2 * x_j)` and ending at `(2 * T, 2 * y_j)`
equals the binomial determinant
`det [if 0 ≤ T + y k - x j then Nat.choose (2 * T) (T + y k - x j).toNat else 0]_{j,k}`. -/
theorem viciousWalkers_count_eq_det_choose {T R N : ℕ} {x y : Fin N → ℤ}
    (hx : StrictMono x) (hy : StrictMono y)
    (hxR : ∀ j, -(R : ℤ) + T ≤ x j ∧ x j + T ≤ R) (hyR : ∀ k, -(R : ℤ) ≤ y k ∧ y k ≤ R) :
    ((nonIntersectingFinset ((pmWalkLattice (2 * T) (2 * R)).isAcyclic_iff_quiverIsAcyclic.mp
      (pmWalkLattice_isAcyclic (2 * T) (2 * R)))
      (fun j ↦ ((0 : Fin (2 * T + 1)), ⟨2 * x j, Set.mem_Icc.mpr (by have := hxR j; omega)⟩))
      (fun k ↦ (Fin.last (2 * T), ⟨2 * y k, Set.mem_Icc.mpr (by have := hyR k; omega)⟩))
      1).card : ℤ) =
      (Matrix.of fun j k : Fin N ↦
        if 0 ≤ (T : ℤ) + y k - x j then
          (Nat.choose (2 * T) ((T : ℤ) + y k - x j).toNat : ℤ)
        else 0).det := by
  have hxR' : ∀ j, -(R : ℤ) ≤ x j ∧ x j ≤ R := fun j ↦ by have := hxR j; omega
  have hcomp := pmWalkLattice_isDCompatible (T := T) hx hy hxR' hyR
  have hlgv := Digraph.IsAcyclic.det_totalPathWeight_eq_sum_nonIntersecting_of_isDCompatible
    (pmWalkLattice_isAcyclic (2 * T) (2 * R)) (fun _ _ _ ↦ (1 : ℤ)) hcomp
  rw [← sum_nonIntersecting_const_one (pmWalkLattice_isAcyclic (2 * T) (2 * R)) _ _, ← hlgv]
  congr 1; ext j k; simp only [Matrix.of_apply]
  exact totalPathWeight_pmWalkLattice_eq_choose (hxR j) (hyR k)

/-- Specialization of `viciousWalkers_count_eq_det_choose` when every endpoint is reachable
(`∀ j k, -(T : ℤ) ≤ y k - x j`). -/
theorem viciousWalkers_count_eq_det_choose_of_reach {T R N : ℕ} {x y : Fin N → ℤ}
    (hx : StrictMono x) (hy : StrictMono y)
    (hxR : ∀ j, -(R : ℤ) + T ≤ x j ∧ x j + T ≤ R) (hyR : ∀ k, -(R : ℤ) ≤ y k ∧ y k ≤ R)
    (hreach : ∀ j k, -(T : ℤ) ≤ y k - x j) :
    ((nonIntersectingFinset ((pmWalkLattice (2 * T) (2 * R)).isAcyclic_iff_quiverIsAcyclic.mp
      (pmWalkLattice_isAcyclic (2 * T) (2 * R)))
      (fun j ↦ ((0 : Fin (2 * T + 1)), ⟨2 * x j, Set.mem_Icc.mpr (by have := hxR j; omega)⟩))
      (fun k ↦ (Fin.last (2 * T), ⟨2 * y k, Set.mem_Icc.mpr (by have := hyR k; omega)⟩))
      1).card : ℤ) =
      (Matrix.of fun j k : Fin N ↦ (Nat.choose (2 * T) ((T : ℤ) + y k - x j).toNat : ℤ)).det := by
  rw [viciousWalkers_count_eq_det_choose hx hy hxR hyR]
  congr 1; ext j k
  simp only [Matrix.of_apply]
  have hpos : 0 ≤ (T : ℤ) + y k - x j := by have := hreach j k; omega
  rw [ite_eq_left hpos]

end ViciousWalkers

end Papers.arxiv_2404_00281
