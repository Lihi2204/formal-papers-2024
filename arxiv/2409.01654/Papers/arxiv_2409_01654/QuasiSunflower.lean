module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xizhi Liu, Jie Ma, Tianhen Wang, Tianming
   Zhu, "Uniquely colorable hypergraphs", arXiv:2409.01654, https://arxiv.org/abs/2409.01654v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Embedding
public import Papers.arxiv_2409_01654.Preliminaries

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasi-Sunflowers and the All-Small-Homomorphisms Fiber Bound for `arXiv:2409.01654`

Formalization of $r$-uniform quasi-sunflowers $\mathcal{S}^r(v_1, \dots, v_m)$, pairwise coverage
of quasi-sunflower chains, inductive construction of quasi-sunflower chains inside color-avoiding
vertex sets, intersection lower bounds on color classes, and the two-color bound
$|\vartheta(\varphi^{-1}(i))| \le 2$ when homomorphisms have only small color classes, from Xizhi
Liu, Jie Ma, Tianhen Wang, and Tianming Zhu, *Uniquely colorable hypergraphs*
(`arXiv:2409.01654`), proved in Lean with standard Lean axioms.

## Main declarations

- `quasiSunflowerEdges`, `quasiSunflowerEdges_def`, `quasiSunflowerEdges_eq_of_le`,
  `mem_quasiSunflowerEdges_iff`, `card_of_mem_quasiSunflowerEdges`
- `quasiSunflower`, `quasiSunflower_def`, `edges_quasiSunflower`, `mem_quasiSunflower_edges_iff`
- `quasiSunflowerEdges_two_covered`, `quasiSunflowerEdges_inj_hom`, `quasiSunflower_two_covered`,
  `quasiSunflower_inj_hom`
- `exists_quasiSunflower_chain_of_lt`, `exists_quasiSunflower_chain`
- `card_colorClass_inter_gt_of_lt`, `card_colorClass_inter_gt`
- `card_image_union_le_of_lt`, `card_image_union_le`, `card_image_fiber_le_r_of_lt`,
  `card_image_fiber_le_r`
- `card_image_fiber_le_two_of_isSmallHom_of_lt`, `card_image_fiber_le_two_of_isSmallHom`,
  `card_image_fiber_le_two_of_all_isSmallHom_of_lt`, `card_image_fiber_le_two_of_all_isSmallHom`

## Source correspondence

- `main.tex`:
  - Lines `635–650` (`\label{PROP:case-all-small}`, fiber-image bound part):
    `card_image_fiber_le_two_of_all_isSmallHom_of_lt`, `card_image_fiber_le_two_of_all_isSmallHom`.
  - Lines `1282–1286`: `quasiSunflowerEdges`, `quasiSunflower`.
  - Lines `1497–1502`: `quasiSunflower_two_covered`,
    `quasiSunflower_inj_hom`.
  - Lines `1514–1577`: `exists_quasiSunflower_chain_of_lt`,
    `exists_quasiSunflower_chain`.
  - Lines `1804–1875`: `card_colorClass_inter_gt_of_lt`,
    `card_colorClass_inter_gt`.
  - Lines `1877–1912` (`\label{Claim:colors-in-V-I}` and concluding deduction):
    `card_image_union_le_of_lt`, `card_image_union_le`, `card_image_fiber_le_r_of_lt`,
    `card_image_fiber_le_r`, `card_image_fiber_le_two_of_isSmallHom_of_lt`,
    `card_image_fiber_le_two_of_isSmallHom`.

## Formalization Notes

None.
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2409_01654

/-! ### 1. Quasi-sunflower edge sets and $r$-uniform hypergraphs -/

section QuasiSunflowerDef

/-- Every petal slice index $(r - 1) j + a$ with $j < \lfloor (m - 1) / (r - 1) \rfloor$ and
$a < r - 1$ lies strictly below $m - 1$. -/
theorem quasiSunflower_petal_idx_lt_sub_one {r m j a : ℕ} (hj : j < (m - 1) / (r - 1))
    (ha : a < r - 1) : (r - 1) * j + a < m - 1 := by
  have h1 := Nat.mul_le_mul_left (r - 1) (Nat.succ_le_of_lt hj)
  rw [Nat.mul_succ] at h1
  have h2 := Nat.div_add_mod (m - 1) (r - 1)
  omega

/-- Every petal slice index $(r - 1) j + a$ with $j < \lfloor (m - 1) / (r - 1) \rfloor$ and
$a < r - 1$ lies strictly below $m$. -/
theorem quasiSunflower_petal_idx_lt {r m j a : ℕ} (hj : j < (m - 1) / (r - 1))
    (ha : a < r - 1) : (r - 1) * j + a < m :=
  (quasiSunflower_petal_idx_lt_sub_one hj ha).trans_le (Nat.sub_le m 1)

/-- The edge family of the $r$-uniform **quasi-sunflower** $\mathcal{S}^r(v_0, \dots, v_{m-1})$ on
an ordered tuple $v : \mathrm{Fin}\,m \to V$ (returning $\emptyset$ outside $2 \le r \le m$): with
$q = \lfloor (m - 1) / (r - 1) \rfloor$, it consists of the $q$ petals
$\{v_{(r-1)j}, \dots, v_{(r-1)(j+1)-1}, v_{m-1}\}$ ($0 \le j < q$) together with the tail
$\{v_{m-r}, \dots, v_{m-1}\}$. -/
def quasiSunflowerEdges {V : Type*} [DecidableEq V] (r : ℕ) {m : ℕ} (v : Fin m → V) :
    Finset (Finset V) :=
  if h : 2 ≤ r ∧ r ≤ m then
    insert (univ.image fun a : Fin r ↦ v ⟨m - r + a.1, by omega⟩)
      ((univ : Finset (Fin ((m - 1) / (r - 1)))).image fun j ↦
        insert (v ⟨m - 1, by omega⟩)
          (univ.image fun a : Fin (r - 1) ↦
            v ⟨(r - 1) * j.1 + a.1, quasiSunflower_petal_idx_lt j.2 a.2⟩))
  else ∅

/-- Definitional unfolding of `quasiSunflowerEdges r v`. -/
lemma quasiSunflowerEdges_def {V : Type*} [DecidableEq V] (r : ℕ) {m : ℕ} (v : Fin m → V) :
    quasiSunflowerEdges r v =
      if h : 2 ≤ r ∧ r ≤ m then
        insert (univ.image fun a : Fin r ↦ v ⟨m - r + a.1, by omega⟩)
          ((univ : Finset (Fin ((m - 1) / (r - 1)))).image fun j ↦
            insert (v ⟨m - 1, by omega⟩)
              (univ.image fun a : Fin (r - 1) ↦
                v ⟨(r - 1) * j.1 + a.1, quasiSunflower_petal_idx_lt j.2 a.2⟩))
      else ∅ := by rfl

/-- Explicit formula for `quasiSunflowerEdges r v` when $2 \le r \le m$. -/
theorem quasiSunflowerEdges_eq_of_le {V : Type*} [DecidableEq V] {r m : ℕ} (hr : 2 ≤ r)
    (hrm : r ≤ m) (v : Fin m → V) :
    quasiSunflowerEdges r v =
      insert (univ.image fun a : Fin r ↦ v ⟨m - r + a.1, by omega⟩)
        ((univ : Finset (Fin ((m - 1) / (r - 1)))).image fun j ↦
          insert (v ⟨m - 1, by omega⟩)
            (univ.image fun a : Fin (r - 1) ↦
              v ⟨(r - 1) * j.1 + a.1, quasiSunflower_petal_idx_lt j.2 a.2⟩)) := by
  rw [quasiSunflowerEdges_def, dite_eq_left_of_eq_true (eq_true ⟨hr, hrm⟩)]

/-- Membership characterization of `quasiSunflowerEdges r v` when $2 \le r \le m$. -/
theorem mem_quasiSunflowerEdges_iff {V : Type*} [DecidableEq V] {r m : ℕ} (hr : 2 ≤ r)
    (hrm : r ≤ m) {v : Fin m → V} {e : Finset V} :
    e ∈ quasiSunflowerEdges r v ↔
      e = (univ.image fun a : Fin r ↦ v ⟨m - r + a.1, by omega⟩) ∨
        ∃ j : Fin ((m - 1) / (r - 1)),
          e = insert (v ⟨m - 1, by omega⟩)
            (univ.image fun a : Fin (r - 1) ↦
              v ⟨(r - 1) * j.1 + a.1, quasiSunflower_petal_idx_lt j.2 a.2⟩) := by
  rw [quasiSunflowerEdges_eq_of_le hr hrm, mem_insert, mem_image]
  simp only [mem_univ, true_and, eq_comm]

/-- Every hyperedge in `quasiSunflowerEdges r v` on an injective tuple $v$ has cardinality $r$. -/
theorem card_of_mem_quasiSunflowerEdges {V : Type*} [DecidableEq V] {r m : ℕ}
    (hr : 2 ≤ r) (hrm : r ≤ m) {v : Fin m → V} (hv : Function.Injective v) {e : Finset V}
    (he : e ∈ quasiSunflowerEdges r v) : #e = r := by
  rcases (mem_quasiSunflowerEdges_iff hr hrm).mp he with rfl | ⟨j, rfl⟩
  · rw [card_image_of_injective _ (fun a b hab ↦ Fin.ext (by
      have := Fin.ext_iff.mp (hv hab); dsimp at this; omega)), card_univ, Fintype.card_fin]
  · have hnot : v ⟨m - 1, by omega⟩ ∉
        univ.image (fun a : Fin (r - 1) ↦
          v ⟨(r - 1) * j.1 + a.1, quasiSunflower_petal_idx_lt j.2 a.2⟩) := by
      intro hmem; rcases mem_image.mp hmem with ⟨a, _, haEq⟩
      have hidx := Fin.ext_iff.mp (hv haEq); dsimp at hidx
      have hlt := quasiSunflower_petal_idx_lt_sub_one j.2 a.2; omega
    rw [card_insert_of_notMem hnot, card_image_of_injective _ (fun a b hab ↦ Fin.ext (by
      have := Fin.ext_iff.mp (hv hab); dsimp at this; omega)), card_univ, Fintype.card_fin]
    omega

/-- The $r$-uniform **quasi-sunflower** hypergraph $\mathcal{S}^r(v_0, \dots, v_{m-1})$ on an
injective tuple $v : \mathrm{Fin}\,m \hookrightarrow V$ for $2 \le r \le m$. -/
def quasiSunflower {V : Type*} [DecidableEq V] {r m : ℕ} (hr : 2 ≤ r) (hrm : r ≤ m)
    (v : Fin m ↪ V) : UniformHypergraph r V where
  edges := quasiSunflowerEdges r v
  edge_card _e he := card_of_mem_quasiSunflowerEdges hr hrm v.injective he

/-- Definitional unfolding of `quasiSunflower hr hrm v`. -/
lemma quasiSunflower_def {V : Type*} [DecidableEq V] {r m : ℕ} (hr : 2 ≤ r) (hrm : r ≤ m)
    (v : Fin m ↪ V) :
    quasiSunflower hr hrm v = ⟨quasiSunflowerEdges r v,
      fun _e he ↦ card_of_mem_quasiSunflowerEdges hr hrm v.injective he⟩ := by rfl

/-- The edge finset of `quasiSunflower hr hrm v` is `quasiSunflowerEdges r v`. -/
@[simp, grind =] theorem edges_quasiSunflower {V : Type*} [DecidableEq V] {r m : ℕ}
    (hr : 2 ≤ r) (hrm : r ≤ m) (v : Fin m ↪ V) :
    (quasiSunflower hr hrm v).edges = quasiSunflowerEdges r v := by rfl

/-- Membership in `(quasiSunflower hr hrm v).edges` reduces to `quasiSunflowerEdges r v`. -/
@[grind =] theorem mem_quasiSunflower_edges_iff {V : Type*} [DecidableEq V] {r m : ℕ}
    (hr : 2 ≤ r) (hrm : r ≤ m) {v : Fin m ↪ V} {e : Finset V} :
    e ∈ (quasiSunflower hr hrm v).edges ↔ e ∈ quasiSunflowerEdges r v := by rfl

end QuasiSunflowerDef

/-! ### 2. Base $(r - 1)$-slices and pairwise coverage of quasi-sunflower chains -/

section BaseSlicesAndCoverage

private lemma base_case_quasiSunflowerEdges {V : Type*} [DecidableEq V] {r : ℕ} (hr : 2 ≤ r)
    (v : Fin r → V) : quasiSunflowerEdges r v = {univ.image v} := by
  ext e; rw [mem_quasiSunflowerEdges_iff hr le_rfl, mem_singleton]
  have htail : (univ.image fun a : Fin r ↦ v ⟨r - r + a.1, by omega⟩) = univ.image v := by
    congr 1; ext a; simp
  have hdiv : (r - 1) / (r - 1) = 1 := Nat.div_self (by omega)
  refine ⟨?_, fun h ↦ Or.inl (h.trans htail.symm)⟩
  rintro (rfl | ⟨j, rfl⟩)
  · exact htail
  · have hj0 : j.1 = 0 := by have := j.2; omega
    ext x; simp only [mem_insert, mem_image, mem_univ, true_and]
    refine ⟨?_, fun ⟨b, hb⟩ ↦ ?_⟩
    · rintro (rfl | ⟨a, rfl⟩)
      · exact ⟨⟨r - 1, by omega⟩, rfl⟩
      · exact ⟨⟨(r - 1) * j.1 + a.1, quasiSunflower_petal_idx_lt j.2 a.2⟩, rfl⟩
    · subst hb
      by_cases hbr : b.1 = r - 1
      · exact Or.inl (congrArg v (Fin.ext (by dsimp; omega)))
      · exact Or.inr ⟨⟨b.1, by have := b.2; omega⟩, congrArg v (Fin.ext (by dsimp; simp [hj0]))⟩

/-- The $t + 1$ shadow $(r - 1)$-slices ($t = \lfloor (\ell - 1) / (r - 1) \rfloor$) of an
$\ell$-tuple $u : \mathrm{Fin}\,\ell \to V$ ($\ell \ge r \ge 2$) used to step from $\ell$ to
$\ell + 1$. -/
private def stepBaseSlice {V : Type*} [DecidableEq V] {r ℓ : ℕ} (hℓ : r ≤ ℓ)
    (u : Fin ℓ → V) (j : Fin ((ℓ - 1) / (r - 1) + 1)) : Finset V :=
  if hj : j.1 < (ℓ - 1) / (r - 1) then
    univ.image fun a : Fin (r - 1) ↦ u ⟨(r - 1) * j.1 + a.1, quasiSunflower_petal_idx_lt hj a.2⟩
  else
    univ.image fun a : Fin (r - 1) ↦ u ⟨ℓ + 1 - r + a.1, by omega⟩

private lemma quasiSunflowerEdges_succ_eq_image_stepBaseSlice {V : Type*} [DecidableEq V]
    {r ℓ : ℕ} (hr : 2 ≤ r) (hℓ : r ≤ ℓ) (v : Fin (ℓ + 1) → V) :
    quasiSunflowerEdges r v =
      (univ : Finset (Fin ((ℓ - 1) / (r - 1) + 1))).image fun j ↦
        insert (v ⟨ℓ, by omega⟩)
          (stepBaseSlice hℓ (fun i : Fin ℓ ↦ v ⟨i.1, by omega⟩) j) := by
  let u : Fin ℓ → V := fun i ↦ v ⟨i.1, by omega⟩
  let t : ℕ := (ℓ - 1) / (r - 1)
  let q : ℕ := ℓ / (r - 1)
  have htail_eq : (univ.image fun a : Fin r ↦ v ⟨(ℓ + 1) - r + a.1, by omega⟩) =
      insert (v ⟨ℓ, by omega⟩) (stepBaseSlice hℓ u ⟨t, by omega⟩) := by
    have hlast : stepBaseSlice hℓ u ⟨t, by omega⟩ =
        univ.image fun a : Fin (r - 1) ↦ u ⟨ℓ + 1 - r + a.1, by omega⟩ := by
      dsimp only [stepBaseSlice]
      exact dite_eq_right_of_eq_false (eq_false (Nat.lt_irrefl t))
    rw [hlast]; ext x; simp only [mem_image, mem_univ, true_and, mem_insert, u]
    constructor
    · rintro ⟨a, rfl⟩
      by_cases ha : a.1 = r - 1
      · exact Or.inl (congrArg v (Fin.ext (by dsimp; omega)))
      · exact Or.inr ⟨⟨a.1, by have := a.2; omega⟩, rfl⟩
    · rintro (rfl | ⟨a, rfl⟩)
      · exact ⟨⟨r - 1, by omega⟩, congrArg v (Fin.ext (by dsimp; omega))⟩
      · exact ⟨⟨a.1, by have := a.2; omega⟩, rfl⟩
  have hdiv_t : (r - 1) * t + (ℓ - 1) % (r - 1) = ℓ - 1 := Nat.div_add_mod (ℓ - 1) (r - 1)
  have hmod_t : (ℓ - 1) % (r - 1) < r - 1 := Nat.mod_lt (ℓ - 1) (by omega)
  have hdiv_ℓ : (r - 1) * q + ℓ % (r - 1) = ℓ := Nat.div_add_mod ℓ (r - 1)
  have hmod_ℓ : ℓ % (r - 1) < r - 1 := Nat.mod_lt ℓ (by omega)
  have hqt : q = t ∨ q = t + 1 := by
    by_cases hlt : q < t
    · exfalso
      have hle := Nat.mul_le_mul_left (r - 1) (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at hle; omega
    · by_cases hgt : t + 2 ≤ q
      · exfalso
        have hle := Nat.mul_le_mul_left (r - 1) hgt
        have hmul2 : (r - 1) * (t + 2) = (r - 1) * t + (r - 1) + (r - 1) := by ring
        rw [hmul2] at hle; omega
      · omega
  ext e; rw [mem_quasiSunflowerEdges_iff hr (by omega : r ≤ ℓ + 1)]
  simp only [Nat.add_sub_cancel, mem_image, mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨⟨t, by omega⟩, htail_eq.symm⟩
    · have hj_lt_q : j.1 < q := by simp [q]
      by_cases hjt : j.1 < t
      · refine ⟨⟨j.1, by omega⟩, ?_⟩
        dsimp only [stepBaseSlice]; rw [dite_eq_left_of_eq_true (eq_true hjt)]
      · have hj_eq : j.1 = t := by rcases hqt with h | h <;> omega
        have hq_eq : q = t + 1 := by rcases hqt with h | h <;> omega
        have hmul_t1 : (r - 1) * q = (r - 1) * t + (r - 1) := by rw [hq_eq]; ring
        refine ⟨⟨t, by omega⟩, ?_⟩
        dsimp only [stepBaseSlice]; rw [dite_eq_right_of_eq_false (eq_false (Nat.lt_irrefl t))]
        congr 1; ext x; simp only [mem_image, mem_univ, true_and]
        refine exists_congr fun a ↦ ?_
        have hj_mul : (r - 1) * j.1 = (r - 1) * t := congrArg ((r - 1) * ·) hj_eq
        exact ⟨fun h ↦ by convert h using 2; exact Fin.ext (by dsimp; omega),
          fun h ↦ by convert h using 2; exact Fin.ext (by dsimp; omega)⟩
  · rintro ⟨j, rfl⟩
    by_cases hjt : j.1 < t
    · refine Or.inr ⟨⟨j.1, by change j.1 < q; rcases hqt with h | h <;> omega⟩, ?_⟩
      dsimp only [stepBaseSlice]; rw [dite_eq_left_of_eq_true (eq_true hjt)]
    · have hj_eq : j = ⟨t, by omega⟩ := Fin.ext (by dsimp; have := j.2; omega)
      rw [hj_eq]; exact Or.inl htail_eq.symm

private lemma card_stepBaseSlice {V : Type*} [DecidableEq V] {r ℓ : ℕ} (hℓ : r ≤ ℓ)
    {u : Fin ℓ → V} (hu : Function.Injective u) (j : Fin ((ℓ - 1) / (r - 1) + 1)) :
    #(stepBaseSlice hℓ u j) = r - 1 := by
  unfold stepBaseSlice; split_ifs with hj <;>
    rw [card_image_of_injective _ (fun a b hab ↦ Fin.ext (by
      have := Fin.ext_iff.mp (hu hab); dsimp at this; omega)), card_univ, Fintype.card_fin]

private lemma stepBaseSlice_mem_shadow {V : Type*} [DecidableEq V] {r ℓ : ℕ}
    {H : UniformHypergraph r V} (hr : 2 ≤ r) (hℓ : r ≤ ℓ) {u : Fin ℓ → V}
    (hu : Function.Injective u) (hsub : quasiSunflowerEdges r u ⊆ H.edges)
    (j : Fin ((ℓ - 1) / (r - 1) + 1)) :
    stepBaseSlice hℓ u j ∈ H.shadow := by
  rw [mem_shadow_iff (by omega)]; refine ⟨card_stepBaseSlice hℓ hu j, ?_⟩
  unfold stepBaseSlice; split_ifs with hj
  · exact ⟨insert (u ⟨ℓ - 1, by omega⟩) (univ.image fun a : Fin (r - 1) ↦
        u ⟨(r - 1) * j.1 + a.1, quasiSunflower_petal_idx_lt hj a.2⟩),
      hsub ((mem_quasiSunflowerEdges_iff hr hℓ).mpr (Or.inr ⟨⟨j.1, hj⟩, rfl⟩)), subset_insert _ _⟩
  · refine ⟨univ.image fun b : Fin r ↦ u ⟨ℓ - r + b.1, by omega⟩,
      hsub ((mem_quasiSunflowerEdges_iff hr hℓ).mpr (Or.inl rfl)), fun x hx ↦ ?_⟩
    rcases mem_image.mp hx with ⟨a, _, rfl⟩
    exact mem_image.mpr ⟨⟨a.1 + 1, by omega⟩, mem_univ _, congrArg u (Fin.ext (by dsimp; omega))⟩

private lemma exists_mem_stepBaseSlice {V : Type*} [DecidableEq V] {r ℓ : ℕ} (hr : 2 ≤ r)
    (hℓ : r ≤ ℓ) (u : Fin ℓ → V) (x : Fin ℓ) :
    ∃ j : Fin ((ℓ - 1) / (r - 1) + 1), u x ∈ stepBaseSlice hℓ u j := by
  let d : ℕ := r - 1
  let t : ℕ := (ℓ - 1) / d
  by_cases hlt : x.1 < d * t
  · let j₀ : ℕ := x.1 / d
    let a₀ : ℕ := x.1 % d
    have hdiv : d * j₀ + a₀ = x.1 := Nat.div_add_mod x.1 d
    have ha₀ : a₀ < d := Nat.mod_lt x.1 (by omega)
    have hj₀ : j₀ < t := by
      by_contra hge
      have hmul := Nat.mul_le_mul_left d (Nat.le_of_not_lt hge); omega
    refine ⟨⟨j₀, by change j₀ < t + 1; omega⟩, ?_⟩
    dsimp only [stepBaseSlice]; rw [dite_eq_left_of_eq_true (eq_true hj₀)]
    exact mem_image.mpr ⟨⟨a₀, ha₀⟩, mem_univ _, congrArg u (Fin.ext (by dsimp; omega))⟩
  · have hdiv_t : d * t + (ℓ - 1) % d = ℓ - 1 := Nat.div_add_mod (ℓ - 1) d
    have hmod_t : (ℓ - 1) % d < d := Nat.mod_lt (ℓ - 1) (by omega)
    have hge_sub : ℓ + 1 - r ≤ x.1 := by have := x.2; dsimp [d] at *; omega
    refine ⟨⟨t, by change t < t + 1; omega⟩, ?_⟩
    dsimp only [stepBaseSlice]; rw [dite_eq_right_of_eq_false (eq_false (Nat.lt_irrefl t))]
    exact mem_image.mpr ⟨⟨x.1 - (ℓ + 1 - r), by have := x.2; omega⟩, mem_univ _,
      congrArg u (Fin.ext (by dsimp; omega))⟩

private lemma injective_of_quasiSunflowerEdges_chain {V : Type*} [DecidableEq V] {r m : ℕ}
    {H : UniformHypergraph r V} (hr : 2 ≤ r) (hrm : r ≤ m) {v : Fin m → V}
    (hchain : ∀ j, r ≤ j → ∀ hjm : j ≤ m,
      quasiSunflowerEdges r (fun i : Fin j ↦ v ⟨i.1, Nat.lt_of_lt_of_le i.2 hjm⟩) ⊆ H.edges) :
    Function.Injective v := by
  induction m, hrm using Nat.le_induction with
  | base =>
    have hsub := hchain r le_rfl le_rfl
    have hself : (fun i : Fin r ↦ v ⟨i.1, i.2⟩) = v := rfl
    rw [hself, base_case_quasiSunflowerEdges hr v] at hsub
    have hcard := H.edge_card _ (hsub (mem_singleton_self _))
    intro a b hab; by_contra hne
    have hsub_er : univ.image v ⊆ (univ.erase a).image v := fun y hy ↦ by
      rcases mem_image.mp hy with ⟨z, _, rfl⟩
      by_cases hza : z = a
      · rw [hza, hab]; exact mem_image.mpr ⟨b, mem_erase.mpr ⟨Ne.symm hne, mem_univ b⟩, rfl⟩
      · exact mem_image.mpr ⟨z, mem_erase.mpr ⟨hza, mem_univ z⟩, rfl⟩
    have hlt_card : #(univ.image v) < r := (card_le_card hsub_er).trans_lt (card_image_le.trans_lt
      (by rw [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]; omega))
    omega
  | succ ℓ hℓ ih =>
    let u : Fin ℓ → V := fun i ↦ v ⟨i.1, by omega⟩
    have hu_inj : Function.Injective u :=
      ih (fun j hj hjℓ ↦ hchain j hj (Nat.le_trans hjℓ (Nat.le_succ ℓ)))
    have hnot_mem : ∀ x : Fin ℓ, v ⟨ℓ, by omega⟩ ≠ u x := fun x hEq ↦ by
      obtain ⟨j, hj⟩ := exists_mem_stepBaseSlice hr hℓ u x
      have hsub := hchain (ℓ + 1) (by omega) le_rfl
      have hself : (fun i : Fin (ℓ + 1) ↦ v ⟨i.1, i.2⟩) = v := rfl
      rw [hself, quasiSunflowerEdges_succ_eq_image_stepBaseSlice hr hℓ v] at hsub
      have hcard_e := H.edge_card _ (hsub (mem_image_of_mem _ (mem_univ j)))
      rw [hEq, insert_eq_of_mem hj, card_stepBaseSlice hℓ hu_inj j] at hcard_e; omega
    intro a b hab
    by_cases ha : a.1 < ℓ <;> by_cases hb : b.1 < ℓ
    · exact Fin.ext (Fin.mk.inj (@hu_inj ⟨a.1, ha⟩ ⟨b.1, hb⟩ hab))
    · have hb_eq : b = ⟨ℓ, by omega⟩ := Fin.ext (by dsimp; have := b.2; omega)
      rw [hb_eq] at hab; exact absurd hab.symm (hnot_mem ⟨a.1, ha⟩)
    · have ha_eq : a = ⟨ℓ, by omega⟩ := Fin.ext (by dsimp; have := a.2; omega)
      rw [ha_eq] at hab; exact absurd hab (hnot_mem ⟨b.1, hb⟩)
    · exact Fin.ext (by have := a.2; have := b.2; omega)

/-- Pairwise vertex coverage for a chain of quasi-sunflower edge sets: if
$\mathcal{S}^r(v_0, \dots, v_{j-1}) \subseteq \mathcal{H}$ for all $r \le j \le m$, then every pair
of entries of $v$ lies in a common hyperedge of $\mathcal{H}$. -/
theorem quasiSunflowerEdges_two_covered {V : Type*} [DecidableEq V] {r m : ℕ}
    {H : UniformHypergraph r V} (hr : 2 ≤ r) (hrm : r ≤ m) {v : Fin m → V}
    (hchain : ∀ j, r ≤ j → ∀ hjm : j ≤ m,
      quasiSunflowerEdges r (fun i : Fin j ↦ v ⟨i.1, Nat.lt_of_lt_of_le i.2 hjm⟩) ⊆ H.edges)
    (a b : Fin m) : ∃ e ∈ H.edges, {v a, v b} ⊆ e := by
  induction m, hrm using Nat.le_induction with
  | base =>
    have hsub := hchain r le_rfl le_rfl
    have hself : (fun i : Fin r ↦ v ⟨i.1, i.2⟩) = v := rfl
    rw [hself, base_case_quasiSunflowerEdges hr v] at hsub
    refine ⟨univ.image v, hsub (mem_singleton_self _), fun x hx ↦ ?_⟩
    rcases mem_insert.mp hx with rfl | hxb
    · exact mem_image_of_mem v (mem_univ a)
    · rw [mem_singleton.mp hxb]; exact mem_image_of_mem v (mem_univ b)
  | succ ℓ hℓ ih =>
    let u : Fin ℓ → V := fun i ↦ v ⟨i.1, by omega⟩
    have hsub_top : quasiSunflowerEdges r v ⊆ H.edges := hchain (ℓ + 1) (by omega) le_rfl
    rw [quasiSunflowerEdges_succ_eq_image_stepBaseSlice hr hℓ v] at hsub_top
    by_cases ha : a.1 < ℓ <;> by_cases hb : b.1 < ℓ
    · obtain ⟨e, he, hab_e⟩ := ih (v := u)
        (fun j hj hjℓ ↦ hchain j hj (Nat.le_trans hjℓ (Nat.le_succ ℓ))) ⟨a.1, ha⟩ ⟨b.1, hb⟩
      have ha_eq : u ⟨a.1, ha⟩ = v a := congrArg v (Fin.ext rfl)
      have hb_eq : u ⟨b.1, hb⟩ = v b := congrArg v (Fin.ext rfl)
      rw [ha_eq, hb_eq] at hab_e
      exact ⟨e, he, hab_e⟩
    · obtain ⟨j, hj⟩ := exists_mem_stepBaseSlice hr hℓ u ⟨a.1, ha⟩
      have hb_eq : b = ⟨ℓ, by omega⟩ := Fin.ext (by dsimp; have := b.2; omega)
      refine ⟨insert (v ⟨ℓ, by omega⟩) (stepBaseSlice hℓ u j),
        hsub_top (mem_image_of_mem _ (mem_univ j)), fun x hx ↦ ?_⟩
      rcases mem_insert.mp hx with rfl | hxb
      · exact mem_insert_of_mem hj
      · rw [mem_singleton.mp hxb, hb_eq]; exact mem_insert_self _ _
    · obtain ⟨j, hj⟩ := exists_mem_stepBaseSlice hr hℓ u ⟨b.1, hb⟩
      have ha_eq : a = ⟨ℓ, by omega⟩ := Fin.ext (by dsimp; have := a.2; omega)
      refine ⟨insert (v ⟨ℓ, by omega⟩) (stepBaseSlice hℓ u j),
        hsub_top (mem_image_of_mem _ (mem_univ j)), fun x hx ↦ ?_⟩
      rcases mem_insert.mp hx with rfl | hxb
      · rw [ha_eq]; exact mem_insert_self _ _
      · rw [mem_singleton.mp hxb]; exact mem_insert_of_mem hj
    · obtain ⟨j, _⟩ := exists_mem_stepBaseSlice hr hℓ u ⟨0, by omega⟩
      have ha_eq : a = ⟨ℓ, by omega⟩ := Fin.ext (by dsimp; have := a.2; omega)
      have hb_eq : b = ⟨ℓ, by omega⟩ := Fin.ext (by dsimp; have := b.2; omega)
      refine ⟨insert (v ⟨ℓ, by omega⟩) (stepBaseSlice hℓ u j),
        hsub_top (mem_image_of_mem _ (mem_univ j)), fun x hx ↦ ?_⟩
      rcases mem_insert.mp hx with rfl | hxb
      · rw [ha_eq]; exact mem_insert_self _ _
      · rw [mem_singleton.mp hxb, hb_eq]; exact mem_insert_self _ _

/-- Under a chain of quasi-sunflower edge sets inside $\mathcal{H}$, every homomorphism
$\varphi : \mathcal{H} \to K_k^r$ takes pairwise distinct values on $v_0, \dots, v_{m-1}$. -/
theorem quasiSunflowerEdges_inj_hom {V : Type*} [DecidableEq V] {r m k : ℕ}
    {H : UniformHypergraph r V} {φ : V → Fin k} (hr : 2 ≤ r) (hrm : r ≤ m) {v : Fin m → V}
    (hchain : ∀ j, r ≤ j → ∀ hjm : j ≤ m,
      quasiSunflowerEdges r (fun i : Fin j ↦ v ⟨i.1, Nat.lt_of_lt_of_le i.2 hjm⟩) ⊆ H.edges)
    (hφ : H.IsHom (complete r (Fin k)) φ) : Function.Injective (φ ∘ v) := by
  have hv_inj : Function.Injective v := injective_of_quasiSunflowerEdges_chain hr hrm hchain
  intro a b hab
  obtain ⟨e, he, hab_e⟩ := quasiSunflowerEdges_two_covered hr hrm hchain a b
  exact hv_inj (hφ.injOn he (hab_e (mem_insert_self _ _))
    (hab_e (mem_insert_of_mem (mem_singleton_self _))) hab)

/-- Pairwise vertex coverage for a chain of `quasiSunflower` hypergraphs inside $\mathcal{H}$: if
$\mathcal{S}^r(v_0, \dots, v_{j-1}) \subseteq \mathcal{H}$ for every $r \le j \le m$, then every
pair of vertices in $(v_0, \dots, v_{m-1})$ is contained in some hyperedge of $\mathcal{H}$. -/
theorem quasiSunflower_two_covered {V : Type*} [DecidableEq V] {r m : ℕ}
    {H : UniformHypergraph r V} (hr : 2 ≤ r) (hrm : r ≤ m) (v : Fin m ↪ V)
    (hchain : ∀ j (hj : r ≤ j) (hjm : j ≤ m),
      (quasiSunflower hr hj ((Fin.castLEEmb hjm).trans v)).edges ⊆ H.edges)
    (a b : Fin m) : ∃ e ∈ H.edges, {v a, v b} ⊆ e :=
  quasiSunflowerEdges_two_covered hr hrm (fun j hj hjm ↦ hchain j hj hjm) a b

/-- Every homomorphism $\varphi : \mathcal{H} \to K_k^r$ assigns pairwise distinct colors to the
vertices of any quasi-sunflower chain inside $\mathcal{H}$. -/
theorem quasiSunflower_inj_hom {V : Type*} [DecidableEq V] {r m k : ℕ}
    {H : UniformHypergraph r V} {φ : V → Fin k} (hr : 2 ≤ r) (hrm : r ≤ m) (v : Fin m ↪ V)
    (hchain : ∀ j (hj : r ≤ j) (hjm : j ≤ m),
      (quasiSunflower hr hj ((Fin.castLEEmb hjm).trans v)).edges ⊆ H.edges)
    (hφ : H.IsHom (complete r (Fin k)) φ) : Function.Injective (φ ∘ v) :=
  quasiSunflowerEdges_inj_hom hr hrm (fun j hj hjm ↦ hchain j hj hjm) hφ

end BaseSlicesAndCoverage

/-! ### 3. Double-counting intersection of shadow codegree neighborhoods and chain existence -/

section FindQuasiSunflower

private lemma inter_neighborhood_card_gt {r k m : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {H : UniformHypergraph r V} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hm_pos : 1 ≤ m) (hm_le : m ≤ (k - 1) / (r - 1))
    (hdeg : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) <
      (H.minPosCodegree : ℝ))
    (E : Fin m → Finset V) (hE : ∀ j : Fin m, E j ∈ H.shadow) :
    ((3 * (((k - 1) % (r - 1) : ℕ) : ℝ) + 1) / (3 * (k : ℝ) - 2)) * (Fintype.card V : ℝ) <
      (#(univ.filter fun w ↦ ∀ j : Fin m, w ∈ H.neighborhood (E j)) : ℝ) := by
  let U : Finset V := univ.filter fun w ↦ ∀ j : Fin m, w ∈ H.neighborhood (E j)
  have hsum_lower : m * H.minPosCodegree ≤ ∑ j : Fin m, #(H.neighborhood (E j)) := by
    calc m * H.minPosCodegree = ∑ _j : Fin m, H.minPosCodegree := by
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ j : Fin m, #(H.neighborhood (E j)) :=
          sum_le_sum fun j _ ↦ minPosCodegree_le_card_neighborhood (by omega) (hE j)
  have hsum_swap : (∑ j : Fin m, #(H.neighborhood (E j))) =
      ∑ w : V, #(univ.filter fun j : Fin m ↦ w ∈ H.neighborhood (E j)) := by
    have hlhs : ∀ j : Fin m, #(H.neighborhood (E j)) =
        ∑ w : V, if w ∈ H.neighborhood (E j) then 1 else 0 := fun j ↦ by
      rw [← card_filter, filter_mem_eq_inter, univ_inter]
    have hrhs : ∀ w : V, #(univ.filter fun j : Fin m ↦ w ∈ H.neighborhood (E j)) =
        ∑ j : Fin m, if w ∈ H.neighborhood (E j) then 1 else 0 := fun w ↦ by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    simp_rw [hlhs, hrhs]; exact sum_comm
  have hsum_upper : (∑ w : V, #(univ.filter fun j : Fin m ↦ w ∈ H.neighborhood (E j))) ≤
      (m - 1) * Fintype.card V + #U := by
    conv_lhs => rw [(union_compl U).symm, sum_union disjoint_compl_right]
    have hU_le : (∑ w ∈ U, #(univ.filter fun j : Fin m ↦ w ∈ H.neighborhood (E j))) ≤
        #U * m := (sum_le_sum fun _ _ ↦ (card_le_univ _).trans_eq (Fintype.card_fin m)).trans_eq
      (by rw [sum_const, smul_eq_mul])
    have hUc_le : (∑ w ∈ Uᶜ, #(univ.filter fun j : Fin m ↦ w ∈ H.neighborhood (E j))) ≤
        #(Uᶜ) * (m - 1) := (sum_le_sum fun w hw ↦ by
      have hnot : ¬ (∀ j : Fin m, w ∈ H.neighborhood (E j)) := by
        simpa [U] using mem_compl.mp hw
      push Not at hnot; obtain ⟨j₀, hj₀⟩ := hnot
      refine (card_le_card (t := univ.erase j₀) fun j hj ↦ ?_).trans_eq
        (by rw [card_erase_of_mem (mem_univ j₀), card_univ, Fintype.card_fin])
      exact mem_erase.mpr ⟨fun hEq ↦ hj₀ (hEq ▸ (mem_filter.mp hj).2), mem_univ j⟩).trans_eq
      (by rw [sum_const, smul_eq_mul])
    have hcomb : #U * m + #(Uᶜ) * (m - 1) = (m - 1) * Fintype.card V + #U := by
      have hm_eq : m = (m - 1) + 1 := by omega
      calc #U * m + #(Uᶜ) * (m - 1) = #U * ((m - 1) + 1) + #(Uᶜ) * (m - 1) := by rw [← hm_eq]
        _ = (m - 1) * (#U + #(Uᶜ)) + #U := by ring
        _ = (m - 1) * Fintype.card V + #U := by rw [card_add_card_compl]
    exact (Nat.add_le_add hU_le hUc_le).trans_eq hcomb
  have hreal_ineq : (m : ℝ) * (H.minPosCodegree : ℝ) ≤
      ((m - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) + (#U : ℝ) := by
    exact_mod_cast (hsum_lower.trans_eq hsum_swap).trans hsum_upper
  rw [Nat.cast_sub hm_pos, Nat.cast_one] at hreal_ineq
  let q : ℕ := (k - 1) / (r - 1)
  let s : ℕ := (k - 1) % (r - 1)
  have hdiv : (r - 1) * q + s = k - 1 := Nat.div_add_mod (k - 1) (r - 1)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hden_pos : (0 : ℝ) < 3 * (k : ℝ) - 2 := by linarith
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdeg_mul := mul_lt_mul_of_pos_left hdeg (Nat.cast_pos.mpr hm_pos)
  have hm_le_q : (m : ℝ) - 1 ≤ (q : ℝ) - 1 := by
    have hmq : (m : ℝ) ≤ (q : ℝ) := by exact_mod_cast hm_le
    linarith
  have hr_sub : (0 : ℝ) ≤ 3 * ((r : ℝ) - 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) :=
    mul_nonneg (div_nonneg (by linarith) hden_pos.le) hn_pos.le
  have hdiv_real : ((r : ℝ) - 1) * (q : ℝ) + (s : ℝ) = (k : ℝ) - 1 := by
    have hcast : (((r - 1) * q + s : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) := congrArg Nat.cast hdiv
    rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      Nat.cast_one] at hcast
  have halg1 : (m : ℝ) * ((3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ)) -
      ((m : ℝ) - 1) * (Fintype.card V : ℝ) =
      (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) -
        ((m : ℝ) - 1) * (3 * ((r : ℝ) - 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ)) := by
    field_simp [hden_pos.ne']; ring
  have hstep_q := mul_le_mul_of_nonneg_right hm_le_q hr_sub
  have hexp : ((q : ℝ) - 1) * (3 * ((r : ℝ) - 1)) =
      3 * (((r : ℝ) - 1) * (q : ℝ)) - 3 * (r : ℝ) + 3 := by ring
  have hnum : 3 * (k : ℝ) - 3 * r + 1 - ((q : ℝ) - 1) * (3 * ((r : ℝ) - 1)) =
      3 * (s : ℝ) + 1 := by linarith
  have halg2 : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) -
      ((q : ℝ) - 1) * (3 * ((r : ℝ) - 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ)) =
      (3 * (s : ℝ) + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) := by
    calc (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) -
          ((q : ℝ) - 1) * (3 * ((r : ℝ) - 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ))
        = (3 * (k : ℝ) - 3 * r + 1 - ((q : ℝ) - 1) * (3 * ((r : ℝ) - 1))) /
            (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) := by ring
      _ = (3 * (s : ℝ) + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) := by rw [hnum]
  change ((3 * (s : ℝ) + 1) / (3 * (k : ℝ) - 2)) * (Fintype.card V : ℝ) < (#U : ℝ)
  linarith

private lemma card_filter_mem_le_of_isSmallHom {k : ℕ} {V : Type*} [Fintype V]
    {φ : V → Fin k} (hsmall : IsSmallHom k φ) (J : Finset (Fin k)) :
    (#(univ.filter fun w ↦ φ w ∈ J) : ℝ) ≤
      (#J : ℝ) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) := by
  rw [card_filter_mem_eq_sum_card_fiberFinset, Nat.cast_sum]
  exact (sum_le_sum fun j _ ↦ (not_le.mp (isLargeSet_iff.not.mp
    (isSmallHom_iff.mp hsmall j))).le).trans_eq (by rw [sum_const, nsmul_eq_mul])

private lemma r_le_sub_mod {r k : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) :
    r ≤ k - (k - 1) % (r - 1) := by
  let q : ℕ := (k - 1) / (r - 1)
  have hdiv : (r - 1) * q + (k - 1) % (r - 1) = k - 1 := Nat.div_add_mod (k - 1) (r - 1)
  have hq : 1 ≤ q := Nat.div_pos (by omega) (by omega)
  have hmul : r - 1 ≤ (r - 1) * q := by simpa using Nat.mul_le_mul_left (r - 1) hq
  omega

private lemma sub_mod_pos {r k : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) :
    0 < k - (k - 1) % (r - 1) :=
  Nat.lt_of_lt_of_le (by omega) (r_le_sub_mod hr hrk)

/-- Under the large-$k$ positive codegree bound and `IsSmallHom k φ`, for every color subset
$I \subseteq [k]$ of size $s + 1$ ($s = (k - 1) \bmod (r - 1)$), every $i \in I$, and every
$v \in \varphi^{-1}(i)$, there exists an injective $(k - s)$-tuple starting at $v$, avoiding all
colors in $I \setminus \{i\}$, whose prefixes of lengths $r \le \ell \le k - s$ all span
quasi-sunflowers in $\mathcal{H}$. -/
theorem exists_quasiSunflower_chain_of_lt {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hno : HasNoIsolatedVertices H)
    (hdeg : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) <
      (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (hsmall : IsSmallHom k φ)
    {I : Finset (Fin k)} (hI : #I = (k - 1) % (r - 1) + 1)
    {i : Fin k} (hi : i ∈ I) {v : V} (hv : v ∈ fiberFinset φ i) :
    ∃ u : Fin (k - (k - 1) % (r - 1)) ↪ V,
      u ⟨0, by have := Nat.mod_le (k - 1) (r - 1); omega⟩ = v ∧
      (∀ a : Fin (k - (k - 1) % (r - 1)), φ (u a) ∉ I.erase i) ∧
      (∀ ℓ (hℓ : r ≤ ℓ) (hℓ' : ℓ ≤ k - (k - 1) % (r - 1)),
        (quasiSunflower hr hℓ ((Fin.castLEEmb hℓ').trans u)).edges ⊆ H.edges) ∧
      (∀ ϑ : V → Fin k, H.IsHom (complete r (Fin k)) ϑ → Function.Injective (ϑ ∘ u)) := by
  have : Nonempty V := ⟨v⟩
  let s : ℕ := (k - 1) % (r - 1)
  let q : ℕ := (k - 1) / (r - 1)
  have hr_ks : r ≤ k - s := r_le_sub_mod hr hrk
  have hstep : ∀ ℓ (hℓ : r ≤ ℓ), ℓ ≤ k - s →
      ∃ u : Fin ℓ ↪ V,
        u ⟨0, by omega⟩ = v ∧
        (∀ a : Fin ℓ, φ (u a) ∉ I.erase i) ∧
        (∀ j (hj : r ≤ j) (hj' : j ≤ ℓ),
          (quasiSunflower hr hj ((Fin.castLEEmb hj').trans u)).edges ⊆ H.edges) := by
    intro ℓ hℓ
    induction ℓ, hℓ using Nat.le_induction with
    | base =>
      intro _
      have hcard_er : #(I.erase i) = s := by rw [card_erase_of_mem hi, hI]; omega
      have hcard_compl : #((I.erase i)ᶜ) = k - s := by
        rw [card_compl, Fintype.card_fin, hcard_er]
      have hi_compl : ({i} : Finset (Fin k)) ⊆ (I.erase i)ᶜ :=
        singleton_subset_iff.mpr (mem_compl.mpr (notMem_erase i I))
      obtain ⟨T, hT_sub, hiT, hT_card⟩ := exists_superset_subset_card_eq (m := r) hi_compl
        (by rw [card_singleton]; omega) (by rw [hcard_compl]; exact hr_ks)
      have hJ : largeColors k φ = ∅ := isSmallHom_iff_largeColors_eq_empty.mp hsmall
      obtain ⟨e, he, hv_e, he_img⟩ := prelim_B_eq_target_of_lt hr hrk hno hdeg hφ hT_card
        (by rw [hJ]; exact empty_subset T)
        ((mem_fiberFinset_iff.mp hv).symm ▸ singleton_subset_iff.mp hiT)
      have hcard_er_e : Fintype.card {x // x ∈ e.erase v} = r - 1 := by
        rw [Fintype.card_coe, card_erase_of_mem hv_e, H.edge_card e he]
      let σ : Fin (r - 1) ≃ {x // x ∈ e.erase v} := (Fintype.equivFinOfCardEq hcard_er_e).symm
      let f : Fin r → V := fun a ↦
        if ha : a.1 = 0 then v else (σ ⟨a.1 - 1, by have := a.2; omega⟩).1
      have hf_inj : Function.Injective f := fun a b hab ↦ by
        dsimp [f] at hab; split_ifs at hab with ha hb hb
        · exact Fin.ext (by omega)
        · exact absurd hab.symm (mem_erase.mp (σ ⟨b.1 - 1, by have := b.2; omega⟩).2).1
        · exact absurd hab (mem_erase.mp (σ ⟨a.1 - 1, by have := a.2; omega⟩).2).1
        · have hval := Fin.ext_iff.mp (σ.injective (Subtype.ext hab))
          dsimp at hval; exact Fin.ext (by omega)
      let u₀ : Fin r ↪ V := ⟨f, hf_inj⟩
      have hu₀_mem : ∀ a : Fin r, u₀ a ∈ e := fun a ↦ by
        change f a ∈ e; dsimp [f]; split_ifs with ha
        · exact hv_e
        · exact (mem_erase.mp (σ ⟨a.1 - 1, by have := a.2; omega⟩).2).2
      have hu₀_img : univ.image u₀ = e := eq_of_subset_of_card_le
        (fun x hx ↦ by rcases mem_image.mp hx with ⟨a, _, rfl⟩; exact hu₀_mem a)
        (by rw [card_image_of_injective _ u₀.injective, card_univ, Fintype.card_fin,
          H.edge_card e he])
      refine ⟨u₀, by simp [u₀, f], fun a ↦ mem_compl.mp (hT_sub (he_img ▸
        mem_image_of_mem φ (hu₀_mem a))), fun j hj hj' ↦ ?_⟩
      have hjr : j = r := by omega
      subst hjr; rw [edges_quasiSunflower]
      have hcast : (((Fin.castLEEmb hj').trans u₀ : Fin j ↪ V) : Fin j → V) = u₀ := rfl
      rw [hcast, base_case_quasiSunflowerEdges hr, hu₀_img, singleton_subset_iff]
      exact he
    | succ ℓ hℓ ih =>
      intro hℓ_succ
      obtain ⟨u, hu0, hu_avoid, hu_chain⟩ := ih (by omega)
      let t : ℕ := (ℓ - 1) / (r - 1)
      have hdiv_k : (r - 1) * q + s = k - 1 := Nat.div_add_mod (k - 1) (r - 1)
      have hdiv_t : (r - 1) * t + (ℓ - 1) % (r - 1) = ℓ - 1 := Nat.div_add_mod (ℓ - 1) (r - 1)
      have ht_le_q : t + 1 ≤ q := by
        by_contra hgt
        have hmul : (r - 1) * q ≤ (r - 1) * t := Nat.mul_le_mul_left (r - 1) (by omega)
        omega
      have hu_top : quasiSunflowerEdges r u ⊆ H.edges := by simpa using hu_chain ℓ hℓ le_rfl
      let E : Fin (t + 1) → Finset V := stepBaseSlice hℓ u
      have hE_sh : ∀ j : Fin (t + 1), E j ∈ H.shadow :=
        stepBaseSlice_mem_shadow hr hℓ u.injective hu_top
      let U : Finset V := univ.filter fun w ↦ ∀ j : Fin (t + 1), w ∈ H.neighborhood (E j)
      have hU_gt : ((3 * (s : ℝ) + 1) / (3 * (k : ℝ) - 2)) * (Fintype.card V : ℝ) < (#U : ℝ) :=
        inter_neighborhood_card_gt hr hrk (Nat.succ_pos t) ht_le_q hdeg E hE_sh
      let B : Finset V := univ.filter fun w ↦ φ w ∈ I.erase i
      have hcard_er : #(I.erase i) = s := by rw [card_erase_of_mem hi, hI]; omega
      have hB_le : (#B : ℝ) ≤ (s : ℝ) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) := by
        simpa [B, hcard_er] using card_filter_mem_le_of_isSmallHom hsmall (I.erase i)
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have hden_pos : (0 : ℝ) < 3 * (k : ℝ) - 2 := by linarith
      have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hB_lt_U : #B < #U := by
        have hstrict : (s : ℝ) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) <
            ((3 * (s : ℝ) + 1) / (3 * (k : ℝ) - 2)) * (Fintype.card V : ℝ) := by
          have heq : (s : ℝ) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) =
              (3 * (s : ℝ) / (3 * (k : ℝ) - 2)) * (Fintype.card V : ℝ) := by ring
          rw [heq]
          exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by linarith) hden_pos) hn_pos
        exact_mod_cast hB_le.trans_lt (hstrict.trans hU_gt)
      obtain ⟨w, hwU, hw_not_B⟩ := not_subset.mp fun hsub ↦ (not_le.mpr hB_lt_U) (card_le_card hsub)
      have hw_nbhd : ∀ j : Fin (t + 1), w ∈ H.neighborhood (E j) := (mem_filter.mp hwU).2
      have hw_avoid : φ w ∉ I.erase i := fun hmem ↦ hw_not_B (mem_filter.mpr ⟨mem_univ w, hmem⟩)
      have hw_ne : ∀ x : Fin ℓ, w ≠ u x := fun x hEq ↦ by
        obtain ⟨j, hj⟩ := exists_mem_stepBaseSlice hr hℓ u x
        exact H.notMem_neighborhood_self (hEq ▸ hj) (hw_nbhd j)
      let f' : Fin (ℓ + 1) → V := fun a ↦ if ha : a.1 < ℓ then u ⟨a.1, ha⟩ else w
      have hf'_inj : Function.Injective f' := fun a b hab ↦ by
        dsimp [f'] at hab; split_ifs at hab with ha hb hb
        · exact Fin.ext (Fin.mk.inj (u.injective hab))
        · exact absurd hab.symm (hw_ne ⟨a.1, ha⟩)
        · exact absurd hab (hw_ne ⟨b.1, hb⟩)
        · exact Fin.ext (by have := a.2; have := b.2; omega)
      let u' : Fin (ℓ + 1) ↪ V := ⟨f', hf'_inj⟩
      refine ⟨u', by change f' ⟨0, by omega⟩ = v; simp [f', show 0 < ℓ by omega, hu0],
        fun a ↦ ?_, fun j hj hj' ↦ ?_⟩
      · change φ (f' a) ∉ I.erase i; dsimp [f']
        split_ifs with ha
        · exact hu_avoid ⟨a.1, ha⟩
        · exact hw_avoid
      · by_cases hjℓ : j ≤ ℓ
        · have hpre : ((Fin.castLEEmb hj').trans u') = ((Fin.castLEEmb hjℓ).trans u) := by
            ext a; change f' ⟨a.1, _⟩ = u ⟨a.1, _⟩; simp [f', Nat.lt_of_lt_of_le a.2 hjℓ]
          rw [hpre]; exact hu_chain j hj hjℓ
        · have hj_eq : j = ℓ + 1 := by omega
          subst hj_eq; rw [edges_quasiSunflower]
          have hself : (((Fin.castLEEmb hj').trans u' : Fin (ℓ + 1) ↪ V) :
              Fin (ℓ + 1) → V) = f' := rfl
          have hpre_u : (fun a : Fin ℓ ↦ f' ⟨a.1, by omega⟩) = u := by ext a; simp [f', a.2]
          have hlast_w : f' ⟨ℓ, by omega⟩ = w := by simp [f']
          rw [hself, quasiSunflowerEdges_succ_eq_image_stepBaseSlice hr hℓ f', hpre_u, hlast_w]
          intro e he; rcases mem_image.mp he with ⟨idx, _, rfl⟩
          exact (mem_neighborhood_iff_insert_edges (by omega)
            (card_stepBaseSlice hℓ u.injective idx)).mp (hw_nbhd idx)
  obtain ⟨u, hu0, hu_avoid, hu_chain⟩ := hstep (k - s) hr_ks le_rfl
  exact ⟨u, hu0, hu_avoid, hu_chain, fun ϑ hϑ ↦ quasiSunflower_inj_hom hr hr_ks u hu_chain hϑ⟩

/-- Standing-assumption wrapper for `exists_quasiSunflower_chain_of_lt` under
`mainCodegreeThresholdVal k r * n < H.minPosCodegree`. -/
theorem exists_quasiSunflower_chain {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hno : HasNoIsolatedVertices H)
    (hdeg : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (hsmall : IsSmallHom k φ)
    {I : Finset (Fin k)} (hI : #I = (k - 1) % (r - 1) + 1)
    {i : Fin k} (hi : i ∈ I) {v : V} (hv : v ∈ fiberFinset φ i) :
    ∃ u : Fin (k - (k - 1) % (r - 1)) ↪ V,
      u ⟨0, by have := Nat.mod_le (k - 1) (r - 1); omega⟩ = v ∧
      (∀ a : Fin (k - (k - 1) % (r - 1)), φ (u a) ∉ I.erase i) ∧
      (∀ ℓ (hℓ : r ≤ ℓ) (hℓ' : ℓ ≤ k - (k - 1) % (r - 1)),
        (quasiSunflower hr hℓ ((Fin.castLEEmb hℓ').trans u)).edges ⊆ H.edges) ∧
      (∀ ϑ : V → Fin k, H.IsHom (complete r (Fin k)) ϑ → Function.Injective (ϑ ∘ u)) :=
  exists_quasiSunflower_chain_of_lt hr hrk hno
    (right_mul_lt_of_mainCodegreeThresholdVal_mul_lt hdeg) hφ hsmall hI hi hv

end FindQuasiSunflower

/-! ### 4. Shifted shadow slices and the color-class intersection lower bound -/

section QuasiSunflowerM

private lemma shifted_idx_lt {r k j a : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hj : j < (k - 1) / (r - 1) - 1) (ha : a < r - 1) :
    (r - 1) * (j + 1) + a < k - (k - 1) % (r - 1) := by
  have hdiv := Nat.div_add_mod (k - 1) (r - 1)
  have hle := Nat.mul_le_mul_left (r - 1) (show j + 2 ≤ (k - 1) / (r - 1) by omega)
  have hmul : (r - 1) * (j + 2) = (r - 1) * (j + 1) + (r - 1) := by ring
  omega

private lemma shifted_small_idx_lt {r k a : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) (ha : a < r - 2) :
    1 + a < k - (k - 1) % (r - 1) - 1 := by have := r_le_sub_mod hr hrk; omega

/-- The $q$ shifted $(r - 1)$-slices ($q = \lfloor (k - 1) / (r - 1) \rfloor$) covering
$\{u_1, \dots, u_{k - s - 1}\}$ inside $\mathcal{S}^r(u_0, \dots, u_{k - s - 1})$. -/
private def shiftedBaseSlice {V : Type*} [DecidableEq V] {r k : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    (u : Fin (k - (k - 1) % (r - 1)) ↪ V) (j : Fin ((k - 1) / (r - 1))) : Finset V :=
  if hj : j.1 < (k - 1) / (r - 1) - 1 then
    univ.image fun a : Fin (r - 1) ↦ u ⟨(r - 1) * (j.1 + 1) + a.1, shifted_idx_lt hr hrk hj a.2⟩
  else
    insert (u ⟨k - (k - 1) % (r - 1) - 1, Nat.sub_lt (sub_mod_pos hr hrk) Nat.one_pos⟩)
      (univ.image fun a : Fin (r - 2) ↦
        u ⟨1 + a.1, (shifted_small_idx_lt hr hrk a.2).trans (Nat.sub_lt (sub_mod_pos hr hrk)
          Nat.one_pos)⟩)

private lemma card_shiftedBaseSlice {V : Type*} [DecidableEq V] {r k : ℕ} (hr : 2 ≤ r)
    (hrk : r ≤ k) (u : Fin (k - (k - 1) % (r - 1)) ↪ V) (j : Fin ((k - 1) / (r - 1))) :
    #(shiftedBaseSlice hr hrk u j) = r - 1 := by
  unfold shiftedBaseSlice; split_ifs with hj
  · rw [card_image_of_injective _ (fun a b hab ↦ Fin.ext (by
      have := Fin.ext_iff.mp (u.injective hab); dsimp at this; omega)), card_univ, Fintype.card_fin]
  · have hnot : u ⟨k - (k - 1) % (r - 1) - 1, Nat.sub_lt (sub_mod_pos hr hrk) Nat.one_pos⟩ ∉
        univ.image (fun a : Fin (r - 2) ↦ u ⟨1 + a.1, (shifted_small_idx_lt hr hrk a.2).trans
          (Nat.sub_lt (sub_mod_pos hr hrk) Nat.one_pos)⟩) := fun hmem ↦ by
      rcases mem_image.mp hmem with ⟨a, _, haEq⟩
      have hidx := Fin.ext_iff.mp (u.injective haEq); dsimp at hidx
      have := shifted_small_idx_lt hr hrk a.2; omega
    rw [card_insert_of_notMem hnot, card_image_of_injective _ (fun a b hab ↦ Fin.ext (by
      have := Fin.ext_iff.mp (u.injective hab); dsimp at this; omega)), card_univ, Fintype.card_fin]
    omega

private lemma shiftedBaseSlice_mem_shadow {V : Type*} [DecidableEq V] {r k : ℕ}
    {H : UniformHypergraph r V} (hr : 2 ≤ r) (hrk : r ≤ k) (u : Fin (k - (k - 1) % (r - 1)) ↪ V)
    (hsub : quasiSunflowerEdges r u ⊆ H.edges) (j : Fin ((k - 1) / (r - 1))) :
    shiftedBaseSlice hr hrk u j ∈ H.shadow := by
  let m : ℕ := k - (k - 1) % (r - 1); let q : ℕ := (k - 1) / (r - 1)
  have hrm : r ≤ m := r_le_sub_mod hr hrk
  have hdiv : (r - 1) * q + (k - 1) % (r - 1) = k - 1 := Nat.div_add_mod (k - 1) (r - 1)
  have hmq : (m - 1) / (r - 1) = q := by rw [show m - 1 = (r - 1) * q by omega,
    Nat.mul_div_right q (by omega)]
  rw [mem_shadow_iff (by omega)]; refine ⟨card_shiftedBaseSlice hr hrk u j, ?_⟩
  unfold shiftedBaseSlice; split_ifs with hj
  · have hp_lt : j.1 + 1 < (m - 1) / (r - 1) := by rw [hmq]; omega
    exact ⟨insert (u ⟨m - 1, by omega⟩) (univ.image fun a : Fin (r - 1) ↦
        u ⟨(r - 1) * (j.1 + 1) + a.1, shifted_idx_lt hr hrk hj a.2⟩),
      hsub ((mem_quasiSunflowerEdges_iff hr hrm).mpr (Or.inr ⟨⟨j.1 + 1, hp_lt⟩, rfl⟩)),
      subset_insert _ _⟩
  · have h0_lt : 0 < (m - 1) / (r - 1) := by rw [hmq]; exact Nat.zero_lt_of_lt j.2
    refine ⟨insert (u ⟨m - 1, by omega⟩) (univ.image fun a : Fin (r - 1) ↦
        u ⟨(r - 1) * 0 + a.1, quasiSunflower_petal_idx_lt h0_lt a.2⟩),
      hsub ((mem_quasiSunflowerEdges_iff hr hrm).mpr (Or.inr ⟨⟨0, h0_lt⟩, rfl⟩)), fun x hx ↦ ?_⟩
    rcases mem_insert.mp hx with rfl | hx_img
    · exact mem_insert_self _ _
    · rcases mem_image.mp hx_img with ⟨a, _, rfl⟩
      exact mem_insert_of_mem (mem_image.mpr ⟨⟨1 + a.1, by have := a.2; omega⟩, mem_univ _,
        congrArg u (Fin.ext (by simp))⟩)

private lemma exists_mem_shiftedBaseSlice {V : Type*} [DecidableEq V] {r k : ℕ} (hr : 2 ≤ r)
    (hrk : r ≤ k) (u : Fin (k - (k - 1) % (r - 1)) ↪ V)
    {x : Fin (k - (k - 1) % (r - 1))} (hx0 : x ≠ ⟨0, sub_mod_pos hr hrk⟩) :
    ∃ j : Fin ((k - 1) / (r - 1)), u x ∈ shiftedBaseSlice hr hrk u j := by
  let s : ℕ := (k - 1) % (r - 1); let q : ℕ := (k - 1) / (r - 1); let d : ℕ := r - 1
  have hdiv : d * q + s = k - 1 := Nat.div_add_mod (k - 1) d
  have hq_pos : 1 ≤ q := Nat.div_pos (by omega) (by omega)
  have hx_pos : 1 ≤ x.1 := by by_contra h0; exact hx0 (Fin.ext (by dsimp; omega))
  by_cases hlast : x.1 = k - s - 1
  · refine ⟨⟨q - 1, by change q - 1 < q; omega⟩, ?_⟩
    dsimp only [shiftedBaseSlice]; rw [dite_eq_right_of_eq_false (eq_false (Nat.lt_irrefl (q - 1)))]
    have hx_eq : x = ⟨k - (k - 1) % (r - 1) - 1,
        Nat.sub_lt (sub_mod_pos hr hrk) Nat.one_pos⟩ := Fin.ext hlast
    rw [hx_eq]; exact mem_insert_self _ _
  · have hx_lt : x.1 < d * q := by have hx2 : x.1 < k - s := x.2; omega
    by_cases hx_small : x.1 < d
    · refine ⟨⟨q - 1, by change q - 1 < q; omega⟩, ?_⟩
      dsimp only [shiftedBaseSlice]
      rw [dite_eq_right_of_eq_false (eq_false (Nat.lt_irrefl (q - 1)))]
      exact mem_insert_of_mem (mem_image.mpr ⟨⟨x.1 - 1, by dsimp [d] at hx_small; omega⟩,
        mem_univ _, congrArg u (Fin.ext (by dsimp; omega))⟩)
    · let p : ℕ := x.1 / d; let a₀ : ℕ := x.1 % d
      have hdiv_x : d * p + a₀ = x.1 := Nat.div_add_mod x.1 d
      have ha₀ : a₀ < r - 1 := Nat.mod_lt x.1 (by omega)
      have hp_pos : 1 ≤ p := Nat.div_pos (by omega) (by omega)
      have hp_lt : p < q := by
        by_contra hge; have := Nat.mul_le_mul_left d (Nat.le_of_not_lt hge); omega
      have hj_lt : p - 1 < (k - 1) / (r - 1) - 1 := by change p - 1 < q - 1; omega
      refine ⟨⟨p - 1, by change p - 1 < q; omega⟩, ?_⟩
      dsimp only [shiftedBaseSlice]; rw [dite_eq_left_of_eq_true (eq_true hj_lt)]
      refine mem_image.mpr ⟨⟨a₀, ha₀⟩, mem_univ _, congrArg u (Fin.ext ?_)⟩
      dsimp; rw [Nat.sub_add_cancel hp_pos]; exact hdiv_x

private lemma exists_shifted_inter_witness {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hno : HasNoIsolatedVertices H)
    (hdeg : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) <
      (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (hφ_small : IsSmallHom k φ)
    (hϑ : H.IsHom (complete r (Fin k)) ϑ) {I : Finset (Fin k)}
    (hI : #I = (k - 1) % (r - 1) + 1) {v : V} (hv : φ v ∈ I) :
    ∃ (M : Finset V) (T : Finset (Fin k)),
      M ⊆ univ.filter (fun w ↦ φ w ∈ I) ∧
      ((3 * (((k - 1) % (r - 1) : ℕ) : ℝ) + 1) / (3 * (k : ℝ) - 2)) * (Fintype.card V : ℝ) <
        (#M : ℝ) ∧ #T = k - (k - 1) % (r - 1) - 1 ∧ ϑ v ∉ T ∧ M.image ϑ ⊆ Tᶜ := by
  have : Nonempty V := ⟨v⟩
  let s : ℕ := (k - 1) % (r - 1); let q : ℕ := (k - 1) / (r - 1)
  have hq_pos : 1 ≤ q := Nat.div_pos (by omega) (by omega)
  obtain ⟨u, hu0, hu_avoid, hu_chain, hu_inj_all⟩ := exists_quasiSunflower_chain_of_lt hr hrk
    hno hdeg hφ hφ_small hI hv (mem_fiberFinset_iff.mpr rfl)
  have hr_ks : r ≤ k - (k - 1) % (r - 1) := r_le_sub_mod hr hrk
  have hu_top : quasiSunflowerEdges r u ⊆ H.edges := by
    simpa using hu_chain (k - (k - 1) % (r - 1)) hr_ks le_rfl
  let E' : Fin q → Finset V := shiftedBaseSlice hr hrk u
  let M : Finset V := univ.filter fun w ↦ ∀ j : Fin q, w ∈ H.neighborhood (E' j)
  have hM_gt : ((3 * (s : ℝ) + 1) / (3 * (k : ℝ) - 2)) * (Fintype.card V : ℝ) < (#M : ℝ) :=
    inter_neighborhood_card_gt hr hrk hq_pos le_rfl hdeg E'
      (shiftedBaseSlice_mem_shadow hr hrk u hu_top)
  have hM_avoid : ∀ {ψ : V → Fin k}, H.IsHom (complete r (Fin k)) ψ →
      ∀ w ∈ M, ∀ x : Fin (k - (k - 1) % (r - 1)),
        x ≠ ⟨0, sub_mod_pos hr hrk⟩ → ψ w ≠ ψ (u x) := fun hψ w hw x hx0 hEq ↦ by
    obtain ⟨j, hj⟩ := exists_mem_shiftedBaseSlice hr hrk u hx0
    have hw_nbhd : w ∈ H.neighborhood (E' j) := (mem_filter.mp hw).2 j
    have hwe : insert w (E' j) ∈ H.edges := (mem_neighborhood_iff_insert_edges (by omega)
      (card_shiftedBaseSlice hr hrk u j)).mp hw_nbhd
    exact H.notMem_neighborhood_self
      ((hψ.injOn hwe (mem_insert_self w _) (mem_insert_of_mem hj) hEq) ▸ hj) hw_nbhd
  let idxTail : Finset (Fin (k - (k - 1) % (r - 1))) := univ.erase ⟨0, sub_mod_pos hr hrk⟩
  have hcard_idxTail : #idxTail = k - (k - 1) % (r - 1) - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  let Tφ : Finset (Fin k) := idxTail.image (φ ∘ u)
  have hcard_Tφ : #Tφ = k - (k - 1) % (r - 1) - 1 := by
    rw [card_image_of_injective _ (hu_inj_all φ hφ), hcard_idxTail]
  have hTφ_eq : Tφ = Iᶜ := eq_of_subset_of_card_le
    (fun c hc ↦ by
      rcases mem_image.mp hc with ⟨x, hx, rfl⟩
      refine mem_compl.mpr fun hmemI ↦ ?_
      by_cases hEq : φ (u x) = φ v
      · exact (mem_erase.mp hx).1 (hu_inj_all φ hφ (by simpa [Function.comp, hu0] using hEq))
      · exact hu_avoid x (mem_erase.mpr ⟨hEq, hmemI⟩))
    (by rw [card_compl, Fintype.card_fin, hI, hcard_Tφ]; omega)
  have hM_sub_VI : M ⊆ univ.filter (fun w ↦ φ w ∈ I) := fun w hw ↦ mem_filter.mpr ⟨mem_univ w, by
    by_contra hw_not_I
    rcases mem_image.mp (hTφ_eq.symm ▸ mem_compl.mpr hw_not_I) with ⟨x, hx, hxEq⟩
    exact hM_avoid hφ w hw x (mem_erase.mp hx).1 hxEq.symm⟩
  let Tϑ : Finset (Fin k) := idxTail.image (ϑ ∘ u)
  have hcard_Tϑ : #Tϑ = k - (k - 1) % (r - 1) - 1 := by
    rw [card_image_of_injective _ (hu_inj_all ϑ hϑ), hcard_idxTail]
  have hϑv_not : ϑ v ∉ Tϑ := fun hmem ↦ by
    rcases mem_image.mp hmem with ⟨x, hx, hxEq⟩
    exact (mem_erase.mp hx).1 (hu_inj_all ϑ hϑ (by simpa [Function.comp, hu0] using hxEq))
  have hM_img_ϑ : M.image ϑ ⊆ Tϑᶜ := fun c hc ↦ by
    rcases mem_image.mp hc with ⟨w, hw, rfl⟩
    refine mem_compl.mpr fun hmem ↦ ?_
    rcases mem_image.mp hmem with ⟨x, hx, hxEq⟩
    exact hM_avoid hϑ w hw x (mem_erase.mp hx).1 hxEq.symm
  exact ⟨M, Tϑ, hM_sub_VI, hM_gt, hcard_Tϑ, hϑv_not, hM_img_ϑ⟩

/-- Under the large-$k$ positive codegree bound and `IsSmallHom` for both $\varphi$ and
$\vartheta$, for every $(s + 1)$-subset $I \subseteq [k]$ ($s = (k - 1) \bmod (r - 1)$) and every
vertex $v$ with $\varphi(v) \in I$, the intersection $[v]_\vartheta \cap \varphi^{-1}(I)$ strictly
exceeds $\frac{n}{3k - 2}$. -/
theorem card_colorClass_inter_gt_of_lt {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hno : HasNoIsolatedVertices H)
    (hdeg : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) <
      (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (hφ_small : IsSmallHom k φ)
    (hϑ : H.IsHom (complete r (Fin k)) ϑ) (hϑ_small : IsSmallHom k ϑ)
    {I : Finset (Fin k)} (hI : #I = (k - 1) % (r - 1) + 1) {v : V} (hv : φ v ∈ I) :
    (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) <
      (#(colorClass ϑ v ∩ univ.filter (fun w ↦ φ w ∈ I)) : ℝ) := by
  let s : ℕ := (k - 1) % (r - 1)
  have hs_le : s ≤ k - 1 := Nat.mod_le (k - 1) (r - 1)
  obtain ⟨M, T, hM_VI, hM_gt, hT_card, hϑv_not, hM_img⟩ :=
    exists_shifted_inter_witness hr hrk hno hdeg hφ hφ_small hϑ hI hv
  let R : Finset (Fin k) := Tᶜ.erase (ϑ v)
  have hR_card : #R = s := by
    rw [card_erase_of_mem (mem_compl.mpr hϑv_not), card_compl, Fintype.card_fin, hT_card]
    dsimp [s] at hs_le ⊢; omega
  have hM_sub : M ⊆ (colorClass ϑ v ∩ M) ∪ univ.filter (fun w ↦ ϑ w ∈ R) := fun w hw ↦ by
    by_cases hEq : ϑ w = ϑ v
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_colorClass_iff.mpr hEq, hw⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ w,
        mem_erase.mpr ⟨hEq, hM_img (mem_image_of_mem ϑ hw)⟩⟩)
  have hM_le_real : (#M : ℝ) ≤
      (#(colorClass ϑ v ∩ M) : ℝ) + (#(univ.filter fun w ↦ ϑ w ∈ R) : ℝ) := by
    exact_mod_cast (card_le_card hM_sub).trans (card_union_le _ _)
  have hR_le : (#(univ.filter fun w ↦ ϑ w ∈ R) : ℝ) ≤
      (s : ℝ) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) := by
    simpa [hR_card] using card_filter_mem_le_of_isSmallHom hϑ_small R
  have hinter_le : (#(colorClass ϑ v ∩ M) : ℝ) ≤
      (#(colorClass ϑ v ∩ univ.filter (fun w ↦ φ w ∈ I)) : ℝ) := by
    exact_mod_cast card_le_card fun w hw ↦
      mem_inter.mpr ⟨(mem_inter.mp hw).1, hM_VI (mem_inter.mp hw).2⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hden : (3 * (k : ℝ) - 2) ≠ 0 := by linarith
  have halg : ((3 * (s : ℝ) + 1) / (3 * (k : ℝ) - 2)) * (Fintype.card V : ℝ) -
      (s : ℝ) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) =
      (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) := by field_simp [hden]; ring
  dsimp [s] at halg hR_le; linarith

/-- Standing-assumption wrapper for `card_colorClass_inter_gt_of_lt` under
`mainCodegreeThresholdVal k r * n < H.minPosCodegree`. -/
theorem card_colorClass_inter_gt {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hno : HasNoIsolatedVertices H)
    (hdeg : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (hφ_small : IsSmallHom k φ)
    (hϑ : H.IsHom (complete r (Fin k)) ϑ) (hϑ_small : IsSmallHom k ϑ)
    {I : Finset (Fin k)} (hI : #I = (k - 1) % (r - 1) + 1)
    {v : V} (hv : φ v ∈ I) :
    (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) <
      (#(colorClass ϑ v ∩ univ.filter (fun w ↦ φ w ∈ I)) : ℝ) :=
  card_colorClass_inter_gt_of_lt hr hrk hno
    (right_mul_lt_of_mainCodegreeThresholdVal_mul_lt hdeg) hφ hφ_small hϑ hϑ_small hI hv

end QuasiSunflowerM

/-! ### 5. Image cardinality bounds $|\vartheta(\varphi^{-1}(I))| \le r$ and
$|\vartheta(\varphi^{-1}(i))| \le 2$ -/

section FiberImageBounds

/-- Under the large-$k$ positive codegree bound and `IsSmallHom` for both $\varphi$ and
$\vartheta$, $|\vartheta(\varphi^{-1}(I))| \le r$ for every $(s + 1)$-subset $I \subseteq [k]$
($s = (k - 1) \bmod (r - 1)$). -/
theorem card_image_union_le_of_lt {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hno : HasNoIsolatedVertices H)
    (hdeg : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) <
      (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (hφ_small : IsSmallHom k φ)
    (hϑ : H.IsHom (complete r (Fin k)) ϑ) (hϑ_small : IsSmallHom k ϑ)
    {I : Finset (Fin k)} (hI : #I = (k - 1) % (r - 1) + 1) :
    #((univ.filter (fun w ↦ φ w ∈ I)).image ϑ) ≤ r := by
  let s : ℕ := (k - 1) % (r - 1); let V_I : Finset V := univ.filter (fun w ↦ φ w ∈ I)
  have hs_lt : s < r - 1 := Nat.mod_lt (k - 1) (by omega)
  have hs_le_k : s ≤ k - 1 := Nat.mod_le (k - 1) (r - 1)
  by_contra hgt
  have hge : r + 1 ≤ #(V_I.image ϑ) := by dsimp [V_I] at hgt ⊢; omega
  obtain ⟨v, hv_VI⟩ : V_I.Nonempty := nonempty_of_ne_empty fun hEq ↦ by
    have hne_img : (V_I.image ϑ).Nonempty := card_pos.mp (by omega); simp [hEq] at hne_img
  obtain ⟨M, T, hM_VI, hM_gt, hT_card, _, hM_img⟩ :=
    exists_shifted_inter_witness hr hrk hno hdeg hφ hφ_small hϑ hI (mem_filter.mp hv_VI).2
  have hTc_card : #(Tᶜ) = s + 1 := by
    rw [card_compl, Fintype.card_fin, hT_card]; dsimp [s] at hs_le_k ⊢; omega
  have h_sdiff_ge : 2 ≤ #(V_I.image ϑ \ Tᶜ) := by
    have := card_sdiff_add_card_inter (V_I.image ϑ) (Tᶜ)
    have : #(V_I.image ϑ ∩ Tᶜ) ≤ s + 1 := (card_le_card inter_subset_right).trans_eq hTc_card
    omega
  obtain ⟨P, hP_sub, hP_card⟩ := exists_subset_card_eq (s := V_I.image ϑ \ Tᶜ) h_sdiff_ge
  obtain ⟨c₁, c₂, hc_ne, rfl⟩ := card_eq_two.mp hP_card
  have hc₁_mem := hP_sub (mem_insert_self c₁ {c₂})
  have hc₂_mem := hP_sub (mem_insert_of_mem (mem_singleton_self c₂))
  obtain ⟨w₁, hw₁_VI, hw₁_eq⟩ := mem_image.mp (mem_sdiff.mp hc₁_mem).1
  obtain ⟨w₂, hw₂_VI, hw₂_eq⟩ := mem_image.mp (mem_sdiff.mp hc₂_mem).1
  let A₁ : Finset V := colorClass ϑ w₁ ∩ V_I; let A₂ : Finset V := colorClass ϑ w₂ ∩ V_I
  have hdisj₁₂ : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ hc_ne
    ((hw₁_eq.symm.trans (mem_colorClass_iff.mp (mem_inter.mp hz₁).1).symm).trans
      ((mem_colorClass_iff.mp (mem_inter.mp hz₂).1).trans hw₂_eq))
  have hdisj₁M : Disjoint A₁ M := Finset.disjoint_left.mpr fun z hz₁ hzM ↦ (mem_sdiff.mp hc₁_mem).2
    ((mem_colorClass_iff.mp (mem_inter.mp hz₁).1).trans hw₁_eq ▸ hM_img (mem_image_of_mem ϑ hzM))
  have hdisj₂M : Disjoint A₂ M := Finset.disjoint_left.mpr fun z hz₂ hzM ↦ (mem_sdiff.mp hc₂_mem).2
    ((mem_colorClass_iff.mp (mem_inter.mp hz₂).1).trans hw₂_eq ▸ hM_img (mem_image_of_mem ϑ hzM))
  have hcard_sum : #A₁ + #A₂ + #M ≤ #V_I := by
    have hdisj_u : Disjoint (A₁ ∪ A₂) M := disjoint_union_left.mpr ⟨hdisj₁M, hdisj₂M⟩
    calc #A₁ + #A₂ + #M = #(A₁ ∪ A₂) + #M := by rw [card_union_of_disjoint hdisj₁₂]
      _ = #((A₁ ∪ A₂) ∪ M) := (card_union_of_disjoint hdisj_u).symm
      _ ≤ #V_I := card_le_card (union_subset
          (union_subset inter_subset_right inter_subset_right) hM_VI)
  have hsum_real : (#A₁ : ℝ) + (#A₂ : ℝ) + (#M : ℝ) ≤ (#V_I : ℝ) := by exact_mod_cast hcard_sum
  have hA₁_gt := card_colorClass_inter_gt_of_lt hr hrk hno hdeg hφ hφ_small hϑ hϑ_small hI
    (mem_filter.mp hw₁_VI).2
  have hA₂_gt := card_colorClass_inter_gt_of_lt hr hrk hno hdeg hφ hφ_small hϑ hϑ_small hI
    (mem_filter.mp hw₂_VI).2
  have hVI_le : (#V_I : ℝ) ≤ ((s + 1 : ℕ) : ℝ) *
      (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) := by
    simpa [V_I, hI] using card_filter_mem_le_of_isSmallHom hφ_small I
  rw [Nat.cast_add, Nat.cast_one] at hVI_le
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hden : (3 * (k : ℝ) - 2) ≠ 0 := by linarith
  have halg : (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) +
      (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) +
      ((3 * (s : ℝ) + 1) / (3 * (k : ℝ) - 2)) * (Fintype.card V : ℝ) =
      ((s : ℝ) + 1) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) := by field_simp [hden]; ring
  dsimp [A₁, A₂, V_I, s] at hsum_real hVI_le halg ⊢; linarith

/-- Standing-assumption wrapper for `card_image_union_le_of_lt` under
`mainCodegreeThresholdVal k r * n < H.minPosCodegree`. -/
theorem card_image_union_le {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hno : HasNoIsolatedVertices H)
    (hdeg : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (hφ_small : IsSmallHom k φ)
    (hϑ : H.IsHom (complete r (Fin k)) ϑ) (hϑ_small : IsSmallHom k ϑ)
    {I : Finset (Fin k)} (hI : #I = (k - 1) % (r - 1) + 1) :
    #((univ.filter (fun w ↦ φ w ∈ I)).image ϑ) ≤ r :=
  card_image_union_le_of_lt hr hrk hno
    (right_mul_lt_of_mainCodegreeThresholdVal_mul_lt hdeg) hφ hφ_small hϑ hϑ_small hI

/-- Under the large-$k$ positive codegree bound and `IsSmallHom` for both $\varphi$ and
$\vartheta$, $|\vartheta(\varphi^{-1}(i))| \le r$ for every color $i \in [k]$. -/
theorem card_image_fiber_le_r_of_lt {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hno : HasNoIsolatedVertices H)
    (hdeg : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) <
      (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (hφ_small : IsSmallHom k φ)
    (hϑ : H.IsHom (complete r (Fin k)) ϑ) (hϑ_small : IsSmallHom k ϑ) (i : Fin k) :
    #((fiberFinset φ i).image ϑ) ≤ r := by
  have hs_le : (k - 1) % (r - 1) + 1 ≤ #(univ : Finset (Fin k)) := by
    rw [card_univ, Fintype.card_fin]; have := Nat.mod_le (k - 1) (r - 1); omega
  obtain ⟨I, _, hiI, hI⟩ := exists_superset_subset_card_eq (m := (k - 1) % (r - 1) + 1)
    (subset_univ {i}) (by rw [card_singleton]; omega) hs_le
  have hsub : fiberFinset φ i ⊆ univ.filter (fun w ↦ φ w ∈ I) := fun w hw ↦
    mem_filter.mpr ⟨mem_univ w, (mem_fiberFinset_iff.mp hw).symm ▸ singleton_subset_iff.mp hiI⟩
  exact (card_le_card (image_subset_image hsub)).trans
    (card_image_union_le_of_lt hr hrk hno hdeg hφ hφ_small hϑ hϑ_small hI)

/-- Standing-assumption wrapper for `card_image_fiber_le_r_of_lt` under
`mainCodegreeThresholdVal k r * n < H.minPosCodegree`. -/
theorem card_image_fiber_le_r {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hno : HasNoIsolatedVertices H)
    (hdeg : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (hφ_small : IsSmallHom k φ)
    (hϑ : H.IsHom (complete r (Fin k)) ϑ) (hϑ_small : IsSmallHom k ϑ) (i : Fin k) :
    #((fiberFinset φ i).image ϑ) ≤ r :=
  card_image_fiber_le_r_of_lt hr hrk hno
    (right_mul_lt_of_mainCodegreeThresholdVal_mul_lt hdeg) hφ hφ_small hϑ hϑ_small i

/-- Under the large-$k$ positive codegree bound, whenever $\varphi, \vartheta \in
\mathrm{Hom}(\mathcal{H}, K_k^r)$ both have only small color classes, $|\vartheta(\varphi^{-1}(i))|
\le 2$ for every $i \in [k]$. -/
theorem card_image_fiber_le_two_of_isSmallHom_of_lt {r k : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hno : HasNoIsolatedVertices H)
    (hdeg : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) <
      (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (hφ_small : IsSmallHom k φ)
    (hϑ : H.IsHom (complete r (Fin k)) ϑ) (hϑ_small : IsSmallHom k ϑ) (i : Fin k) :
    #((fiberFinset φ i).image ϑ) ≤ 2 := by
  let V_i : Finset V := fiberFinset φ i
  let C : Finset (Fin k) := V_i.image ϑ
  let p : ℕ := #C
  have hp_le_r : p ≤ r :=
    card_image_fiber_le_r_of_lt hr hrk hno hdeg hφ hφ_small hϑ hϑ_small i
  by_contra hgt
  have hp_ge : 3 ≤ p := by dsimp [p, C, V_i] at hgt ⊢; omega
  obtain ⟨c₀, hc₀_C, hc₀_min⟩ := exists_min_image C (fun c ↦ #(fiberFinset ϑ c ∩ V_i))
    (card_pos.mp (by omega))
  obtain ⟨v, hv_Vi, hv_eq⟩ := mem_image.mp hc₀_C
  have hpart_Vi : #V_i = ∑ c ∈ C, #(fiberFinset ϑ c ∩ V_i) := by
    have hunion : V_i = C.biUnion (fun c ↦ fiberFinset ϑ c ∩ V_i) := by
      ext w; simp only [mem_biUnion, mem_inter, mem_fiberFinset_iff]
      exact ⟨fun hw ↦ ⟨ϑ w, mem_image_of_mem ϑ hw, rfl, hw⟩, fun ⟨_, _, _, hw⟩ ↦ hw⟩
    have hdisj : (C : Set (Fin k)).PairwiseDisjoint (fun c ↦ fiberFinset ϑ c ∩ V_i) :=
      fun c₁ _ c₂ _ hne ↦ Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne
        ((mem_fiberFinset_iff.mp (mem_inter.mp hw₁).1).symm.trans
          (mem_fiberFinset_iff.mp (mem_inter.mp hw₂).1))
    conv_lhs => rw [hunion]; exact card_biUnion hdisj
  have hp_mul_le : p * #(colorClass ϑ v ∩ V_i) ≤ #V_i := by
    rw [colorClass_def, hv_eq, hpart_Vi]
    calc p * #(fiberFinset ϑ c₀ ∩ V_i)
        = ∑ _c ∈ C, #(fiberFinset ϑ c₀ ∩ V_i) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ c ∈ C, #(fiberFinset ϑ c ∩ V_i) := sum_le_sum fun c hc ↦ hc₀_min c hc
  obtain ⟨T, _, hC_sub_T, hT_card⟩ := exists_superset_subset_card_eq (m := r) (subset_univ C)
    hp_le_r (by rw [card_univ, Fintype.card_fin]; exact hrk)
  have hJϑ : largeColors k ϑ = ∅ := isSmallHom_iff_largeColors_eq_empty.mp hϑ_small
  obtain ⟨e, he, hv_e, he_img_ϑ⟩ := prelim_B_eq_target_of_lt hr hrk hno hdeg hϑ hT_card
    (by rw [hJϑ]; exact empty_subset T) (hC_sub_T (hv_eq ▸ hc₀_C))
  have hC_sub_e : C ⊆ e.image ϑ := he_img_ϑ.symm ▸ hC_sub_T
  let e' : Finset V := e.erase v
  have he'_sh : e' ∈ H.shadow := UniformHypergraph.erase_mem_shadow he hv_e
  have hnbhd_sub : H.neighborhood e' ⊆
      (colorClass ϑ v ∩ V_i) ∪ univ.filter (fun w ↦ φ w ∈ (e.image φ)ᶜ) := fun w hw ↦ by
    have hw_not_e' : w ∉ e' := fun hm ↦ H.notMem_neighborhood_self hm hw
    have hw_edge : insert w e' ∈ H.edges := (mem_neighborhood_iff_insert_edges (by omega)
      (by rw [card_erase_of_mem hv_e, H.edge_card e he])).mp hw
    refine mem_union.mpr ?_
    by_cases hw_Vi : w ∈ V_i
    · left; refine mem_inter.mpr ⟨mem_colorClass_iff.mpr ?_, hw_Vi⟩
      rcases mem_image.mp (hC_sub_e (mem_image_of_mem ϑ hw_Vi)) with ⟨y, hy_e, hyEq⟩
      by_cases hyv : y = v
      · exact (hyv ▸ hyEq).symm
      · have hy_e' : y ∈ e' := mem_erase.mpr ⟨hyv, hy_e⟩
        exact absurd ((hϑ.injOn hw_edge (mem_insert_self w _)
          (mem_insert_of_mem hy_e') hyEq.symm) ▸ hy_e') hw_not_e'
    · right; refine mem_filter.mpr ⟨mem_univ w, mem_compl.mpr fun hφw_e ↦ ?_⟩
      rcases mem_image.mp hφw_e with ⟨y, hy_e, hyEq⟩
      by_cases hyv : y = v
      · exact hw_Vi (mem_fiberFinset_iff.mpr (hyEq.symm.trans
          (hyv ▸ mem_fiberFinset_iff.mp hv_Vi)))
      · have hy_e' : y ∈ e' := mem_erase.mpr ⟨hyv, hy_e⟩
        exact hw_not_e' ((hφ.injOn hw_edge (mem_insert_self w _)
          (mem_insert_of_mem hy_e') hyEq.symm) ▸ hy_e')
  have hcodeg_le_real : (H.minPosCodegree : ℝ) ≤
      (#(colorClass ϑ v ∩ V_i) : ℝ) + (#(univ.filter fun w ↦ φ w ∈ (e.image φ)ᶜ) : ℝ) := by
    exact_mod_cast (minPosCodegree_le_card_neighborhood (by omega) he'_sh).trans
      ((card_le_card hnbhd_sub).trans (card_union_le _ _))
  have hVi_lt : (#V_i : ℝ) < 3 * ((Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) := by
    rw [← mul_div_assoc]; exact not_le.mp (isLargeSet_iff.not.mp (isSmallHom_iff.mp hφ_small i))
  have hp_ge_r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
  have hp_mul_real : (p : ℝ) * (#(colorClass ϑ v ∩ V_i) : ℝ) ≤ (#V_i : ℝ) := by
    exact_mod_cast hp_mul_le
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hden_pos : (0 : ℝ) < 3 * (k : ℝ) - 2 := by linarith
  have hinter_lt : (#(colorClass ϑ v ∩ V_i) : ℝ) < (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) := by
    have := mul_le_mul_of_nonneg_right hp_ge_r (Nat.cast_nonneg #(colorClass ϑ v ∩ V_i)); linarith
  have hcard_compl : #((e.image φ)ᶜ) = k - r := by
    rw [card_compl, Fintype.card_fin, mem_edges_complete.mp (hφ.image_mem he)]
  have hcompl_le : (#(univ.filter fun w ↦ φ w ∈ (e.image φ)ᶜ) : ℝ) ≤
      ((k : ℝ) - r) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) := by
    have h := card_filter_mem_le_of_isSmallHom hφ_small (e.image φ)ᶜ
    rwa [hcard_compl, Nat.cast_sub hrk] at h
  have halg : (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) +
      ((k : ℝ) - r) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) =
      (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) := by
    field_simp [hden_pos.ne']; ring
  linarith

/-- Standing-assumption wrapper for `card_image_fiber_le_two_of_isSmallHom_of_lt` under
`mainCodegreeThresholdVal k r * n < H.minPosCodegree`. -/
theorem card_image_fiber_le_two_of_isSmallHom {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hno : HasNoIsolatedVertices H)
    (hdeg : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (hφ_small : IsSmallHom k φ)
    (hϑ : H.IsHom (complete r (Fin k)) ϑ) (hϑ_small : IsSmallHom k ϑ) (i : Fin k) :
    #((fiberFinset φ i).image ϑ) ≤ 2 :=
  card_image_fiber_le_two_of_isSmallHom_of_lt hr hrk hno
    (right_mul_lt_of_mainCodegreeThresholdVal_mul_lt hdeg) hφ hφ_small hϑ hϑ_small i

/-- Under the large-$k$ positive codegree bound, if every homomorphism in
$\mathrm{Hom}(\mathcal{H}, K_k^r)$ is small, then $|\vartheta(\varphi^{-1}(i))| \le 2$ for all
$\varphi, \vartheta \in \mathrm{Hom}(\mathcal{H}, K_k^r)$ and every $i \in [k]$. -/
theorem card_image_fiber_le_two_of_all_isSmallHom_of_lt {r k : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {H : UniformHypergraph r V} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hno : HasNoIsolatedVertices H)
    (hdeg : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) <
      (H.minPosCodegree : ℝ))
    (hall : ∀ ψ : V → Fin k, H.IsHom (complete r (Fin k)) ψ → IsSmallHom k ψ)
    {φ ϑ : V → Fin k} (hφ : H.IsHom (complete r (Fin k)) φ)
    (hϑ : H.IsHom (complete r (Fin k)) ϑ) (i : Fin k) :
    #((fiberFinset φ i).image ϑ) ≤ 2 :=
  card_image_fiber_le_two_of_isSmallHom_of_lt hr hrk hno hdeg hφ (hall φ hφ) hϑ (hall ϑ hϑ) i

/-- Under the standing codegree threshold assumption, if every homomorphism in
$\mathrm{Hom}(\mathcal{H}, K_k^r)$ is small, then $|\vartheta(\varphi^{-1}(i))| \le 2$ for all
$\varphi, \vartheta \in \mathrm{Hom}(\mathcal{H}, K_k^r)$ and every $i \in [k]$. -/
theorem card_image_fiber_le_two_of_all_isSmallHom {r k : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {H : UniformHypergraph r V} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hno : HasNoIsolatedVertices H)
    (hdeg : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hall : ∀ ψ : V → Fin k, H.IsHom (complete r (Fin k)) ψ → IsSmallHom k ψ)
    {φ ϑ : V → Fin k} (hφ : H.IsHom (complete r (Fin k)) φ)
    (hϑ : H.IsHom (complete r (Fin k)) ϑ) (i : Fin k) :
    #((fiberFinset φ i).image ϑ) ≤ 2 :=
  card_image_fiber_le_two_of_isSmallHom hr hrk hno hdeg hφ (hall φ hφ) hϑ (hall ϑ hϑ) i

end FiberImageBounds

end Papers.arxiv_2409_01654
