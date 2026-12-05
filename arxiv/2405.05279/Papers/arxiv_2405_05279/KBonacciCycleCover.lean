module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: PAVOL KEBIS, FLORIAN LUCA, JOEL OUAKNINE,
   ANDREW SCOONES, JAMES WORRELL, "Transcendence for Pisot morphic words over an algebraic
   base", arXiv:2405.05279, https://arxiv.org/abs/2405.05279, DOI:
   https://doi.org/10.1017/etds.2026.10324. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2405_05279.KBonacciLift

import Mathlib.Data.Nat.Find

/-!
# `k`-Bonacci Mismatch Incidence Digraph, Berge's Criterion, and Unique Cycle Cover

Formalization of cycle covers and alternating cycles in finite directed graphs, Berge's
alternating-cycle criterion for unique cycle covers, the mismatch incidence digraph
`kBonacciMismatchGraph`, the explicit central-tile bijection `kBonacciCycleCover`, its multiplicity
one in each lifted image, and the uniqueness of the cycle cover of `kBonacciMismatchGraph` under
standard Lean axioms.

## Main declarations

* `CycleCover`, `AlternatingCycle`, `unique_cycleCover_iff_isEmpty_alternatingCycle`: cycle covers
  and `f`-alternating cycles of a directed graph `G : Digraph V`, together with Berge's theorem
  characterizing unique cycle covers of finite digraphs by the absence of alternating cycles.
* `kBonacciMismatchGraph`, `kBonacciCycleCover`, `bijective_kBonacciCycleCover`,
  `cycleCover_kBonacciCycleCover`, `count_kBonacciCycleCover_eq_one`: the mismatch incidence
  digraph on `KBonacciMismatch k`, the central-tile bijection `s`, proof that `s` is a cycle cover,
  and proof that `s(u)` occurs with multiplicity `1` in `kBonacciLift k (.mismatch u)`.
* `isEmpty_alternatingCycle_kBonacciMismatchGraph`, `unique_cycleCover_kBonacciMismatchGraph`,
  `unique_cycleCover_eq_kBonacciCycleCover`: absence of alternating cycles and uniqueness of the
  cycle cover of `kBonacciMismatchGraph k`.

## Source correspondence

Corresponds to `CobhamPisotarXiv.tex` (`arXiv:2405.05279`):
* `\label{prop:unique}` & `\label{fig:augment}` (lines 1438–1548, 1590–1596): `CycleCover`,
  `AlternatingCycle`, `unique_cycleCover_iff_isEmpty_alternatingCycle`, `kBonacciMismatchGraph`,
  `kBonacciCycleCover`, `bijective_kBonacciCycleCover`, `cycleCover_kBonacciCycleCover`,
  `count_kBonacciCycleCover_eq_one`, `isEmpty_alternatingCycle_kBonacciMismatchGraph`,
  `unique_cycleCover_kBonacciMismatchGraph`.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2405_05279

/-! ### 1. Cycle Covers, Alternating Cycles, and Berge's Uniqueness Criterion -/

section BergeCriterion

/-- A cycle cover of a directed graph `G : Digraph V` is a bijection `f : V → V` such that
`(u, f u)` is a directed edge of `G` for every vertex `u : V`. -/
def CycleCover {V : Type*} (G : Digraph V) (f : V → V) : Prop :=
  Bijective f ∧ ∀ u : V, G.Adj u (f u)

theorem cycleCover_def {V : Type*} (G : Digraph V) (f : V → V) :
    CycleCover G f = (Bijective f ∧ ∀ u : V, G.Adj u (f u)) := by rfl

@[simp] theorem cycleCover_iff {V : Type*} {G : Digraph V} {f : V → V} :
    CycleCover G f ↔ Bijective f ∧ ∀ u : V, G.Adj u (f u) := by rfl

/-- An `f`-alternating cycle in a directed graph `G : Digraph V` consists of `len ≥ 2` distinct
vertices `u_0, ..., u_{len - 1}` with non-cover edges `(u_r, f(u_{(r + 1) mod len}))` in `G`. -/
structure AlternatingCycle {V : Type*} (G : Digraph V) (f : V → V) where
  /-- Number of left-side (and right-side) vertices in the alternating cycle. -/
  len : ℕ
  /-- At least two vertices participate so cover and non-cover edges are distinct. -/
  two_le_len : 2 ≤ len
  /-- Distinct vertices `u_0, ..., u_{len - 1}` along the cycle. -/
  verts : Fin len → V
  /-- Injectivity of `verts`. -/
  injective_verts : Injective verts
  /-- Non-cover edges `(u_r, f(u_{(r + 1) mod len}))` belong to `G`. -/
  adj_next : ∀ r : Fin len,
    G.Adj (verts r) (f (verts ⟨(r.1 + 1) % len, Nat.mod_lt _ (by omega)⟩))

/-- Berge's cycle-cover uniqueness criterion: for a cycle cover `f` of a finite directed graph `G`,
`f` is the unique cycle cover of `G` if and only if `G` admits no `f`-alternating cycle. -/
theorem unique_cycleCover_iff_isEmpty_alternatingCycle {V : Type*} [Finite V]
    {G : Digraph V} {f : V → V} (hf : CycleCover G f) :
    (∀ g : V → V, CycleCover G g → g = f) ↔ IsEmpty (AlternatingCycle G f) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨fun huniq ↦ ⟨fun C ↦ ?_⟩, fun hemp g hg ↦ ?_⟩
  · have hlen2 := C.two_le_len
    let step (r : Fin C.len) : Fin C.len := ⟨(r.1 + 1) % C.len, Nat.mod_lt _ (by omega)⟩
    let σ (u : V) : V :=
      if h : ∃ r : Fin C.len, C.verts r = u then C.verts (step h.choose) else u
    have hσ_verts : ∀ r : Fin C.len, σ (C.verts r) = C.verts (step r) := fun r ↦ by
      dsimp only [σ]
      split_ifs with hex
      · rw [C.injective_verts hex.choose_spec]
      · exact absurd ⟨r, rfl⟩ hex
    have hσ_not : ∀ u : V, (¬ ∃ r : Fin C.len, C.verts r = u) → σ u = u := fun u hu ↦ by
      simp [σ, hu]
    have hstep_inj : Injective step := fun r₁ r₂ h ↦ by
      have hv : (r₁.1 + 1) % C.len = (r₂.1 + 1) % C.len := congrArg Fin.val h
      have h1 := r₁.2; have h2 := r₂.2
      by_cases hlt1 : r₁.1 + 1 < C.len <;> by_cases hlt2 : r₂.1 + 1 < C.len
      · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv; ext; omega
      · have heq2 : r₂.1 + 1 = C.len := by omega
        rw [Nat.mod_eq_of_lt hlt1, heq2, Nat.mod_self] at hv; omega
      · have heq1 : r₁.1 + 1 = C.len := by omega
        rw [heq1, Nat.mod_self, Nat.mod_eq_of_lt hlt2] at hv; omega
      · ext; omega
    have hσ_inj : Injective σ := fun x y hxy ↦ by
      by_cases hx : ∃ r, C.verts r = x <;> by_cases hy : ∃ r, C.verts r = y
      · obtain ⟨r₁, rfl⟩ := hx; obtain ⟨r₂, rfl⟩ := hy
        rw [hσ_verts, hσ_verts] at hxy; rw [hstep_inj (C.injective_verts hxy)]
      · obtain ⟨r₁, rfl⟩ := hx; rw [hσ_verts, hσ_not y hy] at hxy; exact absurd ⟨step r₁, hxy⟩ hy
      · obtain ⟨r₂, rfl⟩ := hy; rw [hσ_not x hx, hσ_verts] at hxy
        exact absurd ⟨step r₂, hxy.symm⟩ hx
      · rwa [hσ_not x hx, hσ_not y hy] at hxy
    let g := f ∘ σ
    have hσ_bij : Bijective σ := Finite.injective_iff_bijective.mp hσ_inj
    have hg_cov : CycleCover G g := ⟨hf.1.comp hσ_bij, fun u ↦ by
      by_cases hu : ∃ r, C.verts r = u
      · obtain ⟨r, rfl⟩ := hu; simpa [g, hσ_verts] using C.adj_next r
      · simpa [g, hσ_not u hu] using hf.2 u⟩
    have h0 := congrFun (huniq g hg_cov) (C.verts ⟨0, by omega⟩)
    simp only [g, comp_apply, hσ_verts] at h0
    have hval := congrArg Fin.val (C.injective_verts (hf.1.1 h0))
    simp only [step, Nat.zero_add, Nat.mod_eq_of_lt hlen2] at hval; omega
  · by_contra hne
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hne
    let fEquiv : V ≃ V := Equiv.ofBijective f hf.1
    let τ : V → V := fun u ↦ fEquiv.symm (g u)
    have hfτ : ∀ u : V, f (τ u) = g u := fun u ↦ fEquiv.apply_symm_apply (g u)
    have hτ_bij : Bijective τ := fEquiv.symm.bijective.comp hg.1
    have hτ_ne : τ x₀ ≠ x₀ := fun h ↦ hx₀ (by rw [← hfτ x₀, h])
    have hex_ret : ∃ m : ℕ, 1 ≤ m ∧ τ^[m] x₀ = x₀ := by
      obtain ⟨i, j, hij_ne, hij_eq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun r : Fin (Fintype.card V + 1) ↦ τ^[r.1] x₀)
          (by simp)
      rcases lt_trichotomy i.1 j.1 with hij | heq | hij
      · refine ⟨j.1 - i.1, by omega, hτ_bij.1.iterate i.1 ?_⟩
        rw [← iterate_add_apply, Nat.add_sub_of_le hij.le, hij_eq]
      · exact absurd (Fin.ext heq) hij_ne
      · refine ⟨i.1 - j.1, by omega, hτ_bij.1.iterate j.1 ?_⟩
        rw [← iterate_add_apply, Nat.add_sub_of_le hij.le, hij_eq.symm]
    obtain ⟨hm1, hm_eq⟩ := Nat.find_spec hex_ret
    have hm2 : 2 ≤ Nat.find hex_ret := by
      by_contra hlt2; have hm_one : Nat.find hex_ret = 1 := by omega
      rw [hm_one, iterate_one] at hm_eq; exact hτ_ne hm_eq
    have hverts_inj : Injective (fun r : Fin (Nat.find hex_ret) ↦ τ^[r.1] x₀) :=
      fun r₁ r₂ hr ↦ by
        dsimp only at hr
        rcases lt_trichotomy r₁.1 r₂.1 with hlt_r | heq_r | hgt_r
        · have hd : τ^[r₂.1 - r₁.1] x₀ = x₀ := hτ_bij.1.iterate r₁.1
            (by rw [← iterate_add_apply, Nat.add_sub_of_le hlt_r.le, hr])
          exact absurd ⟨by omega, hd⟩
            (Nat.find_min hex_ret (show r₂.1 - r₁.1 < Nat.find hex_ret by omega))
        · exact Fin.ext heq_r
        · have hd : τ^[r₁.1 - r₂.1] x₀ = x₀ := hτ_bij.1.iterate r₂.1
            (by rw [← iterate_add_apply, Nat.add_sub_of_le hgt_r.le, hr.symm])
          exact absurd ⟨by omega, hd⟩
            (Nat.find_min hex_ret (show r₁.1 - r₂.1 < Nat.find hex_ret by omega))
    refine hemp.false ⟨Nat.find hex_ret, hm2, fun r ↦ τ^[r.1] x₀, hverts_inj, fun r ↦ ?_⟩
    let rv : ℕ := r.1
    have hr_lt : rv < Nat.find hex_ret := r.2
    have hnext : τ^[((rv + 1) % Nat.find hex_ret)] x₀ = τ (τ^[rv] x₀) := by
      by_cases hlt_m : rv + 1 < Nat.find hex_ret
      · rw [Nat.mod_eq_of_lt hlt_m, iterate_succ_apply']
      · have heq_m : rv + 1 = Nat.find hex_ret := by omega
        rw [heq_m, Nat.mod_self, iterate_zero_apply]
        exact hm_eq.symm.trans (by rw [← heq_m, iterate_succ_apply'])
    dsimp only; change G.Adj (τ^[rv] x₀) (f (τ^[((rv + 1) % Nat.find hex_ret)] x₀))
    rw [hnext, hfτ]; exact hg.2 _

end BergeCriterion

/-! ### 2. Mismatch Incidence Digraph and Unique Cycle Cover -/

section MismatchCycleCover

/-- Mismatch incidence digraph `G_{\widetilde{\varphi}}` on `KBonacciMismatch k`: an edge `(u, v)`
is present iff `.mismatch v` appears in `kBonacciLift k (.mismatch u)`. -/
def kBonacciMismatchGraph (k : ℕ) : Digraph (KBonacciMismatch k) where
  Adj u v := KBonacciTile.mismatch v ∈ kBonacciLift k (.mismatch u)

theorem kBonacciMismatchGraph_def (k : ℕ) :
    kBonacciMismatchGraph k =
      { Adj := fun u v ↦ KBonacciTile.mismatch v ∈ kBonacciLift k (.mismatch u) } := by rfl

@[simp] theorem kBonacciMismatchGraph_adj {k : ℕ} (u v : KBonacciMismatch k) :
    (kBonacciMismatchGraph k).Adj u v ↔
      KBonacciTile.mismatch v ∈ kBonacciLift k (.mismatch u) := by rfl

/-- Explicit central-tile map `s : KBonacciMismatch k → KBonacciMismatch k` specifying the unique
cycle cover of `kBonacciMismatchGraph k`. -/
def kBonacciCycleCover (k : ℕ) (u : KBonacciMismatch k) : KBonacciMismatch k :=
  have hv := u.hvalid
  if _ : u.c < u.b ∧ u.b < u.a then
    if _ : u.a < (k : ℤ) - 1 then ⟨u.a + 1, u.b + 1, u.c + 1, by left; omega⟩
    else ⟨-1, u.c + 1, u.b + 1, by right; omega⟩
  else
    if _ : u.c < (k : ℤ) - 1 then ⟨u.a + 1, u.b + 1, u.c + 1, by right; omega⟩
    else ⟨u.b + 1, u.a + 1, -1, by left; omega⟩

theorem kBonacciCycleCover_def (k : ℕ) (u : KBonacciMismatch k) :
    kBonacciCycleCover k u =
      have hv := u.hvalid
      if _ : u.c < u.b ∧ u.b < u.a then
        if _ : u.a < (k : ℤ) - 1 then ⟨u.a + 1, u.b + 1, u.c + 1, by left; omega⟩
        else ⟨-1, u.c + 1, u.b + 1, by right; omega⟩
      else
        if _ : u.c < (k : ℤ) - 1 then ⟨u.a + 1, u.b + 1, u.c + 1, by right; omega⟩
        else ⟨u.b + 1, u.a + 1, -1, by left; omega⟩ := by rfl

theorem kBonacciCycleCover_gt_lt {k : ℕ} (u : KBonacciMismatch k)
    (hgt : u.c < u.b ∧ u.b < u.a) (ha : u.a < (k : ℤ) - 1) :
    kBonacciCycleCover k u = ⟨u.a + 1, u.b + 1, u.c + 1, by have := u.hvalid; left; omega⟩ := by
  simp [kBonacciCycleCover, hgt, ha]

theorem kBonacciCycleCover_gt_eq {k : ℕ} (u : KBonacciMismatch k)
    (hgt : u.c < u.b ∧ u.b < u.a) (ha : u.a = (k : ℤ) - 1) :
    kBonacciCycleCover k u = ⟨-1, u.c + 1, u.b + 1, by have := u.hvalid; right; omega⟩ := by
  simp [kBonacciCycleCover, hgt, show ¬ u.a < (k : ℤ) - 1 by omega]

theorem kBonacciCycleCover_lt_lt {k : ℕ} (u : KBonacciMismatch k)
    (hlt : u.a < u.b ∧ u.b < u.c) (hc : u.c < (k : ℤ) - 1) :
    kBonacciCycleCover k u = ⟨u.a + 1, u.b + 1, u.c + 1, by have := u.hvalid; right; omega⟩ := by
  simp [kBonacciCycleCover, show ¬ (u.c < u.b ∧ u.b < u.a) by omega, hc]

theorem kBonacciCycleCover_lt_eq {k : ℕ} (u : KBonacciMismatch k)
    (hlt : u.a < u.b ∧ u.b < u.c) (hc : u.c = (k : ℤ) - 1) :
    kBonacciCycleCover k u = ⟨u.b + 1, u.a + 1, -1, by have := u.hvalid; left; omega⟩ := by
  simp [kBonacciCycleCover, show ¬ (u.c < u.b ∧ u.b < u.a) by omega,
    show ¬ u.c < (k : ℤ) - 1 by omega]

/-- `kBonacciCycleCover k` commutes with `KBonacciMismatch.swap`. -/
@[simp] theorem kBonacciCycleCover_swap {k : ℕ} (u : KBonacciMismatch k) :
    kBonacciCycleCover k u.swap = (kBonacciCycleCover k u).swap := by
  rcases u.hvalid with ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩
  · by_cases ha : u.a < (k : ℤ) - 1
    · rw [kBonacciCycleCover_gt_lt u ⟨h1, h2⟩ ha,
        kBonacciCycleCover_lt_lt u.swap ⟨by simpa using h1, by simpa using h2⟩
          (by simpa using ha)]
      ext <;> simp
    · have ha' : u.a = (k : ℤ) - 1 := by have := u.hvalid; omega
      rw [kBonacciCycleCover_gt_eq u ⟨h1, h2⟩ ha',
        kBonacciCycleCover_lt_eq u.swap ⟨by simpa using h1, by simpa using h2⟩
          (by simpa using ha')]
      ext <;> simp
  · by_cases hc : u.c < (k : ℤ) - 1
    · rw [kBonacciCycleCover_lt_lt u ⟨h1, h2⟩ hc,
        kBonacciCycleCover_gt_lt u.swap ⟨by simpa using h1, by simpa using h2⟩
          (by simpa using hc)]
      ext <;> simp
    · have hc' : u.c = (k : ℤ) - 1 := by have := u.hvalid; omega
      rw [kBonacciCycleCover_lt_eq u ⟨h1, h2⟩ hc',
        kBonacciCycleCover_gt_eq u.swap ⟨by simpa using h1, by simpa using h2⟩
          (by simpa using hc')]
      ext <;> simp

private def kBonacciCycleCoverInv (k : ℕ) (v : KBonacciMismatch k) : KBonacciMismatch k :=
  have hv := v.hvalid
  if _ : v.c < v.b ∧ v.b < v.a then
    if _ : v.c = -1 then ⟨v.b - 1, v.a - 1, (k : ℤ) - 1, by right; omega⟩
    else ⟨v.a - 1, v.b - 1, v.c - 1, by left; omega⟩
  else
    if _ : v.a = -1 then ⟨(k : ℤ) - 1, v.c - 1, v.b - 1, by left; omega⟩
    else ⟨v.a - 1, v.b - 1, v.c - 1, by right; omega⟩

/-- `kBonacciCycleCover k` is a bijection on `KBonacciMismatch k`. -/
theorem bijective_kBonacciCycleCover (k : ℕ) : Bijective (kBonacciCycleCover k) := by
  have inv_gt_eq : ∀ (w : KBonacciMismatch k) (hw : w.c < w.b ∧ w.b < w.a) (hc : w.c = -1),
      kBonacciCycleCoverInv k w =
        ⟨w.b - 1, w.a - 1, (k : ℤ) - 1, by have := w.hvalid; right; omega⟩ :=
    fun w hw hc ↦ by dsimp only [kBonacciCycleCoverInv]; split_ifs; rfl
  have inv_gt_ne : ∀ (w : KBonacciMismatch k) (hw : w.c < w.b ∧ w.b < w.a) (hc : w.c ≠ -1),
      kBonacciCycleCoverInv k w =
        ⟨w.a - 1, w.b - 1, w.c - 1, by have := w.hvalid; left; omega⟩ :=
    fun w hw hc ↦ by dsimp only [kBonacciCycleCoverInv]; split_ifs; rfl
  have inv_lt_eq : ∀ (w : KBonacciMismatch k) (hw : w.a < w.b ∧ w.b < w.c) (ha : w.a = -1),
      kBonacciCycleCoverInv k w =
        ⟨(k : ℤ) - 1, w.c - 1, w.b - 1, by have := w.hvalid; left; omega⟩ :=
    fun w hw ha ↦ by dsimp only [kBonacciCycleCoverInv]; split_ifs <;> first | rfl | omega
  have inv_lt_ne : ∀ (w : KBonacciMismatch k) (hw : w.a < w.b ∧ w.b < w.c) (ha : w.a ≠ -1),
      kBonacciCycleCoverInv k w =
        ⟨w.a - 1, w.b - 1, w.c - 1, by have := w.hvalid; right; omega⟩ :=
    fun w hw ha ↦ by dsimp only [kBonacciCycleCoverInv]; split_ifs <;> first | rfl | omega
  refine Function.bijective_iff_has_inverse.mpr ⟨kBonacciCycleCoverInv k, fun u ↦ ?_, fun v ↦ ?_⟩
  · have hu := u.hvalid
    rcases hu with ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩
    · by_cases ha : u.a < (k : ℤ) - 1
      · rw [kBonacciCycleCover_gt_lt u ⟨h1, h2⟩ ha,
          inv_gt_ne _ ⟨by simp; omega, by simp; omega⟩ (by simp; omega)]
        ext <;> simp
      · rw [kBonacciCycleCover_gt_eq u ⟨h1, h2⟩ (by omega),
          inv_lt_eq _ ⟨by simp; omega, by simp; omega⟩ rfl]
        ext <;> simp; omega
    · by_cases hc : u.c < (k : ℤ) - 1
      · rw [kBonacciCycleCover_lt_lt u ⟨h1, h2⟩ hc,
          inv_lt_ne _ ⟨by simp; omega, by simp; omega⟩ (by simp; omega)]
        ext <;> simp
      · rw [kBonacciCycleCover_lt_eq u ⟨h1, h2⟩ (by omega),
          inv_gt_eq _ ⟨by simp; omega, by simp; omega⟩ rfl]
        ext <;> simp; omega
  · have hv := v.hvalid
    rcases hv with ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩
    · by_cases hc : v.c = -1
      · rw [inv_gt_eq v ⟨h1, h2⟩ hc,
          kBonacciCycleCover_lt_eq _ ⟨by simp; omega, by simp; omega⟩ rfl]
        ext <;> simp; omega
      · rw [inv_gt_ne v ⟨h1, h2⟩ hc,
          kBonacciCycleCover_gt_lt _ ⟨by simp; omega, by simp; omega⟩ (by simp; omega)]
        ext <;> simp
    · by_cases ha : v.a = -1
      · rw [inv_lt_eq v ⟨h1, h2⟩ ha,
          kBonacciCycleCover_gt_eq _ ⟨by simp; omega, by simp; omega⟩ rfl]
        ext <;> simp; omega
      · rw [inv_lt_ne v ⟨h1, h2⟩ ha,
          kBonacciCycleCover_lt_lt _ ⟨by simp; omega, by simp; omega⟩ (by simp; omega)]
        ext <;> simp

private lemma mem_kBonacciPalPair_lt_spec {k : ℕ} {x y : Fin k} (hlt : x.1 < y.1) :
    (.mismatch ⟨-1, x.1, y.1, by right; omega⟩ ∈ kBonacciPalPair k x y) ∧
      ∀ v : KBonacciMismatch k, .mismatch v ∈ kBonacciPalPair k x y →
        v.a = -1 ∧ v.b = x.1 ∧ v.c ≤ y.1 ∧
          (v ≠ ⟨-1, x.1, y.1, by right; omega⟩ → v.c < y.1) := by
  induction hd : y.1 - x.1 generalizing y with
  | zero => omega
  | succ d ih =>
    rw [kBonacciPalPair_of_lt hlt]
    refine ⟨by simp, fun v hv ↦ ?_⟩
    simp only [List.mem_append, List.mem_singleton, KBonacciTile.mismatch.injEq] at hv
    by_cases hxy1 : x.1 < y.1 - 1
    · obtain ⟨_, hspec⟩ := ih (y := ⟨y.1 - 1, by omega⟩) hxy1 (by simp; omega)
      rcases hv with (hv | rfl) | hv
      · obtain ⟨ha, hb, hc, _⟩ := hspec v hv
        exact ⟨ha, hb, by simp at hc; omega, fun _ ↦ by simp at hc; omega⟩
      · exact ⟨rfl, rfl, le_rfl, fun hne ↦ absurd rfl hne⟩
      · obtain ⟨ha, hb, hc, _⟩ := hspec v hv
        exact ⟨ha, hb, by simp at hc; omega, fun _ ↦ by simp at hc; omega⟩
    · have heq : x = ⟨y.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [← heq, kBonacciPalPair_self] at hv
      rcases hv with (hv | rfl) | hv
      · simp at hv
      · exact ⟨rfl, rfl, le_rfl, fun hne ↦ absurd rfl hne⟩
      · simp at hv

private lemma count_kBonacciCycleCover_eq_one_gt {k : ℕ} (u : KBonacciMismatch k)
    (hgt : u.c < u.b ∧ u.b < u.a) :
    (kBonacciLift k (.mismatch u)).count (.mismatch (kBonacciCycleCover k u)) = 1 := by
  have hu := u.hvalid
  by_cases ha : u.a < (k : ℤ) - 1
  · rw [kBonacciLift_mismatch_gt_lt u hgt ha, kBonacciCycleCover_gt_lt u hgt ha]; simp
  · have ha' : u.a = (k : ℤ) - 1 := by omega
    rw [kBonacciLift_mismatch_gt_eq u hgt ha', kBonacciCycleCover_gt_eq u hgt ha']
    set xFin : Fin k := ⟨(u.c + 1).toNat, by omega⟩
    set yFin : Fin k := ⟨(u.b + 1).toNat, by omega⟩
    have hxy : xFin.1 < yFin.1 := by simp [xFin, yFin]; omega
    set mid : KBonacciMismatch k := ⟨-1, u.c + 1, u.b + 1, by right; omega⟩
    have hmid_eq : (⟨-1, xFin.1, yFin.1, by right; omega⟩ : KBonacciMismatch k) = mid := by
      ext <;> simp [xFin, yFin, mid] <;> omega
    rw [kBonacciPalPair_of_lt hxy, hmid_eq]
    set prev := kBonacciPalPair k xFin ⟨yFin.1 - 1, by omega⟩
    have hnotmem : KBonacciTile.mismatch mid ∉ prev := by
      by_cases hlt' : xFin.1 < yFin.1 - 1
      · intro hmem
        have hspec := (mem_kBonacciPalPair_lt_spec (k := k)
          (x := xFin) (y := ⟨yFin.1 - 1, by omega⟩) hlt').2 mid hmem
        have hmc : mid.c ≤ ((yFin.1 - 1 : ℕ) : ℤ) := hspec.2.2.1
        simp [mid, yFin] at hmc; omega
      · have heq : xFin = ⟨yFin.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
        simp [prev, ← heq]
    have hcnt0 : prev.count (.mismatch mid) = 0 := List.count_eq_zero.mpr hnotmem
    simp [hcnt0]

/-- For every mismatch tile `u : KBonacciMismatch k`, the central tile `kBonacciCycleCover k u`
occurs with multiplicity `1` in `kBonacciLift k (.mismatch u)`. -/
theorem count_kBonacciCycleCover_eq_one {k : ℕ} (u : KBonacciMismatch k) :
    (kBonacciLift k (.mismatch u)).count (.mismatch (kBonacciCycleCover k u)) = 1 := by
  rcases u.hvalid with ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩
  · exact count_kBonacciCycleCover_eq_one_gt u ⟨h1, h2⟩
  · have hinj : Injective (KBonacciTile.swap (k := k)) :=
      Function.LeftInverse.injective KBonacciTile.swap_swap
    have hcount_map : ∀ (t : KBonacciTile k) (l : List (KBonacciTile k)),
        (l.map KBonacciTile.swap).count t.swap = l.count t := fun t l ↦ by
      induction l with
      | nil => rfl
      | cons s ls ih => simp only [List.map_cons, List.count_cons, ih, beq_iff_eq, hinj.eq_iff]
    have hl : kBonacciLift k (.mismatch u) =
        (kBonacciLift k (.mismatch u.swap)).map KBonacciTile.swap := by
      simpa using kBonacciLift_swap (.mismatch u.swap)
    have ht : KBonacciTile.mismatch (kBonacciCycleCover k u) =
        (KBonacciTile.mismatch (kBonacciCycleCover k u.swap)).swap := by
      simp [kBonacciCycleCover_swap]
    rw [hl, ht, hcount_map]
    exact count_kBonacciCycleCover_eq_one_gt u.swap ⟨by simpa using h1, by simpa using h2⟩

/-- `kBonacciCycleCover k` is a cycle cover of `kBonacciMismatchGraph k`. -/
theorem cycleCover_kBonacciCycleCover (k : ℕ) :
    CycleCover (kBonacciMismatchGraph k) (kBonacciCycleCover k) := by
  refine ⟨bijective_kBonacciCycleCover k, fun u ↦ ?_⟩
  rw [kBonacciMismatchGraph_adj, ← List.count_pos_iff, count_kBonacciCycleCover_eq_one u]
  decide

private lemma max_lt_of_adj_ne_cycleCover_gt {k : ℕ} {u v : KBonacciMismatch k}
    (hgt : u.c < u.b ∧ u.b < u.a) (hadj : (kBonacciMismatchGraph k).Adj u v)
    (hne : v ≠ kBonacciCycleCover k u) :
    max v.a v.c < max (kBonacciCycleCover k u).a (kBonacciCycleCover k u).c := by
  have hu := u.hvalid; have hv := v.hvalid
  rw [kBonacciMismatchGraph_adj] at hadj
  by_cases ha : u.a < (k : ℤ) - 1
  · rw [kBonacciLift_mismatch_gt_lt u hgt ha] at hadj
    rw [kBonacciCycleCover_gt_lt u hgt ha] at hne
    simp only [List.mem_cons, reduceCtorEq, KBonacciTile.mismatch.injEq, List.not_mem_nil,
      or_false, false_or] at hadj
    exact absurd hadj hne
  · have ha' : u.a = (k : ℤ) - 1 := by omega
    rw [kBonacciLift_mismatch_gt_eq u hgt ha'] at hadj
    rw [kBonacciCycleCover_gt_eq u hgt ha'] at hne ⊢
    simp only [List.mem_append, List.mem_singleton, reduceCtorEq, false_or] at hadj
    set xFin : Fin k := ⟨(u.c + 1).toNat, by omega⟩
    set yFin : Fin k := ⟨(u.b + 1).toNat, by omega⟩
    obtain ⟨hva, _, _, hvc_lt⟩ := (mem_kBonacciPalPair_lt_spec (k := k)
      (x := xFin) (y := yFin) (by simp [xFin, yFin]; omega)).2 v hadj
    have hvc : v.c < u.b + 1 := by
      have hne' : v ≠ ⟨-1, xFin.1, yFin.1, by right; omega⟩ := fun hv' ↦
        hne (by ext <;> simp [hv', xFin, yFin] <;> omega)
      simpa [yFin, show (((u.b + 1).toNat : ℕ) : ℤ) = u.b + 1 by omega] using hvc_lt hne'
    simp only [hva]; omega

private lemma max_lt_of_adj_ne_cycleCover {k : ℕ} {u v : KBonacciMismatch k}
    (hadj : (kBonacciMismatchGraph k).Adj u v) (hne : v ≠ kBonacciCycleCover k u) :
    max v.a v.c < max (kBonacciCycleCover k u).a (kBonacciCycleCover k u).c := by
  rcases u.hvalid with ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩
  · exact max_lt_of_adj_ne_cycleCover_gt ⟨h1, h2⟩ hadj hne
  · have hadj' : (kBonacciMismatchGraph k).Adj u.swap v.swap := by
      rw [kBonacciMismatchGraph_adj, ← KBonacciTile.swap_mismatch, kBonacciLift_swap]
      exact List.mem_map.mpr ⟨.mismatch v, (kBonacciMismatchGraph_adj u v).mp hadj,
        KBonacciTile.swap_mismatch v⟩
    have hne' : v.swap ≠ kBonacciCycleCover k u.swap := fun h ↦ hne (by
      have := congrArg KBonacciMismatch.swap h; simpa using this)
    simpa [max_comm] using max_lt_of_adj_ne_cycleCover_gt (u := u.swap)
      ⟨by simpa using h1, by simpa using h2⟩ hadj' hne'

/-- `kBonacciMismatchGraph k` admits no `kBonacciCycleCover k`-alternating cycle. -/
theorem isEmpty_alternatingCycle_kBonacciMismatchGraph (k : ℕ) :
    IsEmpty (AlternatingCycle (kBonacciMismatchGraph k) (kBonacciCycleCover k)) := by
  refine ⟨fun C ↦ ?_⟩
  have hlen2 := C.two_le_len
  let score (r : Fin C.len) : ℤ :=
    max (kBonacciCycleCover k (C.verts r)).a (kBonacciCycleCover k (C.verts r)).c
  have hne : (Finset.univ.image score).Nonempty :=
    Finset.image_nonempty.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨r₀, _, hr₀⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image score) hne)
  let r₁ : Fin C.len := ⟨(r₀.1 + 1) % C.len, Nat.mod_lt _ (by omega)⟩
  have hr_ne : r₁ ≠ r₀ := fun h ↦ by
    have hv : (r₀.1 + 1) % C.len = r₀.1 := congrArg Fin.val h
    have hr0 := r₀.2
    by_cases hlt : r₀.1 + 1 < C.len
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have heq : r₀.1 + 1 = C.len := by omega
      rw [heq, Nat.mod_self] at hv; omega
  have hv_ne : kBonacciCycleCover k (C.verts r₁) ≠ kBonacciCycleCover k (C.verts r₀) := fun h ↦
    hr_ne (C.injective_verts ((bijective_kBonacciCycleCover k).1 h))
  have hlt := max_lt_of_adj_ne_cycleCover (C.adj_next r₀) hv_ne
  have hle : (Finset.univ.image score).min' hne ≤ score r₁ :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem score (Finset.mem_univ r₁))
  change score r₁ < score r₀ at hlt
  omega

/-- Every cycle cover of `kBonacciMismatchGraph k` equals `kBonacciCycleCover k`. -/
theorem unique_cycleCover_eq_kBonacciCycleCover {k : ℕ}
    {g : KBonacciMismatch k → KBonacciMismatch k}
    (hg : CycleCover (kBonacciMismatchGraph k) g) :
    g = kBonacciCycleCover k :=
  (unique_cycleCover_iff_isEmpty_alternatingCycle (cycleCover_kBonacciCycleCover k)).mpr
    (isEmpty_alternatingCycle_kBonacciMismatchGraph k) g hg

/-- `kBonacciCycleCover k` is the unique cycle cover of `kBonacciMismatchGraph k`. -/
theorem unique_cycleCover_kBonacciMismatchGraph (k : ℕ) :
    ∃! f : KBonacciMismatch k → KBonacciMismatch k, CycleCover (kBonacciMismatchGraph k) f :=
  ⟨kBonacciCycleCover k, cycleCover_kBonacciCycleCover k,
    fun _ hg ↦ unique_cycleCover_eq_kBonacciCycleCover hg⟩

end MismatchCycleCover

end Papers.arxiv_2405_05279
