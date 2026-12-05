module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Bardakov, A. L. Iskra, "Orders of
   products of horizontal class transpositions", arXiv:2409.13341,
   https://arxiv.org/abs/2409.13341. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_13341.ComponentGraph

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orbit Decomposition and Element Orders on Component Graph Types

This module formalizes Theorem 1 (`\ref{t1}`) from Section 4 of V. G. Bardakov and A. L. Iskra,
*Orders of products of horizontal class transpositions* (`arXiv:2409.13341`), under standard Lean
axioms: the exact orbit structure and element order of `componentPermInt s₁ s₂ C` on each of the
four connected-component types of $\Gamma(\tau_1, \tau_2)$, together with the finite-order criterion
for $\tau_1 \cdot \tau_2$ (`s₁.toPerm * s₂.toPerm`).

## Main declarations

- `finiteCycle_orbit_structure`: a $4l$-cycle (`0 < l`) induces two disjoint orbits of length $l$
  on $\mu(C)$ ($2l$ integers total) and a component permutation of order $l$.
- `finitePath_four_mul_orbit_structure`, `finitePath_four_mul_add_two_orbit_structure`,
  `finitePath_orbit_structure`: a finite path of $n = 4l$ (resp. $n = 4l + 2$) vertices induces a
  single orbit of length $2l + 1$ (resp. $2l + 2$) and a component permutation of order $n / 2 + 1$.
- `biInfinitePath_orbit_structure`: a bi-infinite path induces two disjoint infinite
  $\mathbb{Z}$-orbits and a component permutation of infinite order (`orderOf = 0`).
- `rayPath_orbit_structure`: a one-way infinite ray induces a single infinite $\mathbb{Z}$-orbit
  and a component permutation of infinite order (`orderOf = 0`).
- `componentPermInt_orderOf_summary`, `componentPermInt_eq_one_iff_finiteCycle_one`,
  `componentPermInt_ne_one_of_not_finiteCycle_one`, `isOfFinOrder_mul_toPerm_iff_forall_finite`:
  order summary by `ComponentKind`, characterization of trivial components ($4$-cycles), and
  finite-order criterion for $\tau_1 \cdot \tau_2$.

## Source correspondence & errata notes

- `main.tex`, Section 4 (`\label{t1}`): lines 433–517.
- Note that for a $4$-cycle ($l = 1$, e.g. when $\tau_1 = \tau_2$), each of the two orbits in Case 1
  has length $l = 1$ so `componentPermInt s₁ s₂ C = 1`, whereas `componentPermInt` is injective on
  all components with `componentPermInt s₁ s₂ C ≠ 1` (equivalently
  `¬IsFiniteCycleParam s₁ s₂ C 1 _`). In Case 2 prose, `main.tex` also writes "first type" for
  "second type" on the 1-valent endpoints and repeats $v_4$ in the $n = 4l + 2$ cycle display, while
  the cycle lengths and orbit counts hold verbatim.
-/

@[expose] public section

namespace Papers.arxiv_2409_13341

open Equiv Function

/-- **Theorem 1, Case 1 (`\ref{t1}`)**: A finite cycle of $4l$ vertices (`0 < l`) in
$\Gamma(\tau_1, \tau_2)$ covers $2l$ integers in `componentZSet s₁ s₂ C`, which partition into
two disjoint orbits of `s₁.toPerm * s₂.toPerm` of length $l$, and `componentPermInt s₁ s₂ C` has
order $l$. -/
theorem finiteCycle_orbit_structure (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) (l : ℕ) (hl : 0 < l)
    (hC : IsFiniteCycleParam s₁ s₂ C l hl) :
    (componentZSet s₁ s₂ C).Finite ∧
    (componentZSet s₁ s₂ C).ncard = 2 * l ∧
    (∃ O₁ O₂ : Set ℤ,
      Disjoint O₁ O₂ ∧
      O₁ ∪ O₂ = componentZSet s₁ s₂ C ∧
      O₁.Finite ∧ O₁.ncard = l ∧
      O₂.Finite ∧ O₂.ncard = l ∧
      (∃ x₁ ∈ O₁, MulAction.orbit (Subgroup.zpowers (s₁.toPerm * s₂.toPerm)) x₁ = O₁) ∧
      (∃ x₂ ∈ O₂, MulAction.orbit (Subgroup.zpowers (s₁.toPerm * s₂.toPerm)) x₂ = O₂)) ∧
    orderOf (componentPermInt s₁ s₂ C) = l := by
  obtain ⟨f, hinj, hrange, hf0, hstep⟩ := hC
  let fNat : ℕ → CTVertex := fun k ↦ f ⟨k % (4 * l), Nat.mod_lt _ (by omega)⟩
  have hfNat_lt : ∀ {k : ℕ} (hk : k < 4 * l), fNat k = f ⟨k, hk⟩ := fun hk ↦ by
    dsimp [fNat]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt hk)
  have hstep_nat : ∀ k : ℕ,
      if Even k then fNat (k + 1) = type2Neighbor (fNat k)
      else type1Neighbor? s₁ s₂ (fNat k) = some (fNat (k + 1)) := by
    intro k
    have hs := hstep ⟨k % (4 * l), Nat.mod_lt _ (by omega)⟩
    have hidx1 : (⟨(k % (4 * l) + 1) % (4 * l), Nat.mod_lt _ (by omega)⟩ : Fin (4 * l)) =
        ⟨(k + 1) % (4 * l), Nat.mod_lt _ (by omega)⟩ := Fin.ext (by simp [Nat.add_mod])
    have hev : Even (k % (4 * l)) ↔ Even k := by
      have hdiv : k = 4 * l * (k / (4 * l)) + k % (4 * l) := (Nat.div_add_mod k (4 * l)).symm
      have h4 : 4 * l * (k / (4 * l)) = 2 * l * (k / (4 * l)) + 2 * l * (k / (4 * l)) := by ring
      constructor
      · rintro ⟨r, hr⟩
        refine ⟨2 * l * (k / (4 * l)) + r, ?_⟩
        linarith
      · rintro ⟨r, hr⟩
        have hle : 2 * l * (k / (4 * l)) ≤ r := by linarith [Nat.zero_le (k % (4 * l))]
        refine ⟨r - 2 * l * (k / (4 * l)), ?_⟩
        zify [hle] at *
        linarith
    by_cases he : Even k
    · have he' : Even (k % (4 * l)) := hev.mpr he
      simpa only [he, he', ↓reduceIte, hidx1] using hs
    · have he' : ¬Even (k % (4 * l)) := fun h ↦ he (hev.mp h)
      simpa only [he, he', ↓reduceIte, hidx1] using hs
  have hisL : ∀ k ≤ 4 * l + 2, (fNat k).isLeft = decide (k % 4 < 2) :=
    walk_isLeft_nat fNat (by simpa [fNat] using hf0) (fun k _ ↦ hstep_nat k)
  have hmu_even_inj : Function.Injective (fun m : Fin (2 * l) ↦
      ctVertexMu s₁ s₂ (f ⟨2 * m.1, by omega⟩)) := by
    intro m₁ m₂ heq; by_contra hne
    have hne_v : f ⟨2 * m₁.1, by omega⟩ ≠ f ⟨2 * m₂.1, by omega⟩ := fun h ↦ hne <| by
      have := Fin.ext_iff.mp (hinj h); dsimp at this; exact Fin.ext (by omega)
    have ht1 := type1Neighbor?_eq_some_of_ctVertexMu_eq hne_v heq
    let j : Fin (4 * l) := ⟨(2 * m₁.1 + 4 * l - 1) % (4 * l), Nat.mod_lt _ (by omega)⟩
    have hj_odd : ¬Even j.1 := by
      dsimp [j]
      rcases eq_or_ne m₁.1 0 with h0 | h0
      · rw [h0, mul_zero, zero_add, Nat.mod_eq_of_lt (by omega)]
        intro ⟨r, hr⟩; omega
      · rw [show 2 * m₁.1 + 4 * l - 1 = (2 * m₁.1 - 1) + 4 * l by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]; intro ⟨r, hr⟩; omega
    have hj_succ : (⟨(j.1 + 1) % (4 * l), Nat.mod_lt _ (by omega)⟩ : Fin (4 * l)) =
        ⟨2 * m₁.1, by omega⟩ := by
      apply Fin.ext; dsimp [j]
      rcases eq_or_ne m₁.1 0 with h0 | h0
      · rw [h0, mul_zero, zero_add,
          Nat.mod_eq_of_lt (show 4 * l - 1 < 4 * l by omega),
          show 4 * l - 1 + 1 = 4 * l by omega, Nat.mod_self]
      · rw [show 2 * m₁.1 + 4 * l - 1 = (2 * m₁.1 - 1) + 4 * l by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (show 2 * m₁.1 - 1 < 4 * l by omega),
          show 2 * m₁.1 - 1 + 1 = 2 * m₁.1 by omega, Nat.mod_eq_of_lt (by omega)]
    have hsj := hstep j; simp only [hj_odd, ↓reduceIte, hj_succ] at hsj
    rw [type1Neighbor?_symm, ht1, Option.some.injEq] at hsj
    have hval : 2 * m₂.1 = j.1 := congrArg Fin.val (hinj hsj)
    exact hj_odd ⟨m₂.1, by omega⟩
  let e₁ : Fin l → ℤ := fun r ↦ ctVertexMu s₁ s₂ (f ⟨4 * r.1, by omega⟩)
  let e₂ : Fin l → ℤ := fun r ↦ ctVertexMu s₁ s₂ (f ⟨4 * r.1 + 2, by omega⟩)
  have he₁_inj : Function.Injective e₁ := fun r₁ r₂ h ↦ by
    dsimp [e₁] at h
    have hfin₁ : (⟨4 * r₁.1, by omega⟩ : Fin (4 * l)) = ⟨2 * (2 * r₁.1), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hfin₂ : (⟨4 * r₂.1, by omega⟩ : Fin (4 * l)) = ⟨2 * (2 * r₂.1), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hfin₁, hfin₂] at h
    have := Fin.ext_iff.mp (hmu_even_inj (a₁ := ⟨2 * r₁.1, by omega⟩)
      (a₂ := ⟨2 * r₂.1, by omega⟩) h)
    dsimp at this; exact Fin.ext (by omega)
  have he₂_inj : Function.Injective e₂ := fun r₁ r₂ h ↦ by
    dsimp [e₂] at h
    have hfin₁ : (⟨4 * r₁.1 + 2, by omega⟩ : Fin (4 * l)) = ⟨2 * (2 * r₁.1 + 1), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hfin₂ : (⟨4 * r₂.1 + 2, by omega⟩ : Fin (4 * l)) = ⟨2 * (2 * r₂.1 + 1), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hfin₁, hfin₂] at h
    have := Fin.ext_iff.mp (hmu_even_inj (a₁ := ⟨2 * r₁.1 + 1, by omega⟩)
      (a₂ := ⟨2 * r₂.1 + 1, by omega⟩) h)
    dsimp at this; exact Fin.ext (by omega)
  have hdisj : Disjoint (Set.range e₁) (Set.range e₂) := by
    rw [Set.disjoint_left]; rintro _ ⟨r₁, rfl⟩ ⟨r₂, h⟩
    dsimp [e₁, e₂] at h
    have hfin₁ : (⟨4 * r₁.1, by omega⟩ : Fin (4 * l)) = ⟨2 * (2 * r₁.1), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hfin₂ : (⟨4 * r₂.1 + 2, by omega⟩ : Fin (4 * l)) = ⟨2 * (2 * r₂.1 + 1), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hfin₁, hfin₂] at h
    have := Fin.ext_iff.mp (hmu_even_inj (a₁ := ⟨2 * r₁.1, by omega⟩)
      (a₂ := ⟨2 * r₂.1 + 1, by omega⟩) h.symm)
    dsimp at this; omega
  have hunion : Set.range e₁ ∪ Set.range e₂ = componentZSet s₁ s₂ C := by
    rw [componentZSet_def, ← hrange, ← Set.range_comp]
    ext z; simp only [Set.mem_union, Set.mem_range, Function.comp_apply, e₁, e₂]
    constructor
    · rintro (⟨r, rfl⟩ | ⟨r, rfl⟩)
      · exact ⟨⟨4 * r.1, by omega⟩, rfl⟩
      · exact ⟨⟨4 * r.1 + 2, by omega⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      have hi := i.isLt
      rcases Nat.even_or_odd' i.1 with ⟨m, hm | hm⟩
      · rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
        · left; refine ⟨⟨r, by omega⟩, ?_⟩
          have hfin : (⟨4 * r, by omega⟩ : Fin (4 * l)) = i := Fin.ext (by dsimp; omega)
          rw [hfin]
        · right; refine ⟨⟨r, by omega⟩, ?_⟩
          have hfin : (⟨4 * r + 2, by omega⟩ : Fin (4 * l)) = i := Fin.ext (by dsimp; omega)
          rw [hfin]
      · have hodd : ¬Even i.1 := by intro ⟨q, hq⟩; omega
        have hs := hstep i; simp only [hodd, ↓reduceIte] at hs
        rw [type1Neighbor?_ctVertexMu hs]
        rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
        · right; refine ⟨⟨r, by omega⟩, congrArg (ctVertexMu s₁ s₂ ∘ f) (Fin.ext ?_)⟩
          dsimp
          rw [hm, show 2 * (2 * r) + 1 + 1 = 4 * r + 2 by omega, Nat.mod_eq_of_lt (by omega)]
        · left; refine ⟨⟨(r + 1) % l, Nat.mod_lt _ hl⟩, ?_⟩
          have hfin :
              (⟨4 * ((r + 1) % l),
                by have := Nat.mod_lt (r + 1) hl; omega⟩ : Fin (4 * l)) =
                ⟨(i.1 + 1) % (4 * l), Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp
            rcases eq_or_ne (r + 1) l with hrl | hrl
            · rw [hm, show 2 * (2 * r + 1) + 1 + 1 = 4 * l by omega,
                Nat.mod_self, hrl, Nat.mod_self]
            · rw [hm, show 2 * (2 * r + 1) + 1 + 1 = 4 * (r + 1) by omega,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hfin]
  have he₁_step : ∀ r : Fin l,
      (s₁.toPerm * s₂.toPerm) (e₁ r) = e₁ ⟨(r.1 + (l - 1)) % l, Nat.mod_lt _ hl⟩ := by
    intro r
    let p := (r.1 + (l - 1)) % l
    have hp : p < l := Nat.mod_lt _ hl
    have hej : e₁ r = ctVertexMu s₁ s₂ (fNat (4 * (p + 1))) := by
      dsimp [e₁, fNat]; congr 2; apply Fin.ext; dsimp [p]
      rcases eq_or_ne r.1 0 with h0 | h0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (show l - 1 < l by omega),
          show 4 * (l - 1 + 1) = 4 * l by omega, Nat.mod_self]
      · have : (r.1 + (l - 1)) % l = r.1 - 1 := by
          rw [show r.1 + (l - 1) = (r.1 - 1) + l by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [this, show 4 * (r.1 - 1 + 1) = 4 * r.1 by omega, Nat.mod_eq_of_lt (by omega)]
    have hepred : e₁ ⟨p, hp⟩ = ctVertexMu s₁ s₂ (fNat (4 * p)) := by
      dsimp [e₁]; rw [hfNat_lt (by omega)]
    rw [hej, hepred]
    exact walk_step_backward_four_nat (N := 4 * l) fNat
      (fun k hk ↦ hisL k (by omega)) (fun k _ ↦ hstep_nat k) (by omega)
  have he₂_step : ∀ r : Fin l,
      (s₁.toPerm * s₂.toPerm) (e₂ r) = e₂ ⟨(r.1 + 1) % l, Nat.mod_lt _ hl⟩ := by
    intro r
    have hej : e₂ r = ctVertexMu s₁ s₂ (fNat (4 * r.1 + 2)) := by
      dsimp [e₂]; rw [hfNat_lt (by omega)]
    have henext : e₂ ⟨(r.1 + 1) % l, Nat.mod_lt _ hl⟩ =
        ctVertexMu s₁ s₂ (fNat (4 * (r.1 + 1) + 2)) := by
      dsimp [e₂, fNat]; congr 2; apply Fin.ext; dsimp
      rcases eq_or_ne (r.1 + 1) l with hrl | hrl
      · rw [hrl, Nat.mod_self, show 4 * l + 2 = 2 + 4 * l by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hej, henext]
    exact walk_step_forward_four_nat (N := 4 * l + 2) fNat hisL (fun k _ ↦ hstep_nat k) (by omega)
  obtain ⟨horb₁, hper₁, hmin₁⟩ := fin_cycle_backward_props hl _ e₁ he₁_inj he₁_step
  obtain ⟨horb₂, hper₂, _⟩ := fin_cycle_forward_props hl _ e₂ he₂_inj he₂_step
  have hfin₁ : (Set.range e₁).Finite := Set.finite_range e₁
  have hfin₂ : (Set.range e₂).Finite := Set.finite_range e₂
  have hcard₁ : (Set.range e₁).ncard = l := by
    rw [Set.ncard_range_of_injective he₁_inj, Nat.card_fin]
  have hcard₂ : (Set.range e₂).ncard = l := by
    rw [Set.ncard_range_of_injective he₂_inj, Nat.card_fin]
  refine ⟨hunion ▸ hfin₁.union hfin₂, ?_, ?_, ?_⟩
  · rw [← hunion, Set.ncard_union_eq hdisj hfin₁ hfin₂, hcard₁, hcard₂]; ring
  · exact ⟨Set.range e₁, Set.range e₂, hdisj, hunion, hfin₁, hcard₁, hfin₂, hcard₂,
      ⟨e₁ ⟨0, hl⟩, Set.mem_range_self _, horb₁⟩, ⟨e₂ ⟨0, hl⟩, Set.mem_range_self _, horb₂⟩⟩
  · rw [orderOf_eq_iff hl]
    refine ⟨?_, ?_⟩
    · ext z; rw [Perm.one_apply]
      by_cases hz : z ∈ componentZSet s₁ s₂ C
      · rw [componentPermInt_pow_apply_of_mem s₁ s₂ C l hz]
        rw [← hunion, Set.mem_union] at hz
        rcases hz with hz₁ | hz₂
        · exact hper₁ z hz₁
        · exact hper₂ z hz₂
      · exact componentPermInt_pow_apply_of_notMem s₁ s₂ C l hz
    · intro k hkl hk0 heq
      have hx₁ : e₁ ⟨0, hl⟩ ∈ componentZSet s₁ s₂ C :=
        hunion ▸ Or.inl (Set.mem_range_self _)
      have h1 := congrArg (fun π : Perm ℤ ↦ π (e₁ ⟨0, hl⟩)) heq
      rw [componentPermInt_pow_apply_of_mem s₁ s₂ C k hx₁, Perm.one_apply] at h1
      exact hmin₁ k hk0 hkl h1

private lemma finitePath_even_orbit_structure_of_left (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) (M : ℕ) (hM : 1 ≤ M)
    (f : Fin (2 * M) → CTVertex) (hinj : Function.Injective f) (hrange : Set.range f = C.supp)
    (h0 : type1Neighbor? s₁ s₂ (f ⟨0, by omega⟩) = none)
    (hlast : type1Neighbor? s₁ s₂ (f ⟨2 * M - 1, by omega⟩) = none)
    (hf0 : (f ⟨0, by omega⟩).isLeft = true)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < 2 * M),
      if Even i then f ⟨i + 1, hi⟩ = type2Neighbor (f ⟨i, by omega⟩)
      else type1Neighbor? s₁ s₂ (f ⟨i, by omega⟩) = some (f ⟨i + 1, hi⟩)) :
    (componentZSet s₁ s₂ C).Finite ∧
    (componentZSet s₁ s₂ C).ncard = M + 1 ∧
    (∃ x ∈ componentZSet s₁ s₂ C,
      MulAction.orbit (Subgroup.zpowers (s₁.toPerm * s₂.toPerm)) x = componentZSet s₁ s₂ C) ∧
    orderOf (componentPermInt s₁ s₂ C) = M + 1 := by
  let L := (M + 1) / 2
  let fNat : ℕ → CTVertex := fun k ↦ if hk : k < 2 * M then f ⟨k, hk⟩ else f ⟨0, by omega⟩
  have hfNat_lt : ∀ {k : ℕ} (hk : k < 2 * M), fNat k = f ⟨k, hk⟩ := fun hk ↦ by
    simp [fNat, hk]
  have hstep_nat : ∀ i < 2 * M - 1,
      if Even i then fNat (i + 1) = type2Neighbor (fNat i)
      else type1Neighbor? s₁ s₂ (fNat i) = some (fNat (i + 1)) := by
    intro i hi
    have hs := hstep i (by omega)
    by_cases he : Even i
    · simp only [he, ↓reduceIte] at hs ⊢
      rw [hfNat_lt (by omega), hfNat_lt (by omega)]; exact hs
    · simp only [he, ↓reduceIte] at hs ⊢
      rw [hfNat_lt (by omega), hfNat_lt (by omega)]; exact hs
  have hisL : ∀ k ≤ 2 * M - 1, (fNat k).isLeft = decide (k % 4 < 2) :=
    walk_isLeft_nat fNat (by rw [hfNat_lt (by omega)]; exact hf0) hstep_nat
  have hisL_fin : ∀ (k : ℕ) (hk : k < 2 * M), (f ⟨k, hk⟩).isLeft = decide (k % 4 < 2) := by
    intro k hk; rw [← hfNat_lt hk]; exact hisL k (by omega)
  have hmu_even_inj : Function.Injective (fun m : Fin M ↦
      ctVertexMu s₁ s₂ (f ⟨2 * m.1, by omega⟩)) := by
    have hinj' := walk_even_mu_injOn_nat (N := 2 * M - 1) fNat
      (fun a ha b hb h ↦ by
        simp only [Set.mem_ofPred_eq] at ha hb
        rw [hfNat_lt (by omega), hfNat_lt (by omega)] at h
        have := Fin.ext_iff.mp (hinj h); dsimp at this; exact this)
      (by rw [hfNat_lt (by omega)]; exact h0) hstep_nat
    intro m₁ m₂ heq
    have hm₁ : 2 * m₁.1 ≤ 2 * M - 1 := by have := m₁.isLt; omega
    have hm₂ : 2 * m₂.1 ≤ 2 * M - 1 := by have := m₂.isLt; omega
    have h' : ctVertexMu s₁ s₂ (fNat (2 * m₁.1)) = ctVertexMu s₁ s₂ (fNat (2 * m₂.1)) := by
      rwa [hfNat_lt (by omega), hfNat_lt (by omega)]
    exact Fin.ext (hinj' hm₁ hm₂ h')
  have hmu_end_ne : ∀ m : Fin M,
      ctVertexMu s₁ s₂ (f ⟨2 * M - 1, by omega⟩) ≠ ctVertexMu s₁ s₂ (f ⟨2 * m.1, by omega⟩) := by
    intro m heq
    have hne_v : f ⟨2 * M - 1, by omega⟩ ≠ f ⟨2 * m.1, by omega⟩ := fun h ↦ by
      have := Fin.ext_iff.mp (hinj h); dsimp at this; omega
    have ht1 := type1Neighbor?_eq_some_of_ctVertexMu_eq hne_v heq
    rw [hlast] at ht1; simp at ht1
  let e : Fin (M + 1) → ℤ := fun j ↦
    if h1 : j.1 < L then ctVertexMu s₁ s₂ (f ⟨4 * j.1, by omega⟩)
    else if h2 : j.1 = L then ctVertexMu s₁ s₂ (f ⟨2 * M - 1, by omega⟩)
    else ctVertexMu s₁ s₂ (f ⟨4 * (M - j.1) + 2, by omega⟩)
  have he_lt : ∀ {j : Fin (M + 1)} (hj : j.1 < L),
      e j = ctVertexMu s₁ s₂ (f ⟨4 * j.1, by omega⟩) := fun hj ↦ by
    simp [e, hj]
  have he_eq : ∀ {j : Fin (M + 1)} (hj : j.1 = L),
      e j = ctVertexMu s₁ s₂ (f ⟨2 * M - 1, by omega⟩) := fun {j} hj ↦ by
    simp [e, hj]
  have he_gt : ∀ {j : Fin (M + 1)} (hj : L < j.1),
      e j = ctVertexMu s₁ s₂ (f ⟨4 * (M - j.1) + 2, by omega⟩) := fun {j} hj ↦ by
    simp [e, show ¬j.1 < L by omega, show ¬j.1 = L by omega]
  have he_inj : Function.Injective e := by
    intro j₁ j₂ heq
    have hj₁ := j₁.isLt; have hj₂ := j₂.isLt
    by_cases h1 : j₁.1 < L <;> by_cases h2 : j₂.1 < L
    · rw [he_lt h1, he_lt h2] at heq
      have hfin₁ : (⟨4 * j₁.1, by omega⟩ : Fin (2 * M)) = ⟨2 * (2 * j₁.1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hfin₂ : (⟨4 * j₂.1, by omega⟩ : Fin (2 * M)) = ⟨2 * (2 * j₂.1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfin₁, hfin₂] at heq
      have := Fin.ext_iff.mp (hmu_even_inj (a₁ := ⟨2 * j₁.1, by omega⟩)
        (a₂ := ⟨2 * j₂.1, by omega⟩) heq)
      dsimp at this; exact Fin.ext (by omega)
    · rw [he_lt h1] at heq
      by_cases h2' : j₂.1 = L
      · rw [he_eq h2'] at heq
        have hfin₁ : (⟨4 * j₁.1, by omega⟩ : Fin (2 * M)) = ⟨2 * (2 * j₁.1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfin₁] at heq
        exact False.elim (hmu_end_ne ⟨2 * j₁.1, by omega⟩ heq.symm)
      · rw [he_gt (by omega)] at heq
        have hfin₁ : (⟨4 * j₁.1, by omega⟩ : Fin (2 * M)) = ⟨2 * (2 * j₁.1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hfin₂ : (⟨4 * (M - j₂.1) + 2, by omega⟩ : Fin (2 * M)) =
            ⟨2 * (2 * (M - j₂.1) + 1), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin₁, hfin₂] at heq
        have := Fin.ext_iff.mp (hmu_even_inj (a₁ := ⟨2 * j₁.1, by omega⟩)
          (a₂ := ⟨2 * (M - j₂.1) + 1, by omega⟩) heq)
        dsimp at this; omega
    · rw [he_lt h2] at heq
      by_cases h1' : j₁.1 = L
      · rw [he_eq h1'] at heq
        have hfin₂ : (⟨4 * j₂.1, by omega⟩ : Fin (2 * M)) = ⟨2 * (2 * j₂.1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfin₂] at heq
        exact False.elim (hmu_end_ne ⟨2 * j₂.1, by omega⟩ heq)
      · rw [he_gt (by omega)] at heq
        have hfin₁ : (⟨4 * (M - j₁.1) + 2, by omega⟩ : Fin (2 * M)) =
            ⟨2 * (2 * (M - j₁.1) + 1), by omega⟩ := Fin.ext (by dsimp; omega)
        have hfin₂ : (⟨4 * j₂.1, by omega⟩ : Fin (2 * M)) = ⟨2 * (2 * j₂.1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfin₁, hfin₂] at heq
        have := Fin.ext_iff.mp (hmu_even_inj (a₁ := ⟨2 * (M - j₁.1) + 1, by omega⟩)
          (a₂ := ⟨2 * j₂.1, by omega⟩) heq)
        dsimp at this; omega
    · by_cases h1' : j₁.1 = L <;> by_cases h2' : j₂.1 = L
      · exact Fin.ext (by omega)
      · rw [he_eq h1', he_gt (by omega)] at heq
        have hfin₂ : (⟨4 * (M - j₂.1) + 2, by omega⟩ : Fin (2 * M)) =
            ⟨2 * (2 * (M - j₂.1) + 1), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin₂] at heq
        exact False.elim (hmu_end_ne ⟨2 * (M - j₂.1) + 1, by omega⟩ heq)
      · rw [he_gt (by omega), he_eq h2'] at heq
        have hfin₁ : (⟨4 * (M - j₁.1) + 2, by omega⟩ : Fin (2 * M)) =
            ⟨2 * (2 * (M - j₁.1) + 1), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin₁] at heq
        exact False.elim (hmu_end_ne ⟨2 * (M - j₁.1) + 1, by omega⟩ heq.symm)
      · rw [he_gt (by omega), he_gt (by omega)] at heq
        have hfin₁ : (⟨4 * (M - j₁.1) + 2, by omega⟩ : Fin (2 * M)) =
            ⟨2 * (2 * (M - j₁.1) + 1), by omega⟩ := Fin.ext (by dsimp; omega)
        have hfin₂ : (⟨4 * (M - j₂.1) + 2, by omega⟩ : Fin (2 * M)) =
            ⟨2 * (2 * (M - j₂.1) + 1), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin₁, hfin₂] at heq
        have := Fin.ext_iff.mp (hmu_even_inj (a₁ := ⟨2 * (M - j₁.1) + 1, by omega⟩)
          (a₂ := ⟨2 * (M - j₂.1) + 1, by omega⟩) heq)
        dsimp at this; exact Fin.ext (by omega)
  have he_range : Set.range e = componentZSet s₁ s₂ C := by
    rw [componentZSet_def, ← hrange, ← Set.range_comp]
    ext z; simp only [Set.mem_range, Function.comp_apply]
    constructor
    · rintro ⟨j, rfl⟩
      have hj := j.isLt
      by_cases h1 : j.1 < L
      · rw [he_lt h1]; exact ⟨⟨4 * j.1, by omega⟩, rfl⟩
      · by_cases h2 : j.1 = L
        · rw [he_eq h2]; exact ⟨⟨2 * M - 1, by omega⟩, rfl⟩
        · rw [he_gt (by omega)]; exact ⟨⟨4 * (M - j.1) + 2, by omega⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      have hi := i.isLt
      rcases eq_or_ne i.1 (2 * M - 1) with hend | hne_end
      · refine ⟨⟨L, by omega⟩, ?_⟩
        rw [he_eq rfl]; exact congrArg (ctVertexMu s₁ s₂ ∘ f) (Fin.ext hend.symm)
      · rcases Nat.even_or_odd' i.1 with ⟨m, hm | hm⟩
        · rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
          · refine ⟨⟨r, by omega⟩, ?_⟩
            rw [he_lt (by dsimp; omega)]
            exact congrArg (ctVertexMu s₁ s₂ ∘ f) (Fin.ext (by dsimp; omega))
          · refine ⟨⟨M - r, by omega⟩, ?_⟩
            rw [he_gt (by dsimp; omega)]
            exact congrArg (ctVertexMu s₁ s₂ ∘ f) (Fin.ext (by dsimp; omega))
        · have hodd : ¬Even i.1 := by intro ⟨q, hq⟩; omega
          have hs := hstep i.1 (by omega)
          simp only [hodd, ↓reduceIte] at hs
          have hfin : (⟨i.1, by omega⟩ : Fin (2 * M)) = i := Fin.ext rfl
          rw [hfin] at hs
          rw [type1Neighbor?_ctVertexMu hs]
          rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
          · refine ⟨⟨M - r, by omega⟩, ?_⟩
            rw [he_gt (by dsimp; omega)]
            exact congrArg (ctVertexMu s₁ s₂ ∘ f) (Fin.ext (by dsimp; omega))
          · refine ⟨⟨r + 1, by omega⟩, ?_⟩
            rw [he_lt (by dsimp; omega)]
            exact congrArg (ctVertexMu s₁ s₂ ∘ f) (Fin.ext (by dsimp; omega))
  have he_step : ∀ j : Fin (M + 1),
      (s₁.toPerm * s₂.toPerm) (e j) =
        e ⟨(j.1 + M) % (M + 1), Nat.mod_lt _ (by omega)⟩ := by
    intro j
    have hj := j.isLt
    rcases eq_or_ne j.1 0 with hj0 | hj0
    · have hej : e j = ctVertexMu s₁ s₂ (f ⟨0, by omega⟩) := by
        have hfin : (⟨4 * j.1, by omega⟩ : Fin (2 * M)) = ⟨0, by omega⟩ :=
          Fin.ext (by simp [hj0])
        rw [he_lt (by omega), hfin]
      have hmod : (j.1 + M) % (M + 1) = M := by rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [hej, mul_toPerm_ctVertexMu_of_left_of_t1_none s₁ s₂ hf0 h0]
      have hs0 := hstep 0 (by omega); simp only [Even.zero, ↓reduceIte] at hs0
      rcases eq_or_ne M 1 with rfl | hM2
      · rw [he_eq (by dsimp [L]; omega), ← hs0]
      · rw [he_gt (by dsimp [L]; omega)]
        have hs1 := hstep 1 (by omega); simp only [Nat.not_even_one, ↓reduceIte] at hs1
        rw [← hs0, type1Neighbor?_ctVertexMu hs1]
        exact congrArg (ctVertexMu s₁ s₂ ∘ f) (Fin.ext (by dsimp; omega))
    · by_cases h1 : j.1 < L
      · have hmod : (j.1 + M) % (M + 1) = j.1 - 1 := by
          rw [show j.1 + M = (j.1 - 1) + (M + 1) by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have hej : e j = ctVertexMu s₁ s₂ (fNat (4 * ((j.1 - 1) + 1))) := by
          have hfin : (⟨4 * j.1, by omega⟩ : Fin (2 * M)) = ⟨4 * ((j.1 - 1) + 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [he_lt h1, hfNat_lt (by omega), hfin]
        have hepred : e ⟨(j.1 + M) % (M + 1), Nat.mod_lt _ (by omega)⟩ =
            ctVertexMu s₁ s₂ (fNat (4 * (j.1 - 1))) := by
          rw [he_lt (by dsimp; omega), hfNat_lt (by omega)]
          exact congrArg (ctVertexMu s₁ s₂ ∘ f) (Fin.ext (by dsimp; omega))
        rw [hej, hepred]
        exact walk_step_backward_four_nat fNat hisL hstep_nat (by dsimp [L] at h1; omega)
      · by_cases h2 : j.1 = L
        · have hej : e j = ctVertexMu s₁ s₂ (f ⟨2 * M - 1, by omega⟩) := he_eq h2
          have hepred : e ⟨(j.1 + M) % (M + 1), Nat.mod_lt _ (by omega)⟩ =
              ctVertexMu s₁ s₂ (f ⟨4 * (L - 1), by omega⟩) := by
            have hmod : (j.1 + M) % (M + 1) = L - 1 := by
              rw [show j.1 + M = (L - 1) + (M + 1) by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [he_lt (by dsimp; omega)]
            congr 2; exact Fin.ext (by dsimp; omega)
          rcases Nat.even_or_odd' M with ⟨l, rfl | rfl⟩
          · have hvF : (f ⟨2 * (2 * l) - 1, by omega⟩).isLeft = false := by
              rw [hisL_fin]; simp [show (2 * (2 * l) - 1) % 4 = 3 by omega]
            have ht2_1 : type2Neighbor (f ⟨2 * (2 * l) - 1, by omega⟩) =
                f ⟨4 * (L - 1) + 2, by omega⟩ := by
              have hev : Even (4 * (L - 1) + 2) := ⟨2 * (L - 1) + 1, by ring⟩
              have hs := hstep (4 * (L - 1) + 2) (by dsimp [L]; omega)
              simp only [hev, ↓reduceIte] at hs
              have hfin : (⟨4 * (L - 1) + 2 + 1, by omega⟩ : Fin (2 * (2 * l))) =
                  ⟨2 * (2 * l) - 1, by omega⟩ := Fin.ext (by dsimp [L]; omega)
              rw [hfin] at hs; rw [hs, type2Neighbor_type2Neighbor]
            have ht1_1 : type1Neighbor? s₁ s₂ (f ⟨4 * (L - 1) + 2, by omega⟩) =
                some (f ⟨4 * (L - 1) + 1, by omega⟩) := by
              have hodd : ¬Even (4 * (L - 1) + 1) := by intro ⟨q, hq⟩; omega
              have hs := hstep (4 * (L - 1) + 1) (by dsimp [L]; omega)
              simp only [hodd, ↓reduceIte] at hs
              rw [type1Neighbor?_symm] at hs; exact hs
            have ht2_2 : type2Neighbor (f ⟨4 * (L - 1) + 1, by omega⟩) =
                f ⟨4 * (L - 1), by omega⟩ := by
              have hev : Even (4 * (L - 1)) := ⟨2 * (L - 1), by ring⟩
              have hs := hstep (4 * (L - 1)) (by dsimp [L]; omega)
              simp only [hev, ↓reduceIte] at hs
              rw [hs, type2Neighbor_type2Neighbor]
            rw [hej, hepred, mul_toPerm_ctVertexMu_of_right_of_t1_some s₁ s₂ hvF (ht2_1 ▸ ht1_1),
              ht2_2]
          · have hvL : (f ⟨2 * (2 * l + 1) - 1, by omega⟩).isLeft = true := by
              rw [hisL_fin]; simp [show (2 * (2 * l + 1) - 1) % 4 = 1 by omega]
            have ht2 : type2Neighbor (f ⟨2 * (2 * l + 1) - 1, by omega⟩) =
                f ⟨4 * (L - 1), by omega⟩ := by
              have hev : Even (4 * (L - 1)) := ⟨2 * (L - 1), by ring⟩
              have hs := hstep (4 * (L - 1)) (by dsimp [L]; omega)
              simp only [hev, ↓reduceIte] at hs
              have hfin : (⟨4 * (L - 1) + 1, by omega⟩ : Fin (2 * (2 * l + 1))) =
                  ⟨2 * (2 * l + 1) - 1, by omega⟩ := Fin.ext (by dsimp [L]; omega)
              rw [hfin] at hs; rw [hs, type2Neighbor_type2Neighbor]
            rw [hej, hepred, mul_toPerm_ctVertexMu_of_left_of_t1_none s₁ s₂ hvL hlast, ht2]
        · by_cases h3 : j.1 = L + 1
          · have hej : e j = ctVertexMu s₁ s₂ (f ⟨4 * (M - (L + 1)) + 2, by omega⟩) := by
              have hfin : (⟨4 * (M - j.1) + 2, by omega⟩ : Fin (2 * M)) =
                  ⟨4 * (M - (L + 1)) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [he_gt (by omega), hfin]
            have hepred : e ⟨(j.1 + M) % (M + 1), Nat.mod_lt _ (by omega)⟩ =
                ctVertexMu s₁ s₂ (f ⟨2 * M - 1, by omega⟩) := by
              have hmod : (j.1 + M) % (M + 1) = L := by
                rw [show j.1 + M = L + (M + 1) by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
              rw [he_eq (by dsimp; omega)]
            have hvF : (f ⟨4 * (M - (L + 1)) + 2, by omega⟩).isLeft = false := by
              rw [hisL_fin]; simp [show (4 * (M - (L + 1)) + 2) % 4 = 2 by omega]
            have ht2_1 : type2Neighbor (f ⟨4 * (M - (L + 1)) + 2, by omega⟩) =
                f ⟨4 * (M - (L + 1)) + 3, by omega⟩ := by
              have hev : Even (4 * (M - (L + 1)) + 2) := ⟨2 * (M - (L + 1)) + 1, by ring⟩
              have hs := hstep (4 * (M - (L + 1)) + 2) (by dsimp [L] at hj h3 ⊢; omega)
              simp only [hev, ↓reduceIte] at hs; exact hs.symm
            rcases Nat.even_or_odd' M with ⟨l, rfl | rfl⟩
            · have hfin : (⟨4 * (2 * l - (L + 1)) + 3, by omega⟩ : Fin (2 * (2 * l))) =
                  ⟨2 * (2 * l) - 1, by omega⟩ := Fin.ext (by dsimp [L] at hj h3 ⊢; omega)
              rw [hfin] at ht2_1
              rw [hej, hepred, mul_toPerm_ctVertexMu_of_right_of_t1_none s₁ s₂ hvF (ht2_1 ▸ hlast),
                ht2_1]
            · have ht1_1 :
                  type1Neighbor? s₁ s₂ (f ⟨4 * (2 * l + 1 - (L + 1)) + 3, by omega⟩) =
                    some (f ⟨4 * l, by omega⟩) := by
                have hodd : ¬Even (4 * (2 * l + 1 - (L + 1)) + 3) := by intro ⟨q, hq⟩; omega
                have hs := hstep (4 * (2 * l + 1 - (L + 1)) + 3)
                  (by dsimp [L] at hj h3 ⊢; omega)
                simp only [hodd, ↓reduceIte] at hs
                have hfin :
                    (⟨4 * (2 * l + 1 - (L + 1)) + 3 + 1, by omega⟩ : Fin (2 * (2 * l + 1))) =
                      ⟨4 * l, by omega⟩ := Fin.ext (by dsimp [L] at hj h3 ⊢; omega)
                rwa [hfin] at hs
              have ht2_2 : type2Neighbor (f ⟨4 * l, by omega⟩) =
                  f ⟨2 * (2 * l + 1) - 1, by omega⟩ := by
                have hev : Even (4 * l) := ⟨2 * l, by ring⟩
                have hs := hstep (4 * l) (by omega); simp only [hev, ↓reduceIte] at hs
                have hfin : (⟨4 * l + 1, by omega⟩ : Fin (2 * (2 * l + 1))) =
                    ⟨2 * (2 * l + 1) - 1, by omega⟩ := Fin.ext (by simp; omega)
                rw [hfin] at hs; exact hs.symm
              rw [hej, hepred, mul_toPerm_ctVertexMu_of_right_of_t1_some s₁ s₂ hvF (ht2_1 ▸ ht1_1),
                ht2_2]
          · let s := M - j.1
            have hmod : (j.1 + M) % (M + 1) = j.1 - 1 := by
              rw [show j.1 + M = (j.1 - 1) + (M + 1) by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            have hej : e j = ctVertexMu s₁ s₂ (fNat (4 * s + 2)) := by
              rw [he_gt (by omega), hfNat_lt (by dsimp [L] at h1 h2 h3; omega)]
            have hepred : e ⟨(j.1 + M) % (M + 1), Nat.mod_lt _ (by omega)⟩ =
                ctVertexMu s₁ s₂ (fNat (4 * (s + 1) + 2)) := by
              rw [he_gt (by dsimp; omega), hfNat_lt (by dsimp [L] at h1 h2 h3; omega)]
              congr 2; exact Fin.ext (by dsimp [s]; omega)
            rw [hej, hepred]
            exact walk_step_forward_four_nat fNat hisL hstep_nat
              (by dsimp [s, L] at h1 h2 h3 ⊢; omega)
  obtain ⟨horb, hper, hmin⟩ := fin_cycle_backward_props (by omega) _ e he_inj he_step
  have hfin : (componentZSet s₁ s₂ C).Finite := he_range ▸ Set.finite_range e
  have hcard : (componentZSet s₁ s₂ C).ncard = M + 1 := by
    rw [← he_range, Set.ncard_range_of_injective he_inj, Nat.card_fin]
  refine ⟨hfin, hcard, ⟨e ⟨0, by omega⟩, he_range ▸ Set.mem_range_self _, horb.trans he_range⟩, ?_⟩
  rw [orderOf_eq_iff (by omega)]
  refine ⟨?_, ?_⟩
  · ext z; rw [Perm.one_apply]
    by_cases hz : z ∈ componentZSet s₁ s₂ C
    · rw [componentPermInt_pow_apply_of_mem s₁ s₂ C (M + 1) hz]
      exact hper z (he_range.symm ▸ hz)
    · exact componentPermInt_pow_apply_of_notMem s₁ s₂ C (M + 1) hz
  · intro k hkl hk0 heq
    have hx0 : e ⟨0, by omega⟩ ∈ componentZSet s₁ s₂ C := he_range ▸ Set.mem_range_self _
    have h1 := congrArg (fun π : Perm ℤ ↦ π (e ⟨0, by omega⟩)) heq
    rw [componentPermInt_pow_apply_of_mem s₁ s₂ C k hx0, Perm.one_apply] at h1
    exact hmin k hk0 hkl h1

/-- **Theorem 1, Case 2a (`\ref{t1}`)**: A finite path of $n = 4l$ vertices (`2 ≤ 4l`) in
$\Gamma(\tau_1, \tau_2)$ induces a single orbit of `s₁.toPerm * s₂.toPerm` of length $2l + 1$ on
`componentZSet s₁ s₂ C`, and `componentPermInt s₁ s₂ C` has order $2l + 1$. -/
theorem finitePath_four_mul_orbit_structure (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) (l : ℕ)
    (hn : 2 ≤ 4 * l ∧ Even (4 * l))
    (hC : IsFinitePathParam s₁ s₂ C (4 * l) hn) :
    (componentZSet s₁ s₂ C).Finite ∧
    (componentZSet s₁ s₂ C).ncard = 2 * l + 1 ∧
    (∃ x ∈ componentZSet s₁ s₂ C,
      MulAction.orbit (Subgroup.zpowers (s₁.toPerm * s₂.toPerm)) x = componentZSet s₁ s₂ C) ∧
    orderOf (componentPermInt s₁ s₂ C) = 2 * l + 1 := by
  obtain ⟨f, hinj, hrange, h0, hlast, h4, hstep⟩ := hC
  let f₀ : Fin (2 * (2 * l)) → CTVertex := fun i ↦ f ⟨i.1, by omega⟩
  have hfin_eq : ∀ {i : ℕ} (hi1 : i < 2 * (2 * l)) (hi2 : i < 4 * l),
      f₀ ⟨i, hi1⟩ = f ⟨i, hi2⟩ := fun _ _ ↦ rfl
  refine finitePath_even_orbit_structure_of_left s₁ s₂ C (2 * l) (by omega) f₀
    (fun i j hij ↦ by
      have := Fin.ext_iff.mp (hinj hij); dsimp at this; exact Fin.ext this)
    (by
      rw [← hrange]; ext w; simp only [Set.mem_range, f₀]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i.1, by omega⟩, hi⟩, fun ⟨i, hi⟩ ↦ ⟨⟨i.1, by omega⟩, hi⟩⟩)
    h0
    (by convert hlast using 3; exact Fin.ext (by dsimp; omega))
    (h4 ⟨l, by ring⟩)
    (fun i hi ↦ by
      have hs := hstep i (by omega)
      by_cases he : Even i
      · simp only [he, ↓reduceIte] at hs ⊢; rw [hfin_eq, hfin_eq]; exact hs
      · simp only [he, ↓reduceIte] at hs ⊢; rw [hfin_eq, hfin_eq]; exact hs)

/-- **Theorem 1, Case 2b (`\ref{t1}`)**: A finite path of $n = 4l + 2$ vertices in
$\Gamma(\tau_1, \tau_2)$ induces a single orbit of `s₁.toPerm * s₂.toPerm` of length $2l + 2$ on
`componentZSet s₁ s₂ C`, and `componentPermInt s₁ s₂ C` has order $2l + 2$. -/
theorem finitePath_four_mul_add_two_orbit_structure (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) (l : ℕ)
    (hn : 2 ≤ 4 * l + 2 ∧ Even (4 * l + 2))
    (hC : IsFinitePathParam s₁ s₂ C (4 * l + 2) hn) :
    (componentZSet s₁ s₂ C).Finite ∧
    (componentZSet s₁ s₂ C).ncard = 2 * l + 2 ∧
    (∃ x ∈ componentZSet s₁ s₂ C,
      MulAction.orbit (Subgroup.zpowers (s₁.toPerm * s₂.toPerm)) x = componentZSet s₁ s₂ C) ∧
    orderOf (componentPermInt s₁ s₂ C) = 2 * l + 2 := by
  obtain ⟨f, hinj, hrange, h0, hlast, _, hstep⟩ := hC
  let f₀ : Fin (2 * (2 * l + 1)) → CTVertex := fun i ↦ f ⟨i.1, by omega⟩
  have hfin_eq : ∀ {i : ℕ} (hi1 : i < 2 * (2 * l + 1)) (hi2 : i < 4 * l + 2),
      f₀ ⟨i, hi1⟩ = f ⟨i, hi2⟩ := fun _ _ ↦ rfl
  have hf₀_inj : Function.Injective f₀ := fun i j hij ↦ by
    have := Fin.ext_iff.mp (hinj hij); dsimp at this; exact Fin.ext this
  have hf₀_range : Set.range f₀ = C.supp := by
    rw [← hrange]; ext w; simp only [Set.mem_range, f₀]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i.1, by omega⟩, hi⟩, fun ⟨i, hi⟩ ↦ ⟨⟨i.1, by omega⟩, hi⟩⟩
  have hf₀_last : type1Neighbor? s₁ s₂ (f₀ ⟨2 * (2 * l + 1) - 1, by omega⟩) = none := by
    convert hlast using 3; exact Fin.ext (by dsimp; omega)
  have hf₀_step : ∀ (i : ℕ) (hi : i + 1 < 2 * (2 * l + 1)),
      if Even i then f₀ ⟨i + 1, hi⟩ = type2Neighbor (f₀ ⟨i, by omega⟩)
      else type1Neighbor? s₁ s₂ (f₀ ⟨i, by omega⟩) = some (f₀ ⟨i + 1, hi⟩) := by
    intro i hi
    have hs := hstep i (by omega)
    by_cases he : Even i
    · simp only [he, ↓reduceIte] at hs ⊢; rw [hfin_eq, hfin_eq]; exact hs
    · simp only [he, ↓reduceIte] at hs ⊢; rw [hfin_eq, hfin_eq]; exact hs
  by_cases hf0 : (f₀ ⟨0, by omega⟩).isLeft = true
  · exact finitePath_even_orbit_structure_of_left s₁ s₂ C (2 * l + 1) (by omega)
      f₀ hf₀_inj hf₀_range h0 hf₀_last hf0 hf₀_step
  · have hf0F : (f₀ ⟨0, by omega⟩).isLeft = false := Bool.eq_false_iff.mpr hf0
    let f' : Fin (2 * (2 * l + 1)) → CTVertex := fun i ↦ (f₀ i).swap
    let C' := (ctGraph s₂ s₁).connectedComponentMk (f' ⟨0, by omega⟩)
    have hC'_supp : C'.supp = CTVertex.swap '' C.supp :=
      component_swap_supp (hf₀_range ▸ Set.mem_range_self _)
    have hZ : componentZSet s₂ s₁ C' = componentZSet s₁ s₂ C := by
      rw [componentZSet_def, hC'_supp, ← Set.image_comp]
      ext z; simp [componentZSet_def]
    have hmul_inv : s₂.toPerm * s₁.toPerm = (s₁.toPerm * s₂.toPerm)⁻¹ := by
      rw [mul_inv_rev, ClassTranspositionSpec.toPerm_inv, ClassTranspositionSpec.toPerm_inv]
    obtain ⟨hfin', hcard', ⟨x, hx', horb'⟩, hord'⟩ :=
      finitePath_even_orbit_structure_of_left s₂ s₁ C' (2 * l + 1) (by omega) f'
        (fun i j hij ↦ hf₀_inj (CTVertex.swap_injective hij))
        (by rw [hC'_supp, ← hf₀_range]; ext w; simp [f', Set.mem_image])
        (by dsimp [f', f₀]; rw [type1Neighbor?_swap]; exact congrArg _ h0)
        (by simp [f', type1Neighbor?_swap, hf₀_last])
        (by dsimp [f']; rw [CTVertex.isLeft_swap]; exact congrArg (!·) hf0F)
        (fun i hi ↦ by
          have hs := hf₀_step i hi
          by_cases he : Even i
          · simp only [he, ↓reduceIte] at hs ⊢; simp [f', hs, type2Neighbor_swap]
          · simp only [he, ↓reduceIte] at hs ⊢; simp [f', type1Neighbor?_swap, hs])
    refine ⟨hZ ▸ hfin', hZ ▸ hcard', ⟨x, hZ ▸ hx', ?_⟩, ?_⟩
    · rw [hmul_inv, Subgroup.zpowers_inv, hZ] at horb'; exact horb'
    · rw [componentPermInt_swap s₁ s₂ hC'_supp, orderOf_inv] at hord'; exact hord'

/-- Combined orbit and order structure for any even finite path of $n$ vertices (`2 ≤ n`). -/
theorem finitePath_orbit_structure (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) (n : ℕ) (hn : 2 ≤ n ∧ Even n)
    (hC : IsFinitePathParam s₁ s₂ C n hn) :
    (componentZSet s₁ s₂ C).Finite ∧
    (componentZSet s₁ s₂ C).ncard = n / 2 + 1 ∧
    (∃ x ∈ componentZSet s₁ s₂ C,
      MulAction.orbit (Subgroup.zpowers (s₁.toPerm * s₂.toPerm)) x = componentZSet s₁ s₂ C) ∧
    orderOf (componentPermInt s₁ s₂ C) = n / 2 + 1 := by
  rcases Nat.even_or_odd' (n / 2) with ⟨l, hl | hl⟩
  · have hn_eq : n = 4 * l := by obtain ⟨m, hm⟩ := hn.2; omega
    subst hn_eq
    have hcard : (4 * l) / 2 + 1 = 2 * l + 1 := by omega
    rw [hcard]
    exact finitePath_four_mul_orbit_structure s₁ s₂ C l hn hC
  · have hn_eq : n = 4 * l + 2 := by obtain ⟨m, hm⟩ := hn.2; omega
    subst hn_eq
    have hcard : (4 * l + 2) / 2 + 1 = 2 * l + 2 := by omega
    rw [hcard]
    exact finitePath_four_mul_add_two_orbit_structure s₁ s₂ C l hn hC

/-- **Theorem 1, Case 3 (`\ref{t1}`)**: A bi-infinite path in $\Gamma(\tau_1, \tau_2)$ decomposes
`componentZSet s₁ s₂ C` into two disjoint infinite $\mathbb{Z}$-orbits of `s₁.toPerm * s₂.toPerm`,
and `componentPermInt s₁ s₂ C` has infinite order (`orderOf = 0`). -/
theorem biInfinitePath_orbit_structure (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent)
    (hC : IsBiInfinitePathParam s₁ s₂ C) :
    (componentZSet s₁ s₂ C).Infinite ∧
    (∃ O₁ O₂ : Set ℤ,
      Disjoint O₁ O₂ ∧
      O₁ ∪ O₂ = componentZSet s₁ s₂ C ∧
      O₁.Infinite ∧ O₂.Infinite ∧
      (∃ x₁ ∈ O₁,
        Function.Injective (fun n : ℤ ↦ ((s₁.toPerm * s₂.toPerm) ^ n) x₁) ∧
        MulAction.orbit (Subgroup.zpowers (s₁.toPerm * s₂.toPerm)) x₁ = O₁) ∧
      (∃ x₂ ∈ O₂,
        Function.Injective (fun n : ℤ ↦ ((s₁.toPerm * s₂.toPerm) ^ n) x₂) ∧
        MulAction.orbit (Subgroup.zpowers (s₁.toPerm * s₂.toPerm)) x₂ = O₂)) ∧
    orderOf (componentPermInt s₁ s₂ C) = 0 := by
  obtain ⟨f, hinj, hrange, hf0, hstep⟩ := hC
  have hisL : ∀ i : ℤ, (f i).isLeft = decide (i % 4 < 2) := by
    intro i
    induction i using Int.induction_on with
    | zero => simpa using hf0
    | succ k ih =>
      have hs := hstep (k : ℤ)
      by_cases he : Even (k : ℤ)
      · simp only [he, ↓reduceIte] at hs; rw [hs, isLeft_type2Neighbor, ih]
        obtain ⟨q, hq⟩ := he; have : (k : ℤ) % 4 = 0 ∨ (k : ℤ) % 4 = 2 := by omega
        rcases this with hm | hm <;>
          simp [hm, show ((k : ℤ) + 1) % 4 = (k : ℤ) % 4 + 1 by omega]
      · simp only [he, ↓reduceIte] at hs; rw [type1Neighbor?_isLeft hs, ih]
        obtain ⟨q, hq⟩ := Int.not_even_iff_odd.mp he
        have : (k : ℤ) % 4 = 1 ∨ (k : ℤ) % 4 = 3 := by omega
        rcases this with hm | hm <;>
          simp [hm, show ((k : ℤ) + 1) % 4 = ((k : ℤ) % 4 + 1) % 4 by omega]
    | pred k ih =>
      have hs := hstep (-(k : ℤ) - 1); rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at hs
      by_cases he : Even (-(k : ℤ) - 1)
      · simp only [he, ↓reduceIte] at hs
        have hL : (f (-(k : ℤ) - 1)).isLeft = (f (-(k : ℤ))).isLeft := by
          rw [hs, isLeft_type2Neighbor]
        rw [hL, ih]; obtain ⟨q, hq⟩ := he
        have : (-(k : ℤ) - 1) % 4 = 0 ∨ (-(k : ℤ) - 1) % 4 = 2 := by omega
        rcases this with hm | hm <;>
          simp [hm, show (-(k : ℤ)) % 4 = (-(k : ℤ) - 1) % 4 + 1 by omega]
      · simp only [he, ↓reduceIte] at hs
        have hL := type1Neighbor?_isLeft hs
        have hL' : (f (-(k : ℤ) - 1)).isLeft = !(f (-(k : ℤ))).isLeft := by
          rw [hL]; cases (f (-(k : ℤ) - 1)).isLeft <;> rfl
        rw [hL', ih]; obtain ⟨q, hq⟩ := Int.not_even_iff_odd.mp he
        have : (-(k : ℤ) - 1) % 4 = 1 ∨ (-(k : ℤ) - 1) % 4 = 3 := by omega
        rcases this with hm | hm <;>
          simp [hm, show (-(k : ℤ)) % 4 = ((-(k : ℤ) - 1) % 4 + 1) % 4 by omega]
  have hshift_step : ∀ (b : ℤ) (hb : Even b) (k : ℕ),
      if Even k then f (b + ((k + 1 : ℕ) : ℤ)) = type2Neighbor (f (b + (k : ℤ)))
      else type1Neighbor? s₁ s₂ (f (b + (k : ℤ))) = some (f (b + ((k + 1 : ℕ) : ℤ))) := by
    intro b hb k
    have hs := hstep (b + (k : ℤ))
    have hadd : b + (k : ℤ) + 1 = b + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    have hev : Even (b + (k : ℤ)) ↔ Even k := by
      rw [Int.even_add, iff_true_left hb, Int.even_natCast]
    by_cases he : Even k
    · have he' : Even (b + (k : ℤ)) := hev.mpr he
      simpa only [he, he', ↓reduceIte, hadd] using hs
    · have he' : ¬Even (b + (k : ℤ)) := fun h ↦ he (hev.mp h)
      simpa only [he, he', ↓reduceIte, hadd] using hs
  have hmu_even_inj : Function.Injective (fun m : ℤ ↦ ctVertexMu s₁ s₂ (f (2 * m))) := by
    intro m₁ m₂ heq; by_contra hne
    have hne_v : f (2 * m₁) ≠ f (2 * m₂) := fun h ↦ hne (by have := hinj h; omega)
    have ht1 := type1Neighbor?_eq_some_of_ctVertexMu_eq hne_v heq
    have hodd : ¬Even (2 * m₁ - 1) := by intro ⟨q, hq⟩; omega
    have hs := hstep (2 * m₁ - 1); simp only [hodd, ↓reduceIte, sub_add_cancel] at hs
    rw [type1Neighbor?_symm, ht1, Option.some.injEq] at hs
    have := hinj hs; omega
  let e₁ : ℤ → ℤ := fun r ↦ ctVertexMu s₁ s₂ (f (4 * r))
  let e₂ : ℤ → ℤ := fun r ↦ ctVertexMu s₁ s₂ (f (4 * r + 2))
  have he₁_inj : Function.Injective e₁ := fun r₁ r₂ h ↦ by
    dsimp [e₁] at h
    rw [show 4 * r₁ = 2 * (2 * r₁) by omega, show 4 * r₂ = 2 * (2 * r₂) by omega] at h
    have := hmu_even_inj (a₁ := 2 * r₁) (a₂ := 2 * r₂) h; omega
  have he₂_inj : Function.Injective e₂ := fun r₁ r₂ h ↦ by
    dsimp [e₂] at h
    rw [show 4 * r₁ + 2 = 2 * (2 * r₁ + 1) by omega,
      show 4 * r₂ + 2 = 2 * (2 * r₂ + 1) by omega] at h
    have := hmu_even_inj (a₁ := 2 * r₁ + 1) (a₂ := 2 * r₂ + 1) h; omega
  have hdisj : Disjoint (Set.range e₁) (Set.range e₂) := by
    rw [Set.disjoint_left]; rintro _ ⟨r₁, rfl⟩ ⟨r₂, h⟩
    dsimp [e₁, e₂] at h
    rw [show 4 * r₁ = 2 * (2 * r₁) by omega, show 4 * r₂ + 2 = 2 * (2 * r₂ + 1) by omega] at h
    have := hmu_even_inj (a₁ := 2 * r₁) (a₂ := 2 * r₂ + 1) h.symm; omega
  have hunion : Set.range e₁ ∪ Set.range e₂ = componentZSet s₁ s₂ C := by
    rw [componentZSet_def, ← hrange, ← Set.range_comp]
    ext z; simp only [Set.mem_union, Set.mem_range, Function.comp_apply, e₁, e₂]
    constructor
    · rintro (⟨r, rfl⟩ | ⟨r, rfl⟩)
      · exact ⟨4 * r, rfl⟩
      · exact ⟨4 * r + 2, rfl⟩
    · rintro ⟨i, rfl⟩
      rcases Int.even_or_odd' i with ⟨m, rfl | rfl⟩
      · rcases Int.even_or_odd' m with ⟨r, rfl | rfl⟩
        · left; exact ⟨r, by ring_nf⟩
        · right; exact ⟨r, by ring_nf⟩
      · have hodd : ¬Even (2 * m + 1) := by intro ⟨q, hq⟩; omega
        have hs := hstep (2 * m + 1); simp only [hodd, ↓reduceIte] at hs
        rw [type1Neighbor?_ctVertexMu hs]
        rcases Int.even_or_odd' m with ⟨r, rfl | rfl⟩
        · right; exact ⟨r, by ring_nf⟩
        · left; exact ⟨r + 1, by ring_nf⟩
  have he₁_step : ∀ r : ℤ, (s₁.toPerm * s₂.toPerm) (e₁ r) = e₁ (r - 1) := by
    intro r
    let g : ℕ → CTVertex := fun k ↦ f (4 * (r - 1) + (k : ℤ))
    have hg0 : (g 0).isLeft = true := by
      dsimp [g]; rw [hisL]; simp
    have hb_even : Even (4 * (r - 1)) := ⟨2 * (r - 1), by ring⟩
    have hstep_g : ∀ k < 4,
        if Even k then g (k + 1) = type2Neighbor (g k)
        else type1Neighbor? s₁ s₂ (g k) = some (g (k + 1)) := fun k _ ↦ hshift_step _ hb_even k
    have hb := walk_step_backward_four_nat (N := 4) (r := 0) g
      (walk_isLeft_nat g hg0 hstep_g) hstep_g (by omega)
    dsimp [g, e₁] at hb ⊢
    rwa [show 4 * (r - 1) + 4 = 4 * r by ring, show 4 * (r - 1) + 0 = 4 * (r - 1) by ring] at hb
  have he₂_step : ∀ r : ℤ, (s₁.toPerm * s₂.toPerm) (e₂ r) = e₂ (r + 1) := by
    intro r
    let g : ℕ → CTVertex := fun k ↦ f (4 * r + (k : ℤ))
    have hg0 : (g 0).isLeft = true := by
      dsimp [g]; rw [hisL]; simp
    have hb_even : Even (4 * r) := ⟨2 * r, by ring⟩
    have hstep_g : ∀ k < 6,
        if Even k then g (k + 1) = type2Neighbor (g k)
        else type1Neighbor? s₁ s₂ (g k) = some (g (k + 1)) := fun k _ ↦ hshift_step _ hb_even k
    have hf := walk_step_forward_four_nat (N := 6) (r := 0) g
      (walk_isLeft_nat g hg0 hstep_g) hstep_g (by omega)
    dsimp [g, e₂] at hf ⊢
    rwa [show 4 * r + 6 = 4 * (r + 1) + 2 by ring] at hf
  obtain ⟨hinj₁, horb₁, hmin₁⟩ := int_line_backward_props _ e₁ he₁_inj he₁_step
  obtain ⟨hinj₂, horb₂, _⟩ := int_line_forward_props _ e₂ he₂_inj he₂_step
  have hinf₁ : (Set.range e₁).Infinite := Set.infinite_range_of_injective he₁_inj
  have hinf₂ : (Set.range e₂).Infinite := Set.infinite_range_of_injective he₂_inj
  refine ⟨hunion ▸ hinf₁.mono Set.subset_union_left, ?_, ?_⟩
  · exact ⟨Set.range e₁, Set.range e₂, hdisj, hunion, hinf₁, hinf₂,
      ⟨e₁ 0, Set.mem_range_self 0, hinj₁, horb₁⟩,
      ⟨e₂ 0, Set.mem_range_self 0, hinj₂, horb₂⟩⟩
  · rw [orderOf_eq_zero_iff, isOfFinOrder_iff_pow_eq_one]
    rintro ⟨k, hk0, hpow⟩
    have hx₁ : e₁ 0 ∈ componentZSet s₁ s₂ C := hunion ▸ Or.inl (Set.mem_range_self 0)
    have h1 := congrArg (fun π : Perm ℤ ↦ π (e₁ 0)) hpow
    rw [componentPermInt_pow_apply_of_mem s₁ s₂ C k hx₁, Perm.one_apply] at h1
    exact hmin₁ k hk0 h1

private lemma rayPath_orbit_structure_of_left (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent)
    (f : ℕ → CTVertex) (hinj : Function.Injective f) (hrange : Set.range f = C.supp)
    (h0 : type1Neighbor? s₁ s₂ (f 0) = none) (hf0 : (f 0).isLeft = true)
    (hstep : ∀ i : ℕ, if Even i then f (i + 1) = type2Neighbor (f i)
      else type1Neighbor? s₁ s₂ (f i) = some (f (i + 1))) :
    (componentZSet s₁ s₂ C).Infinite ∧
    (∃ x ∈ componentZSet s₁ s₂ C,
      Function.Injective (fun n : ℤ ↦ ((s₁.toPerm * s₂.toPerm) ^ n) x) ∧
      MulAction.orbit (Subgroup.zpowers (s₁.toPerm * s₂.toPerm)) x = componentZSet s₁ s₂ C) ∧
    orderOf (componentPermInt s₁ s₂ C) = 0 := by
  have hisL : ∀ i : ℕ, (f i).isLeft = decide (i % 4 < 2) := fun i ↦
    walk_isLeft_nat f hf0 (fun k _ ↦ hstep k) i le_rfl
  have hmu_even_inj : Function.Injective (fun m : ℕ ↦ ctVertexMu s₁ s₂ (f (2 * m))) := by
    intro m₁ m₂ heq
    have hinj' := walk_even_mu_injOn_nat (N := 2 * (m₁ + m₂)) f
      (fun a _ b _ h ↦ hinj h) h0 (fun k _ ↦ hstep k)
    exact hinj' (by simp) (by simp) heq
  let e : ℤ → ℤ := fun n ↦
    if 0 ≤ n then ctVertexMu s₁ s₂ (f (4 * n.toNat))
    else ctVertexMu s₁ s₂ (f (4 * (-n - 1).toNat + 2))
  have he_nonneg : ∀ r : ℕ, e (r : ℤ) = ctVertexMu s₁ s₂ (f (4 * r)) := by
    intro r; simp [e]
  have he_neg : ∀ r : ℕ, e (-(r : ℤ) - 1) = ctVertexMu s₁ s₂ (f (4 * r + 2)) := by
    intro r
    dsimp [e]
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
    congr 2; omega
  have he_inj : Function.Injective e := by
    intro n₁ n₂ heq
    by_cases h1 : 0 ≤ n₁ <;> by_cases h2 : 0 ≤ n₂
    · obtain ⟨r₁, rfl⟩ := Int.eq_ofNat_of_zero_le h1
      obtain ⟨r₂, rfl⟩ := Int.eq_ofNat_of_zero_le h2
      rw [he_nonneg, he_nonneg] at heq
      rw [show 4 * r₁ = 2 * (2 * r₁) by omega, show 4 * r₂ = 2 * (2 * r₂) by omega] at heq
      have := hmu_even_inj (a₁ := 2 * r₁) (a₂ := 2 * r₂) heq; omega
    · obtain ⟨r₁, rfl⟩ := Int.eq_ofNat_of_zero_le h1
      obtain ⟨r₂, hr₂⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n₂ - 1 by omega)
      have hn₂ : n₂ = -(r₂ : ℤ) - 1 := by omega
      rw [hn₂, he_nonneg, he_neg] at heq
      rw [show 4 * r₁ = 2 * (2 * r₁) by omega, show 4 * r₂ + 2 = 2 * (2 * r₂ + 1) by omega] at heq
      have := hmu_even_inj (a₁ := 2 * r₁) (a₂ := 2 * r₂ + 1) heq; omega
    · obtain ⟨r₁, hr₁⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n₁ - 1 by omega)
      obtain ⟨r₂, rfl⟩ := Int.eq_ofNat_of_zero_le h2
      have hn₁ : n₁ = -(r₁ : ℤ) - 1 := by omega
      rw [hn₁, he_neg, he_nonneg] at heq
      rw [show 4 * r₁ + 2 = 2 * (2 * r₁ + 1) by omega, show 4 * r₂ = 2 * (2 * r₂) by omega] at heq
      have := hmu_even_inj (a₁ := 2 * r₁ + 1) (a₂ := 2 * r₂) heq; omega
    · obtain ⟨r₁, hr₁⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n₁ - 1 by omega)
      obtain ⟨r₂, hr₂⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n₂ - 1 by omega)
      have hn₁ : n₁ = -(r₁ : ℤ) - 1 := by omega
      have hn₂ : n₂ = -(r₂ : ℤ) - 1 := by omega
      rw [hn₁, hn₂, he_neg, he_neg] at heq
      rw [show 4 * r₁ + 2 = 2 * (2 * r₁ + 1) by omega,
        show 4 * r₂ + 2 = 2 * (2 * r₂ + 1) by omega] at heq
      have := hmu_even_inj (a₁ := 2 * r₁ + 1) (a₂ := 2 * r₂ + 1) heq; omega
  have he_range : Set.range e = componentZSet s₁ s₂ C := by
    rw [componentZSet_def, ← hrange, ← Set.range_comp]
    ext z; simp only [Set.mem_range, Function.comp_apply]
    constructor
    · rintro ⟨n, rfl⟩
      by_cases h1 : 0 ≤ n
      · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le h1
        rw [he_nonneg]; exact ⟨4 * r, rfl⟩
      · obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n - 1 by omega)
        have hn : n = -(r : ℤ) - 1 := by omega
        rw [hn, he_neg]; exact ⟨4 * r + 2, rfl⟩
    · rintro ⟨i, rfl⟩
      rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
      · rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
        · exact ⟨(r : ℤ), by rw [he_nonneg]; congr 2; ring⟩
        · exact ⟨-(r : ℤ) - 1, by rw [he_neg]; congr 2; ring⟩
      · have hodd : ¬Even (2 * m + 1) := by intro ⟨q, hq⟩; omega
        have hs := hstep (2 * m + 1)
        simp only [hodd, ↓reduceIte] at hs
        rw [type1Neighbor?_ctVertexMu hs]
        rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
        · exact ⟨-(r : ℤ) - 1, by rw [he_neg]; congr 2; omega⟩
        · exact ⟨((r + 1 : ℕ) : ℤ), by rw [he_nonneg]; congr 2; omega⟩
  have he_step : ∀ n : ℤ, (s₁.toPerm * s₂.toPerm) (e n) = e (n - 1) := by
    intro n
    by_cases h1 : 0 ≤ n
    · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le h1
      cases r with
      | zero =>
        have hsub : ((0 : ℕ) : ℤ) - 1 = -(0 : ℕ) - 1 := by ring
        rw [he_nonneg, hsub, he_neg, mul_toPerm_ctVertexMu_of_left_of_t1_none s₁ s₂ hf0 h0]
        have hs0 := hstep 0; simp only [Even.zero, ↓reduceIte] at hs0
        have hs1 := hstep 1; simp only [Nat.not_even_one, ↓reduceIte] at hs1
        rw [← hs0, type1Neighbor?_ctVertexMu hs1]
      | succ r =>
        have hsub : ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) := by push_cast; ring
        rw [he_nonneg, hsub, he_nonneg]
        exact walk_step_backward_four_nat (N := 4 * (r + 1)) f
          (fun k _ ↦ hisL k) (fun k _ ↦ hstep k) le_rfl
    · obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n - 1 by omega)
      have hn : n = -(r : ℤ) - 1 := by omega
      have hsub : -(r : ℤ) - 1 - 1 = -((r + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
      rw [hn, he_neg, hsub, he_neg]
      exact walk_step_forward_four_nat (N := 4 * (r + 1) + 2) f
        (fun k _ ↦ hisL k) (fun k _ ↦ hstep k) le_rfl
  obtain ⟨hinj_orb, horb, hmin⟩ := int_line_backward_props _ e he_inj he_step
  have hinf : (componentZSet s₁ s₂ C).Infinite :=
    he_range ▸ Set.infinite_range_of_injective he_inj
  refine ⟨hinf, ⟨e 0, he_range ▸ Set.mem_range_self 0, hinj_orb, horb.trans he_range⟩, ?_⟩
  rw [orderOf_eq_zero_iff, isOfFinOrder_iff_pow_eq_one]
  rintro ⟨k, hk0, hpow⟩
  have hx0 : e 0 ∈ componentZSet s₁ s₂ C := he_range ▸ Set.mem_range_self 0
  have h1 := congrArg (fun π : Perm ℤ ↦ π (e 0)) hpow
  rw [componentPermInt_pow_apply_of_mem s₁ s₂ C k hx0, Perm.one_apply] at h1
  exact hmin k hk0 h1

/-- **Theorem 1, Case 4 (`\ref{t1}`)**: A one-way infinite ray in $\Gamma(\tau_1, \tau_2)$ induces
a single infinite $\mathbb{Z}$-orbit of `s₁.toPerm * s₂.toPerm` on `componentZSet s₁ s₂ C`, and
`componentPermInt s₁ s₂ C` has infinite order (`orderOf = 0`). -/
theorem rayPath_orbit_structure (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent)
    (hC : IsRayPathParam s₁ s₂ C) :
    (componentZSet s₁ s₂ C).Infinite ∧
    (∃ x ∈ componentZSet s₁ s₂ C,
      Function.Injective (fun n : ℤ ↦ ((s₁.toPerm * s₂.toPerm) ^ n) x) ∧
      MulAction.orbit (Subgroup.zpowers (s₁.toPerm * s₂.toPerm)) x = componentZSet s₁ s₂ C) ∧
    orderOf (componentPermInt s₁ s₂ C) = 0 := by
  obtain ⟨f, hinj, hrange, h0, hstep⟩ := hC
  by_cases hf0 : (f 0).isLeft = true
  · exact rayPath_orbit_structure_of_left s₁ s₂ C f hinj hrange h0 hf0 hstep
  · have hf0F : (f 0).isLeft = false := Bool.eq_false_iff.mpr hf0
    let f' : ℕ → CTVertex := fun i ↦ (f i).swap
    let C' := (ctGraph s₂ s₁).connectedComponentMk (f' 0)
    have hC'_supp : C'.supp = CTVertex.swap '' C.supp :=
      component_swap_supp (hrange ▸ Set.mem_range_self 0)
    have hZ : componentZSet s₂ s₁ C' = componentZSet s₁ s₂ C := by
      rw [componentZSet_def, hC'_supp, ← Set.image_comp]
      ext z; simp [componentZSet_def]
    have hmul_inv : s₂.toPerm * s₁.toPerm = (s₁.toPerm * s₂.toPerm)⁻¹ := by
      rw [mul_inv_rev, ClassTranspositionSpec.toPerm_inv, ClassTranspositionSpec.toPerm_inv]
    obtain ⟨hinf', ⟨x, hx', hinj', horb'⟩, hord'⟩ :=
      rayPath_orbit_structure_of_left s₂ s₁ C' f'
        (fun i j hij ↦ hinj (CTVertex.swap_injective hij))
        (by rw [hC'_supp, ← hrange]; ext w; simp [f', Set.mem_image])
        (by simp [f', type1Neighbor?_swap, h0])
        (by simp [f', hf0F])
        (fun i ↦ by
          have hs := hstep i
          by_cases he : Even i
          · simp only [he, ↓reduceIte] at hs ⊢; simp [f', hs, type2Neighbor_swap]
          · simp only [he, ↓reduceIte] at hs ⊢; simp [f', type1Neighbor?_swap, hs])
    refine ⟨hZ ▸ hinf', ⟨x, hZ ▸ hx', ?_, ?_⟩, ?_⟩
    · intro n₁ n₂ heq
      dsimp only at heq
      apply neg_injective
      apply hinj'
      dsimp only
      rw [hmul_inv, inv_zpow, zpow_neg, inv_inv, inv_zpow, zpow_neg, inv_inv]
      exact heq
    · rw [hmul_inv, Subgroup.zpowers_inv, hZ] at horb'; exact horb'
    · rw [componentPermInt_swap s₁ s₂ hC'_supp, orderOf_inv] at hord'; exact hord'

/-- Order summary of `componentPermInt s₁ s₂ C` according to `componentKind s₁ s₂ C`. -/
theorem componentPermInt_orderOf_summary (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) :
    match componentKind s₁ s₂ C with
    | .finiteCycle l _ => orderOf (componentPermInt s₁ s₂ C) = l
    | .finitePath n _ => orderOf (componentPermInt s₁ s₂ C) = n / 2 + 1
    | .biInfinitePath => orderOf (componentPermInt s₁ s₂ C) = 0
    | .rayPath => orderOf (componentPermInt s₁ s₂ C) = 0 := by
  have hk := componentKind_spec s₁ s₂ C
  generalize componentKind s₁ s₂ C = kind at hk
  cases kind with
  | finiteCycle l hl => exact (finiteCycle_orbit_structure s₁ s₂ C l hl hk).2.2.2
  | finitePath n hn => exact (finitePath_orbit_structure s₁ s₂ C n hn hk).2.2.2
  | biInfinitePath => exact (biInfinitePath_orbit_structure s₁ s₂ C hk).2.2
  | rayPath => exact (rayPath_orbit_structure s₁ s₂ C hk).2.2

/-- Characterization of when `componentPermInt s₁ s₂ C = 1`: precisely for $4$-cycles ($l = 1$). -/
theorem componentPermInt_eq_one_iff_finiteCycle_one (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) :
    componentPermInt s₁ s₂ C = 1 ↔ IsFiniteCycleParam s₁ s₂ C 1 (by omega) := by
  constructor
  · intro h1
    obtain ⟨k, hk⟩ := component_classification s₁ s₂ C
    cases k with
    | finiteCycle l hl =>
      obtain ⟨_, _, _, hord⟩ := finiteCycle_orbit_structure s₁ s₂ C l hl hk
      rw [h1, orderOf_one] at hord
      subst hord; exact hk
    | finitePath n hn =>
      obtain ⟨_, _, _, hord⟩ := finitePath_orbit_structure s₁ s₂ C n hn hk
      rw [h1, orderOf_one] at hord
      omega
    | biInfinitePath =>
      obtain ⟨_, _, hord⟩ := biInfinitePath_orbit_structure s₁ s₂ C hk
      rw [h1, orderOf_one] at hord
      omega
    | rayPath =>
      obtain ⟨_, _, hord⟩ := rayPath_orbit_structure s₁ s₂ C hk
      rw [h1, orderOf_one] at hord
      omega
  · intro h1
    obtain ⟨_, _, _, hord⟩ := finiteCycle_orbit_structure s₁ s₂ C 1 (by omega) h1
    exact orderOf_eq_one_iff.mp hord

/-- Every connected component other than a $4$-cycle induces a non-identity permutation. -/
theorem componentPermInt_ne_one_of_not_finiteCycle_one (s₁ s₂ : ClassTranspositionSpec)
    {C : (ctGraph s₁ s₂).ConnectedComponent}
    (hC : ¬IsFiniteCycleParam s₁ s₂ C 1 (by omega)) :
    componentPermInt s₁ s₂ C ≠ 1 :=
  fun h1 ↦ hC ((componentPermInt_eq_one_iff_finiteCycle_one s₁ s₂ C).mp h1)

/-- Finite-order criterion for `s₁.toPerm * s₂.toPerm` in terms of uniform boundedness of component
permutation orders. -/
theorem isOfFinOrder_mul_toPerm_iff_forall_finite (s₁ s₂ : ClassTranspositionSpec) :
    IsOfFinOrder (s₁.toPerm * s₂.toPerm) ↔
      ∃ k : ℕ, 0 < k ∧ ∀ C, (componentPermInt s₁ s₂ C) ^ k = 1 := by
  rw [isOfFinOrder_iff_pow_eq_one]
  exact exists_congr fun k ↦ and_congr_right fun _ ↦
    trans_pow_eq_one_iff_forall_componentPermInt s₁ s₂ k

end Papers.arxiv_2409_13341
