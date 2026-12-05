module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungjin Im, Ravi Kumar, Shi Li, Aditya
   Petety, Manish Purohit, "Online Load and Graph Balancing for Random Order Inputs",
   arXiv:2405.07949, https://arxiv.org/abs/2405.07949, DOI:
   https://doi.org/10.1145/3626183.3659983. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07949.GenTree
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Claim 3, Bad-Permutation Lemma, and Root-Load Bounds on `T_D` and `T̃_D` (Section 4.2)

This module proves Claim 3 (`main.tex:509-514`), the Bad-Permutation Lemma (`main.tex:521-527`),
expected root load `≥ D / 4` (`main.tex:529`), and the constant-probability reverse-Markov lower
bound on `T̃_D` used to prove Theorem 3 with high probability.

## Main definitions

* `Papers.arxiv_2405_07949.IsBadPerm`, `IsBadPermHung`: Section 4.2 bad-permutation events.
* `Papers.arxiv_2405_07949.rootChildEdgesAt`: label-`d` root child edges of `T_D`.

## Main results

* `Papers.arxiv_2405_07949.detAlg_orient_half_of_bad`, `detAlg_orient_half_of_bad_hung`:
  Claim 3 (`main.tex:509-514`) on `T_D` and `T̃_D`.
* `Papers.arxiv_2405_07949.prob_first_root_edge_bad_ge_half`,
  `prob_first_root_edge_bad_hung_ge_half`: Bad-Probability Lemma (`main.tex:521-527`).
-/

namespace Papers.arxiv_2405_07949

public section

/-! ### Bad permutations and Claim 3 (`main.tex:499-514`) -/

/-- **Bad permutation** (`main.tex:499-505`) for an edge `genParentEdge v hv` of `T_D`: every
forbidden edge (the parent edge of `u = parent v hv`, and every other child edge `(u, w)` with
`ℓ(w) ≥ ℓ(v)`) arrives strictly after `genParentEdge v hv` under arrival permutation `π`. -/
@[expose] def IsBadPerm {D m : ℕ} (eEquiv : Fin m ≃ (genTreeGraph D D).edgeSet)
    (v : GenTree D D) (hv : v ≠ .root) (π : Equiv.Perm (Fin m)) : Prop :=
  ∀ e : (genTreeGraph D D).edgeSet, IsForbiddenEdge v hv e →
    π.symm (eEquiv.symm (genParentEdge v hv)) < π.symm (eEquiv.symm e)

/-- **Claim 3** (`main.tex:509-514`) on `T_D`:
for ANY fixed deterministic online algorithm `A`, conditioned on `IsBadPerm eEquiv v hv π`,
`A` orients `genParentEdge v hv` towards `parent v hv` on **exactly half** of all pairs `(ψ, π)`. -/
theorem detAlg_orient_half_of_bad {D m : ℕ}
    (eEquiv : Fin m ≃ (genTreeGraph D D).edgeSet)
    (A : DetGraphAlg (GenTree D D) m)
    (v : GenTree D D) (hv : v ≠ .root) :
    2 * Nat.card {p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) //
          IsBadPerm eEquiv v hv p.2 ∧
            (A.runOrientation eEquiv p.1 p.2).target (genParentEdge v hv) =
              GenTree.parent v hv} =
      Nat.card {p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) //
          IsBadPerm eEquiv v hv p.2} := by
  classical
  simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let u := GenTree.parent v hv
  let e0 := genParentEdge v hv
  let σV : Equiv.Perm (GenTree D D) := swapAtVertex v hv
  let σE : Equiv.Perm (Fin m) := eEquiv.symm.permCongr (edgeSwapAtVertex v hv)
  have hσV_sq : σV * σV = 1 := by
    ext x; exact swapAtVertex_invol v hv x
  have hσE_apply : ∀ i : Fin m, eEquiv (σE i) = edgeSwapAtVertex v hv (eEquiv i) := fun i => by
    simp [σE, Equiv.permCongr_apply]
  have hσE_inv : ∀ i : Fin m, σE (σE i) = i := fun i => by
    apply eEquiv.injective
    rw [hσE_apply, hσE_apply]
    by_cases hnf : ¬ IsForbiddenEdge v hv (eEquiv i)
    · have h1 := edgeSwapAtVertex_val_of_not_forbidden v hv hnf
      have hnf2 : ¬ IsForbiddenEdge v hv (edgeSwapAtVertex v hv (eEquiv i)) := by
        rcases he : eEquiv i with ⟨e, hmem⟩
        induction e using Sym2.ind with
        | _ x y =>
          have hmem' : (genTreeGraph D D).Adj x y := hmem
          have hnf' : ¬ IsForbiddenEdge v hv ⟨s(x, y), hmem'⟩ := he ▸ hnf
          have hpres := swapAtVertex_preserves_adj_and_nonforbidden v hv hmem' hnf'
          have hEq : edgeSwapAtVertex v hv ⟨s(x, y), hmem⟩ =
              ⟨s(swapAtVertex v hv x, swapAtVertex v hv y), hpres.1⟩ := by
            refine Subtype.ext ?_
            rw [← he, h1, he]; rfl
          rw [hEq]
          exact hpres.2
      refine Subtype.ext ?_
      rw [edgeSwapAtVertex_val_of_not_forbidden v hv hnf2, h1, Sym2.map_map]
      have hid : (swapAtVertex v hv ∘ swapAtVertex v hv) = id := funext (swapAtVertex_invol v hv)
      rw [hid, Sym2.map_id, id_eq]
    · have hf : IsForbiddenEdge v hv (eEquiv i) := not_not.mp hnf
      rw [edgeSwapAtVertex_of_forbidden v hv hf, edgeSwapAtVertex_of_forbidden v hv hf]
  have hσE_sq : σE * σE = 1 := Equiv.ext fun i => hσE_inv i
  let pair : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) →
      Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) := fun p => (p.1 * σV, σE * p.2)
  have hpair_invol : ∀ p, pair (pair p) = p := fun ⟨ψ, π⟩ => by
    dsimp only [pair]
    refine Prod.ext ?_ ?_
    · rw [mul_assoc, hσV_sq, mul_one]
    · rw [← mul_assoc, hσE_sq, one_mul]
  have hσE_e0 : σE (eEquiv.symm e0) = eEquiv.symm e0 := by
    apply eEquiv.injective
    rw [hσE_apply, Equiv.apply_symm_apply, edgeSwapAtVertex_self]
  have hσE_forb : ∀ e, IsForbiddenEdge v hv e → σE (eEquiv.symm e) = eEquiv.symm e := fun e hf => by
    apply eEquiv.injective
    rw [hσE_apply, Equiv.apply_symm_apply, edgeSwapAtVertex_of_forbidden v hv hf]
  have hsym_σE : σE.symm = σE :=
    Equiv.ext fun j => σE.injective (by rw [Equiv.apply_symm_apply, hσE_inv])
  have hbad_pair : ∀ π, IsBadPerm eEquiv v hv π → IsBadPerm eEquiv v hv (σE * π) := by
    intro π hbad e hf
    have hinv : (σE * π).symm = π.symm * σE := by
      refine Equiv.ext fun i => ?_
      simp [Equiv.Perm.mul_def, hsym_σE]
    rw [hinv]
    change π.symm (σE (eEquiv.symm e0)) < π.symm (σE (eEquiv.symm e))
    rw [hσE_e0, hσE_forb e hf]
    exact hbad e hf
  have htarget_swap : ∀ (ψ : Equiv.Perm (GenTree D D)) (π : Equiv.Perm (Fin m)),
      IsBadPerm eEquiv v hv π →
      (A.runOrientation eEquiv (ψ * σV) (σE * π)).target e0 =
        σV ((A.runOrientation eEquiv ψ π).target e0) := by
    intro ψ π hbad
    let t0 : Fin m := π.symm (eEquiv.symm e0)
    have ht0_pair : (σE * π).symm (eEquiv.symm e0) = t0 := by
      change π.symm (σE.symm (eEquiv.symm e0)) = t0
      rw [hsym_σE, hσE_e0]
    have hcongr : ∀ s : Fin m, s.1 ≤ t0.1 →
        Sym2.map (ψ * σV) (eEquiv ((σE * π) s)).1 = Sym2.map ψ (eEquiv (π s)).1 := by
      intro s hs
      have hnf : ¬ IsForbiddenEdge v hv (eEquiv (π s)) := by
        intro hf
        have hlt := hbad (eEquiv (π s)) hf
        simp only [Equiv.symm_apply_apply] at hlt
        exact not_lt.mpr hs hlt
      change Sym2.map (ψ ∘ σV) (eEquiv (σE (π s))).1 = _
      rw [hσE_apply, edgeSwapAtVertex_val_of_not_forbidden v hv hnf, Sym2.map_map]
      have hcomp : ((ψ ∘ σV) ∘ σV) = ψ := funext fun x => by
        simp [σV, swapAtVertex_invol]
      rw [hcomp]
    have hstep := A.stepTarget_congr eEquiv (ψ₁ := ψ * σV) (ψ₂ := ψ) (π₁ := σE * π) (π₂ := π)
      t0 hcongr
    change A.stepTarget eEquiv (ψ * σV) (σE * π) ((σE * π).symm (eEquiv.symm e0)) =
      σV (A.stepTarget eEquiv ψ π t0)
    rw [ht0_pair]
    apply (ψ * σV).injective
    rw [hstep]
    change ψ (A.stepTarget eEquiv ψ π t0) = ψ (σV (σV (A.stepTarget eEquiv ψ π t0)))
    rw [swapAtVertex_invol]
  have huv_ne : u ≠ v := by
    intro hEq
    have hdp : u.depth + 1 = v.depth := GenTree.depth_parent v hv
    rw [hEq] at hdp; omega
  have hbij : (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
        IsBadPerm eEquiv v hv p.2 ∧ (A.runOrientation eEquiv p.1 p.2).target e0 = u).card =
      (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
        IsBadPerm eEquiv v hv p.2 ∧ (A.runOrientation eEquiv p.1 p.2).target e0 = v).card := by
    refine Finset.card_bij (fun p _ => pair p) ?_ ?_ ?_
    · intro ⟨ψ, π⟩ hp
      obtain ⟨hbad, htarg⟩ := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad_pair π hbad, ?_⟩
      rw [htarget_swap ψ π hbad, htarg]
      exact (swapAtVertex_self_and_parent v hv).2
    · intro p₁ _ p₂ _ hEq
      have := congrArg pair hEq
      rwa [hpair_invol, hpair_invol] at this
    · intro ⟨ψ, π⟩ hp
      obtain ⟨hbad, htarg⟩ := (Finset.mem_filter.mp hp).2
      refine ⟨pair (ψ, π), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad_pair π hbad, ?_⟩,
        hpair_invol _⟩
      rw [htarget_swap ψ π hbad, htarg]
      exact (swapAtVertex_self_and_parent v hv).1
  have hpart : (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
        IsBadPerm eEquiv v hv p.2 ∧ (A.runOrientation eEquiv p.1 p.2).target e0 = u) ∪
      (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
        IsBadPerm eEquiv v hv p.2 ∧ (A.runOrientation eEquiv p.1 p.2).target e0 = v) =
      Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
        IsBadPerm eEquiv v hv p.2 := by
    ext ⟨ψ, π⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hbad
      have hmem := (A.runOrientation eEquiv ψ π).target_mem e0
      rw [genParentEdge_val, Sym2.mem_iff] at hmem
      rcases hmem with hu | hv'
      · exact Or.inl ⟨hbad, hu⟩
      · exact Or.inr ⟨hbad, hv'⟩
  have hdisj : Disjoint
      (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
        IsBadPerm eEquiv v hv p.2 ∧ (A.runOrientation eEquiv p.1 p.2).target e0 = u)
      (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
        IsBadPerm eEquiv v hv p.2 ∧ (A.runOrientation eEquiv p.1 p.2).target e0 = v) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => huv_ne (h1.2.symm.trans h2.2)
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hpart, ← hbij] at hsum
  dsimp only [u, e0] at hsum
  omega

/-! ### Hanging-tree (`T̃_D`) version of Claim 3 (fixing super-root `none`) -/

/-- Lift a vertex permutation of `GenTree D D` to `Option (GenTree D D)` fixing `none`. -/
def liftOptionPerm {α : Type*} (σ : Equiv.Perm α) : Equiv.Perm (Option α) :=
  Equiv.optionCongr σ

/-- `liftOptionPerm` fixes `none`. -/
@[simp] theorem liftOptionPerm_none {α : Type*} (σ : Equiv.Perm α) :
    liftOptionPerm σ none = none := by rfl

/-- `liftOptionPerm` maps `some x` to `some (σ x)`. -/
@[simp] theorem liftOptionPerm_some {α : Type*} (σ : Equiv.Perm α) (x : α) :
    liftOptionPerm σ (some x) = some (σ x) := by rfl

/-- Bad permutation for a root-child edge `e = hungLiftEdge (genParentEdge v hv)` (with
`parent v hv = .root`) in the hanging tree `T̃_D`: both the hanging parent edge `hungRootEdge D`
AND every other child edge `(r, w)` of `r` with `ℓ(w) ≥ ℓ(v)` arrive strictly after `e`. -/
@[expose] def IsBadPermHung {D m : ℕ} (eEquiv : Fin m ≃ (hungGenTreeGraph D).edgeSet)
    (v : GenTree D D) (hv : v ≠ .root) (π : Equiv.Perm (Fin m)) : Prop :=
  let e0 := hungLiftEdge (genParentEdge v hv)
  π.symm (eEquiv.symm e0) < π.symm (eEquiv.symm (hungRootEdge D)) ∧
  ∀ e : (genTreeGraph D D).edgeSet, IsForbiddenEdge v hv e →
    π.symm (eEquiv.symm e0) < π.symm (eEquiv.symm (hungLiftEdge e))

/-- **Claim 3 on `T̃_D` (with super-root `none` fixed)**:
for ANY deterministic online algorithm `A : DetGraphAlg (Option (GenTree D D)) m` and any
non-root `v : GenTree D D`, conditioned on `IsBadPermHung eEquiv v hv π`, `A` orients
`hungLiftEdge (genParentEdge v hv)` towards `some (parent v hv)` on **exactly half** of all
pairs `(ψ, π) : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m)`. -/
theorem detAlg_orient_half_of_bad_hung {D m : ℕ}
    (eEquiv : Fin m ≃ (hungGenTreeGraph D).edgeSet)
    (A : DetGraphAlg (Option (GenTree D D)) m)
    (v : GenTree D D) (hv : v ≠ .root) :
    2 * Nat.card {p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) //
          IsBadPermHung eEquiv v hv p.2 ∧
            (A.runOrientation eEquiv (liftOptionPerm p.1) p.2).target
              (hungLiftEdge (genParentEdge v hv)) = some (GenTree.parent v hv)} =
      Nat.card {p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) //
          IsBadPermHung eEquiv v hv p.2} := by
  classical
  simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let u := GenTree.parent v hv
  let e0 := hungLiftEdge (genParentEdge v hv)
  let σV : Equiv.Perm (GenTree D D) := swapAtVertex v hv
  -- Extend `edgeSwapAtVertex v hv` to `(hungGenTreeGraph D).edgeSet` by fixing `hungRootEdge D`!
  let hSwapE : (hungGenTreeGraph D).edgeSet → (hungGenTreeGraph D).edgeSet := fun e =>
    if h : ∃ e' : (genTreeGraph D D).edgeSet, hungLiftEdge e' = e then
      hungLiftEdge (edgeSwapAtVertex v hv h.choose)
    else e
  have hlift_inj : Function.Injective (hungLiftEdge (D := D)) := fun e₁ e₂ hEq =>
    Subtype.ext (Sym2.map.injective (Option.some_injective _) (congrArg Subtype.val hEq))
  have hhSwap_lift : ∀ e' : (genTreeGraph D D).edgeSet,
      hSwapE (hungLiftEdge e') = hungLiftEdge (edgeSwapAtVertex v hv e') := fun e' => by
    have hex : ∃ e'', hungLiftEdge e'' = hungLiftEdge e' := ⟨e', rfl⟩
    simp only [hSwapE, hex, ↓reduceDIte]
    exact congrArg hungLiftEdge (congrArg (edgeSwapAtVertex v hv) (hlift_inj hex.choose_spec))
  have hhSwap_root : hSwapE (hungRootEdge D) = hungRootEdge D := by
    have hnot : ¬ ∃ e' : (genTreeGraph D D).edgeSet, hungLiftEdge e' = hungRootEdge D := by
      rintro ⟨⟨e', _⟩, hEq⟩
      have hsym : Sym2.map some e' = s(none, some (.root : GenTree D D)) := congrArg Subtype.val hEq
      have hmem : (none : Option (GenTree D D)) ∈ Sym2.map some e' := by
        rw [hsym]; exact Sym2.mem_mk_left _ _
      rw [Sym2.mem_map] at hmem
      rcases hmem with ⟨_, _, h⟩; cases h
    dsimp only [hSwapE]
    exact dite_eq_right hnot
  have hedge_invol : ∀ e' : (genTreeGraph D D).edgeSet,
      edgeSwapAtVertex v hv (edgeSwapAtVertex v hv e') = e' := fun e' => by
    by_cases hnf : ¬ IsForbiddenEdge v hv e'
    · have h1 := edgeSwapAtVertex_val_of_not_forbidden v hv hnf
      have hnf2 : ¬ IsForbiddenEdge v hv (edgeSwapAtVertex v hv e') := by
        rcases he : e' with ⟨e, hmem⟩
        induction e using Sym2.ind with
        | _ x y =>
          have hmem' : (genTreeGraph D D).Adj x y := hmem
          have hnf' : ¬ IsForbiddenEdge v hv ⟨s(x, y), hmem'⟩ := he ▸ hnf
          have hpres := swapAtVertex_preserves_adj_and_nonforbidden v hv hmem' hnf'
          have hEq : edgeSwapAtVertex v hv ⟨s(x, y), hmem⟩ =
              ⟨s(swapAtVertex v hv x, swapAtVertex v hv y), hpres.1⟩ := by
            refine Subtype.ext ?_
            rw [← he, h1, he]; rfl
          rw [hEq]
          exact hpres.2
      refine Subtype.ext ?_
      rw [edgeSwapAtVertex_val_of_not_forbidden v hv hnf2, h1, Sym2.map_map]
      have hid : (swapAtVertex v hv ∘ swapAtVertex v hv) = id := funext (swapAtVertex_invol v hv)
      rw [hid, Sym2.map_id, id_eq]
    · have hf : IsForbiddenEdge v hv e' := not_not.mp hnf
      rw [edgeSwapAtVertex_of_forbidden v hv hf, edgeSwapAtVertex_of_forbidden v hv hf]
  have hhSwap_invol : Function.Involutive hSwapE := by
    intro e
    by_cases hex : ∃ e' : (genTreeGraph D D).edgeSet, hungLiftEdge e' = e
    · rcases hex with ⟨e', rfl⟩
      rw [hhSwap_lift, hhSwap_lift, hedge_invol]
    · have hfix : hSwapE e = e := by dsimp only [hSwapE]; exact dite_eq_right hex
      rw [hfix, hfix]
  let σE : Equiv.Perm (Fin m) :=
    eEquiv.symm.permCongr (Equiv.ofBijective hSwapE hhSwap_invol.bijective)
  have hσV_sq : σV * σV = 1 := by ext x; exact swapAtVertex_invol v hv x
  have hσE_apply : ∀ i : Fin m, eEquiv (σE i) = hSwapE (eEquiv i) := fun i => by
    simp [σE, Equiv.permCongr_apply]
  have hσE_inv : ∀ i : Fin m, σE (σE i) = i := fun i => by
    apply eEquiv.injective; rw [hσE_apply, hσE_apply, hhSwap_invol]
  have hσE_sq : σE * σE = 1 := Equiv.ext fun i => hσE_inv i
  let pair : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) →
      Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) := fun p => (p.1 * σV, σE * p.2)
  have hpair_invol : ∀ p, pair (pair p) = p := fun ⟨ψ, π⟩ => by
    dsimp only [pair]
    refine Prod.ext ?_ ?_
    · rw [mul_assoc, hσV_sq, mul_one]
    · rw [← mul_assoc, hσE_sq, one_mul]
  have hσE_e0 : σE (eEquiv.symm e0) = eEquiv.symm e0 := by
    apply eEquiv.injective
    rw [hσE_apply, Equiv.apply_symm_apply, hhSwap_lift, edgeSwapAtVertex_self]
  have hσE_root : σE (eEquiv.symm (hungRootEdge D)) = eEquiv.symm (hungRootEdge D) := by
    apply eEquiv.injective
    rw [hσE_apply, Equiv.apply_symm_apply, hhSwap_root]
  have hσE_forb : ∀ e', IsForbiddenEdge v hv e' →
      σE (eEquiv.symm (hungLiftEdge e')) = eEquiv.symm (hungLiftEdge e') := fun e' hf => by
    apply eEquiv.injective
    rw [hσE_apply, Equiv.apply_symm_apply, hhSwap_lift, edgeSwapAtVertex_of_forbidden v hv hf]
  have hsym_σE : σE.symm = σE :=
    Equiv.ext fun j => σE.injective (by rw [Equiv.apply_symm_apply, hσE_inv])
  have hbad_pair : ∀ π, IsBadPermHung eEquiv v hv π → IsBadPermHung eEquiv v hv (σE * π) := by
    intro π hbad
    have hinv : ∀ i, (σE * π).symm i = π.symm (σE i) := fun i => by
      simp [Equiv.Perm.mul_def, hsym_σE]
    constructor
    · rw [hinv, hinv, hσE_e0, hσE_root]; exact hbad.1
    · intro e' hf
      rw [hinv, hinv, hσE_e0, hσE_forb e' hf]; exact hbad.2 e' hf
  have htarget_swap : ∀ (ψ : Equiv.Perm (GenTree D D)) (π : Equiv.Perm (Fin m)),
      IsBadPermHung eEquiv v hv π →
      (A.runOrientation eEquiv (liftOptionPerm (ψ * σV)) (σE * π)).target e0 =
        liftOptionPerm σV ((A.runOrientation eEquiv (liftOptionPerm ψ) π).target e0) := by
    intro ψ π hbad
    let t0 : Fin m := π.symm (eEquiv.symm e0)
    have ht0_pair : (σE * π).symm (eEquiv.symm e0) = t0 := by
      change π.symm (σE.symm (eEquiv.symm e0)) = t0
      rw [hsym_σE, hσE_e0]
    have hcongr : ∀ s : Fin m, s.1 ≤ t0.1 →
        Sym2.map (liftOptionPerm (ψ * σV)) (eEquiv ((σE * π) s)).1 =
          Sym2.map (liftOptionPerm ψ) (eEquiv (π s)).1 := by
      intro s hs
      have hne_root : eEquiv (π s) ≠ hungRootEdge D := by
        intro hEq
        have hlt := hbad.1
        rw [← hEq, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hlt
        exact not_lt.mpr hs (show t0.1 < s.1 from hlt)
      have hex : ∃ e' : (genTreeGraph D D).edgeSet, hungLiftEdge e' = eEquiv (π s) := by
        rcases he : eEquiv (π s) with ⟨e, hmem⟩
        induction e using Sym2.ind with
        | _ x y =>
          cases x with
          | none =>
            cases y with
            | none => exact False.elim hmem
            | some y =>
              rw [SimpleGraph.mem_edgeSet, hungGenTreeGraph_adj_none_some] at hmem
              subst hmem
              exact absurd (he.trans rfl) hne_root
          | some x =>
            cases y with
            | none =>
              rw [SimpleGraph.mem_edgeSet, hungGenTreeGraph_adj_some_none] at hmem
              subst hmem
              exact absurd (he.trans (Subtype.ext Sym2.eq_swap)) hne_root
            | some y => exact ⟨⟨s(x, y), hmem⟩, Subtype.ext rfl⟩
      obtain ⟨e', he'⟩ := hex
      have hnf : ¬ IsForbiddenEdge v hv e' := by
        intro hf
        have hlt := hbad.2 e' hf
        rw [he', Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hlt
        exact not_lt.mpr hs (show t0.1 < s.1 from hlt)
      change Sym2.map (liftOptionPerm (ψ * σV)) (eEquiv (σE (π s))).1 = _
      rw [hσE_apply, ← he', hhSwap_lift, hungLiftEdge_val, hungLiftEdge_val,
        edgeSwapAtVertex_val_of_not_forbidden v hv hnf, Sym2.map_map, Sym2.map_map,
        Sym2.map_map]
      congr 1
      funext x
      simp [liftOptionPerm, Equiv.optionCongr, σV, swapAtVertex_invol]
    have hstep := A.stepTarget_congr eEquiv (ψ₁ := liftOptionPerm (ψ * σV))
      (ψ₂ := liftOptionPerm ψ) (π₁ := σE * π) (π₂ := π) t0 hcongr
    change A.stepTarget eEquiv (liftOptionPerm (ψ * σV)) (σE * π) ((σE * π).symm (eEquiv.symm e0)) =
      liftOptionPerm σV (A.stepTarget eEquiv (liftOptionPerm ψ) π t0)
    rw [ht0_pair]
    apply (liftOptionPerm (ψ * σV)).injective
    rw [hstep]
    have hinv_opt : ∀ z : Option (GenTree D D),
        liftOptionPerm (ψ * σV) (liftOptionPerm σV z) = liftOptionPerm ψ z := fun z => by
      cases z with
      | none => rfl
      | some x =>
        simp [liftOptionPerm, Equiv.optionCongr, σV, swapAtVertex_invol]
    rw [hinv_opt]
  have huv_ne : (some u : Option (GenTree D D)) ≠ some v := by
    intro hEq
    have h1 := Option.some.inj hEq
    have hdp : u.depth + 1 = v.depth := GenTree.depth_parent v hv
    rw [h1] at hdp; omega
  have hbij : (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
        IsBadPermHung eEquiv v hv p.2 ∧
          (A.runOrientation eEquiv (liftOptionPerm p.1) p.2).target e0 = some u).card =
      (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
        IsBadPermHung eEquiv v hv p.2 ∧
          (A.runOrientation eEquiv (liftOptionPerm p.1) p.2).target e0 = some v).card := by
    refine Finset.card_bij (fun p _ => pair p) ?_ ?_ ?_
    · intro ⟨ψ, π⟩ hp
      obtain ⟨hbad, htarg⟩ := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad_pair π hbad, ?_⟩
      rw [htarget_swap ψ π hbad, htarg]
      exact congrArg some (swapAtVertex_self_and_parent v hv).2
    · intro p₁ _ p₂ _ hEq
      have := congrArg pair hEq
      rwa [hpair_invol, hpair_invol] at this
    · intro ⟨ψ, π⟩ hp
      obtain ⟨hbad, htarg⟩ := (Finset.mem_filter.mp hp).2
      refine ⟨pair (ψ, π), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad_pair π hbad, ?_⟩,
        hpair_invol _⟩
      rw [htarget_swap ψ π hbad, htarg]
      exact congrArg some (swapAtVertex_self_and_parent v hv).1
  have hpart : (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
        IsBadPermHung eEquiv v hv p.2 ∧
          (A.runOrientation eEquiv (liftOptionPerm p.1) p.2).target e0 = some u) ∪
      (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
        IsBadPermHung eEquiv v hv p.2 ∧
          (A.runOrientation eEquiv (liftOptionPerm p.1) p.2).target e0 = some v) =
      Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
        IsBadPermHung eEquiv v hv p.2 := by
    ext ⟨ψ, π⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hbad
      have hmem := (A.runOrientation eEquiv (liftOptionPerm ψ) π).target_mem e0
      change _ ∈ Sym2.map some (genParentEdge v hv).1 at hmem
      rw [genParentEdge_val] at hmem
      change _ ∈ s(some (GenTree.parent v hv), some v) at hmem
      rw [Sym2.mem_iff] at hmem
      rcases hmem with hu | hv'
      · exact Or.inl ⟨hbad, hu⟩
      · exact Or.inr ⟨hbad, hv'⟩
  have hdisj : Disjoint
      (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
        IsBadPermHung eEquiv v hv p.2 ∧
          (A.runOrientation eEquiv (liftOptionPerm p.1) p.2).target e0 = some u)
      (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
        IsBadPermHung eEquiv v hv p.2 ∧
          (A.runOrientation eEquiv (liftOptionPerm p.1) p.2).target e0 = some v) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => huv_ne (h1.2.symm.trans h2.2)
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hpart, ← hbij] at hsum
  dsimp only [u, e0] at hsum
  omega

/-! ### Bad-Probability Lemma (`main.tex:521-527`) -/

/-- Universal permutation first-element symmetry: over uniform `π : Equiv.Perm (Fin m)`, the
first arriving element of a nonempty subset `S ⊆ Fin m` lands in `A ⊆ S` with exact probability
`|A| / |S|`. -/
theorem card_perm_first_in_subset {m : ℕ} (S A : Finset (Fin m)) (hAS : A ⊆ S) :
    S.card * (Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
        ∃ a ∈ A, ∀ s ∈ S, π.symm a ≤ π.symm s).card =
      A.card * Fintype.card (Equiv.Perm (Fin m)) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨s0, hs0⟩
  · have hA0 : A = ∅ := Finset.subset_empty.mp hAS
    simp [hA0]
  let E (s : Fin m) : Finset (Equiv.Perm (Fin m)) :=
    Finset.univ.filter fun π => ∀ s' ∈ S, π.symm s ≤ π.symm s'
  have hconst : ∀ s₁ ∈ S, ∀ s₂ ∈ S, (E s₁).card = (E s₂).card := by
    intro s₁ hs₁ s₂ hs₂
    refine Finset.card_bij (fun π _ => Equiv.swap s₁ s₂ * π) ?_ ?_ ?_
    · intro π hπ
      have hmin := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s' hs' => ?_⟩
      change π.symm (Equiv.swap s₁ s₂ s₂) ≤ π.symm (Equiv.swap s₁ s₂ s')
      rw [Equiv.swap_apply_right]
      by_cases h1 : s' = s₁
      · subst h1; rw [Equiv.swap_apply_left]; exact hmin s₂ hs₂
      · by_cases h2 : s' = s₂
        · subst h2; rw [Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hmin s' hs'
    · intro π₁ _ π₂ _ hEq; exact mul_left_cancel hEq
    · intro π' hπ'
      have hmin := (Finset.mem_filter.mp hπ').2
      refine ⟨Equiv.swap s₁ s₂ * π', Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s' hs' => ?_⟩,
        by rw [← mul_assoc, Equiv.swap_mul_self, one_mul]⟩
      change π'.symm (Equiv.swap s₁ s₂ s₁) ≤ π'.symm (Equiv.swap s₁ s₂ s')
      rw [Equiv.swap_apply_left]
      by_cases h1 : s' = s₁
      · subst h1; rw [Equiv.swap_apply_left]
      · by_cases h2 : s' = s₂
        · subst h2; rw [Equiv.swap_apply_right]; exact hmin s₁ hs₁
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hmin s' hs'
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin m)) E := by
    intro s₁ hs₁ s₂ hs₂ hne
    refine Finset.disjoint_filter.mpr fun π _ h1 h2 => ?_
    exact hne (π.symm.injective (le_antisymm (h1 s₂ hs₂) (h2 s₁ hs₁)))
  have hpart_S : S.biUnion E = Finset.univ := by
    ext π
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, E]
    obtain ⟨sMin, hsMin, hle⟩ := S.exists_min_image π.symm ⟨s0, hs0⟩
    exact ⟨sMin, hsMin, hle⟩
  have htot : S.card * (E s0).card = Fintype.card (Equiv.Perm (Fin m)) := by
    have h1 := Finset.card_biUnion hdisj
    rw [hpart_S, Finset.card_univ] at h1
    rw [h1]
    calc S.card * (E s0).card = ∑ _s ∈ S, (E s0).card := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ s ∈ S, (E s).card := Finset.sum_congr rfl fun s hs => (hconst s hs s0 hs0).symm
  have hpart_A : A.biUnion E =
      Finset.univ.filter fun π : Equiv.Perm (Fin m) => ∃ a ∈ A, ∀ s ∈ S, π.symm a ≤ π.symm s := by
    ext π
    simp [E]
  have hAcard : (Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
        ∃ a ∈ A, ∀ s ∈ S, π.symm a ≤ π.symm s).card = A.card * (E s0).card := by
    rw [← hpart_A, Finset.card_biUnion (hdisj.subset hAS)]
    calc ∑ a ∈ A, (E a).card = ∑ _a ∈ A, (E s0).card :=
          Finset.sum_congr rfl fun a ha => hconst a (hAS ha) s0 hs0
      _ = A.card * (E s0).card := by rw [Finset.sum_const, smul_eq_mul]
  rw [hAcard, ← htot]
  ring

/-- The set of edges of `genTreeGraph D D` connecting `.root` to its `2 ^ (D - d)` children of
label `d` (`d : Fin D`). -/
def rootChildEdgesAt (D : ℕ) (d : Fin D) : Finset (genTreeGraph D D).edgeSet :=
  Finset.univ.image fun idx : Fin (2 ^ (D - d.1)) =>
    genParentEdge (.child d idx .root) (by intro h; cases h)

/-- `|rootChildEdgesAt D d| = 2 ^ (D - d)`. -/
theorem card_rootChildEdgesAt (D : ℕ) (d : Fin D) :
    (rootChildEdgesAt D d).card = 2 ^ (D - d.1) := by
  unfold rootChildEdgesAt
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro i₁ i₂ hEq
  have h := genParentEdge_inj hEq
  cases h
  rfl

/-- **Bad-Probability Lemma** (`main.tex:521-527`) on `T_D`:
for every `d : Fin D`, the probability over uniform `π : Equiv.Perm (Fin m)` that there exists a
label-`d` child `u = .child d idx .root` of the root for which `IsBadPerm eEquiv u _ π` holds
(necessarily the unique first arriving label-`d` root edge) is at least `1 / 2`. -/
theorem prob_first_root_edge_bad_ge_half {D m : ℕ}
    (eEquiv : Fin m ≃ (genTreeGraph D D).edgeSet) (d : Fin D) :
    (1 / 2 : ℝ) ≤
      (Nat.card {π : Equiv.Perm (Fin m) //
        ∃ idx : Fin (2 ^ (D - d.1)),
          IsBadPerm eEquiv (.child d idx .root) (by intro h; cases h) π} : ℝ) /
        (Fintype.card (Equiv.Perm (Fin m)) : ℝ) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let A : Finset (Fin m) := (rootChildEdgesAt D d).image eEquiv.symm
  let S : Finset (Fin m) :=
    ((Finset.univ.filter fun d' : Fin D => d.1 ≤ d'.1).biUnion (rootChildEdgesAt D)).image
      eEquiv.symm
  have hAS : A ⊆ S := by
    refine Finset.image_subset_image ?_
    intro e he
    exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, le_rfl⟩, he⟩
  have hcardA : A.card = 2 ^ (D - d.1) := by
    rw [Finset.card_image_of_injective _ eEquiv.symm.injective, card_rootChildEdgesAt]
  have hcardS_le : S.card ≤ 2 * 2 ^ (D - d.1) := by
    rw [Finset.card_image_of_injective _ eEquiv.symm.injective]
    refine Finset.card_biUnion_le.trans ?_
    simp_rw [card_rootChildEdgesAt]
    have hgeom : ∀ k, ∑ j ∈ Finset.range k, 2 ^ (j + 1) ≤ 2 * 2 ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, pow_succ']
        omega
    have hsum_eq : ∑ d' ∈ Finset.univ.filter (fun d' : Fin D => d.1 ≤ d'.1), 2 ^ (D - d'.1) ≤
        ∑ j ∈ Finset.range (D - d.1), 2 ^ (j + 1) := by
      refine le_of_eq ?_
      refine Finset.sum_bij (fun d' _ => D - d'.1 - 1) ?_ ?_ ?_ ?_
      · intro d' hd'
        have hle := (Finset.mem_filter.mp hd').2
        exact Finset.mem_range.mpr (by omega)
      · intro d₁ hd₁ d₂ hd₂ hEq
        have h1 := (Finset.mem_filter.mp hd₁).2
        have h2 := (Finset.mem_filter.mp hd₂).2
        exact Fin.ext (by omega)
      · intro j hj
        have hjlt := Finset.mem_range.mp hj
        refine ⟨⟨D - 1 - j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · dsimp only; omega
        · dsimp only; omega
      · intro d' hd'
        have h1 := (Finset.mem_filter.mp hd').2
        congr 1; omega
    exact hsum_eq.trans (hgeom (D - d.1))
  have hsub : (Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
        ∃ a ∈ A, ∀ s ∈ S, π.symm a ≤ π.symm s) ⊆
      Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
        ∃ idx : Fin (2 ^ (D - d.1)),
          IsBadPerm eEquiv (.child d idx .root) (by intro h; cases h) π := by
    intro π hπ
    obtain ⟨a, haA, hmin⟩ := (Finset.mem_filter.mp hπ).2
    rcases Finset.mem_image.mp haA with ⟨e0, he0, rfl⟩
    rcases Finset.mem_image.mp he0 with ⟨idx, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, idx, ?_⟩
    intro e hf
    rcases hf with ⟨hroot, _⟩ | ⟨w, hw, hpw, hne, hlbl, rfl⟩
    · exact absurd rfl hroot
    · cases w with
      | root => exact absurd rfl hw
      | child d' idx' sub' =>
        have hsub_root : sub' = .root := by
          cases sub' with
          | root => rfl
          | child _ _ _ =>
            rw [GenTree.parent_child_of_ne _ _ _ (by intro h; cases h)] at hpw
            cases hpw
        subst hsub_root
        have heS : eEquiv.symm (genParentEdge (.child d' idx' .root) hw) ∈ S := by
          refine Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨d',
            Finset.mem_filter.mpr ⟨Finset.mem_univ d', hlbl⟩,
            Finset.mem_image_of_mem _ (Finset.mem_univ idx')⟩)
        have hle := hmin _ heS
        have hne_e : eEquiv.symm (genParentEdge (.child d idx .root) (by intro h; cases h)) ≠
            eEquiv.symm (genParentEdge (.child d' idx' .root) hw) := by
          intro hEq
          exact hne (genParentEdge_inj (eEquiv.symm.injective hEq)).symm
        exact lt_of_le_of_ne hle (fun hEq => hne_e (π.symm.injective hEq))
  have hsym := card_perm_first_in_subset S A hAS
  have hS_pos : 0 < S.card := by
    have : 0 < A.card := by rw [hcardA]; positivity
    exact lt_of_lt_of_le this (Finset.card_le_card hAS)
  have h2_le : Fintype.card (Equiv.Perm (Fin m)) ≤
      2 * (Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
        ∃ idx : Fin (2 ^ (D - d.1)),
          IsBadPerm eEquiv (.child d idx .root) (by intro h; cases h) π).card := by
    have h1 : S.card * (Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
          ∃ a ∈ A, ∀ s ∈ S, π.symm a ≤ π.symm s).card =
        2 ^ (D - d.1) * Fintype.card (Equiv.Perm (Fin m)) := hcardA ▸ hsym
    have h2 : 2 ^ (D - d.1) * Fintype.card (Equiv.Perm (Fin m)) ≤
        (2 * 2 ^ (D - d.1)) * (Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
          ∃ a ∈ A, ∀ s ∈ S, π.symm a ≤ π.symm s).card := by
      rw [← h1]
      exact Nat.mul_le_mul_right _ hcardS_le
    have hpow_pos : 0 < 2 ^ (D - d.1) := by positivity
    have h3 : Fintype.card (Equiv.Perm (Fin m)) ≤
        2 * (Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
          ∃ a ∈ A, ∀ s ∈ S, π.symm a ≤ π.symm s).card := by
      have : 2 ^ (D - d.1) * Fintype.card (Equiv.Perm (Fin m)) ≤
          2 ^ (D - d.1) * (2 * (Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
            ∃ a ∈ A, ∀ s ∈ S, π.symm a ≤ π.symm s).card) := by
        calc _ ≤ _ := h2
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_left this hpow_pos
    exact h3.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))
  have htot_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin m)) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin m)))
  rw [le_div_iff₀ htot_pos]
  have h2_r : (Fintype.card (Equiv.Perm (Fin m)) : ℝ) ≤
      2 * ((Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
        ∃ idx : Fin (2 ^ (D - d.1)),
          IsBadPerm eEquiv (.child d idx .root) (by intro h; cases h) π).card : ℝ) := by
    exact_mod_cast h2_le
  linarith

/-- **Bad-Probability Lemma on `T̃_D`** (`main.tex:521-527`, including the `+ 1` hanging parent
edge): for every `d : Fin D`, `Pr_π[∃ idx, IsBadPermHung eEquiv (.child d idx .root) _ π] ≥ 1 / 2`
(exact ratio `2 ^ (D - d) / (2 ^ (D - d + 1) - 1) > 1 / 2`). -/
theorem prob_first_root_edge_bad_hung_ge_half {D m : ℕ}
    (eEquiv : Fin m ≃ (hungGenTreeGraph D).edgeSet) (d : Fin D) :
    (1 / 2 : ℝ) ≤
      (Nat.card {π : Equiv.Perm (Fin m) //
        ∃ idx : Fin (2 ^ (D - d.1)),
          IsBadPermHung eEquiv (.child d idx .root) (by intro h; cases h) π} : ℝ) /
        (Fintype.card (Equiv.Perm (Fin m)) : ℝ) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let A : Finset (Fin m) := (rootChildEdgesAt D d).image (fun e => eEquiv.symm (hungLiftEdge e))
  let S_ch : Finset (Fin m) :=
    ((Finset.univ.filter fun d' : Fin D => d.1 ≤ d'.1).biUnion (rootChildEdgesAt D)).image
      (fun e => eEquiv.symm (hungLiftEdge e))
  let S : Finset (Fin m) := insert (eEquiv.symm (hungRootEdge D)) S_ch
  have hlift_inj : Function.Injective (fun e : (genTreeGraph D D).edgeSet =>
      eEquiv.symm (hungLiftEdge e)) := fun e₁ e₂ hEq =>
    Subtype.ext (Sym2.map.injective (Option.some_injective _)
      (congrArg Subtype.val (eEquiv.symm.injective hEq)))
  have hAS : A ⊆ S := by
    intro x hx
    refine Finset.mem_insert_of_mem ?_
    rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr
      ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, le_rfl⟩, he⟩)
  have hcardA : A.card = 2 ^ (D - d.1) := by
    rw [Finset.card_image_of_injective _ hlift_inj, card_rootChildEdgesAt]
  have hcardS_le : S.card ≤ 2 * 2 ^ (D - d.1) := by
    have hch : S_ch.card ≤ 2 * 2 ^ (D - d.1) - 1 := by
      rw [Finset.card_image_of_injective _ hlift_inj]
      refine Finset.card_biUnion_le.trans ?_
      simp_rw [card_rootChildEdgesAt]
      have hgeom : ∀ k, ∑ j ∈ Finset.range k, 2 ^ (j + 1) = 2 * 2 ^ k - 2 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih, pow_succ']
          have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
          omega
      have hsum_eq : ∑ d' ∈ Finset.univ.filter (fun d' : Fin D => d.1 ≤ d'.1), 2 ^ (D - d'.1) =
          ∑ j ∈ Finset.range (D - d.1), 2 ^ (j + 1) := by
        refine Finset.sum_bij (fun d' _ => D - d'.1 - 1) ?_ ?_ ?_ ?_
        · intro d' hd'
          have hle := (Finset.mem_filter.mp hd').2
          exact Finset.mem_range.mpr (by omega)
        · intro d₁ hd₁ d₂ hd₂ hEq
          have h1 := (Finset.mem_filter.mp hd₁).2
          have h2 := (Finset.mem_filter.mp hd₂).2
          exact Fin.ext (by omega)
        · intro j hj
          have hjlt := Finset.mem_range.mp hj
          refine ⟨⟨D - 1 - j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · dsimp only; omega
          · dsimp only; omega
        · intro d' hd'
          have h1 := (Finset.mem_filter.mp hd').2
          congr 1; omega
      rw [hsum_eq, hgeom]
      have : 1 ≤ 2 ^ (D - d.1) := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hcard_ins : S.card ≤ S_ch.card + 1 := Finset.card_insert_le _ S_ch
    have : 1 ≤ 2 ^ (D - d.1) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hsub : (Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
        ∃ a ∈ A, ∀ s ∈ S, π.symm a ≤ π.symm s) ⊆
      Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
        ∃ idx : Fin (2 ^ (D - d.1)),
          IsBadPermHung eEquiv (.child d idx .root) (by intro h; cases h) π := by
    intro π hπ
    obtain ⟨a, haA, hmin⟩ := (Finset.mem_filter.mp hπ).2
    rcases Finset.mem_image.mp haA with ⟨e0, he0, rfl⟩
    rcases Finset.mem_image.mp he0 with ⟨idx, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, idx, ?_, ?_⟩
    · have hle := hmin _ (Finset.mem_insert_self _ _)
      have hne : eEquiv.symm (hungLiftEdge
          (genParentEdge (.child d idx .root) (by intro h; cases h))) ≠
          eEquiv.symm (hungRootEdge D) := by
        intro hEq
        have hsym : Sym2.map some (genParentEdge (.child d idx .root) (by intro h; cases h)).1 =
            s(none, some (.root : GenTree D D)) := congrArg Subtype.val (eEquiv.symm.injective hEq)
        have hmem : (none : Option (GenTree D D)) ∈
            Sym2.map some (genParentEdge (.child d idx .root) (by intro h; cases h)).1 := by
          rw [hsym]; exact Sym2.mem_mk_left _ _
        rw [Sym2.mem_map] at hmem
        rcases hmem with ⟨_, _, h⟩; cases h
      exact lt_of_le_of_ne hle (fun hEq => hne (π.symm.injective hEq))
    · intro e hf
      rcases hf with ⟨hroot, _⟩ | ⟨w, hw, hpw, hne, hlbl, rfl⟩
      · exact absurd rfl hroot
      · cases w with
        | root => exact absurd rfl hw
        | child d' idx' sub' =>
          have hsub_root : sub' = .root := by
            cases sub' with
            | root => rfl
            | child _ _ _ =>
            rw [GenTree.parent_child_of_ne _ _ _ (by intro h; cases h)] at hpw
            cases hpw
          subst hsub_root
          have heS : eEquiv.symm (hungLiftEdge (genParentEdge (.child d' idx' .root) hw)) ∈ S :=
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr
              ⟨d', Finset.mem_filter.mpr ⟨Finset.mem_univ d', hlbl⟩,
                Finset.mem_image_of_mem _ (Finset.mem_univ idx')⟩))
          have hle := hmin _ heS
          have hne_e : eEquiv.symm (hungLiftEdge (genParentEdge (.child d idx .root)
              (by intro h; cases h))) ≠
              eEquiv.symm (hungLiftEdge (genParentEdge (.child d' idx' .root) hw)) := by
            intro hEq
            exact hne (genParentEdge_inj (hlift_inj hEq)).symm
          exact lt_of_le_of_ne hle (fun hEq => hne_e (π.symm.injective hEq))
  have hsym := card_perm_first_in_subset S A hAS
  have h2_le : Fintype.card (Equiv.Perm (Fin m)) ≤
      2 * (Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
        ∃ idx : Fin (2 ^ (D - d.1)),
          IsBadPermHung eEquiv (.child d idx .root) (by intro h; cases h) π).card := by
    have h1 : S.card * (Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
          ∃ a ∈ A, ∀ s ∈ S, π.symm a ≤ π.symm s).card =
        2 ^ (D - d.1) * Fintype.card (Equiv.Perm (Fin m)) := hcardA ▸ hsym
    have h2 : 2 ^ (D - d.1) * Fintype.card (Equiv.Perm (Fin m)) ≤
        (2 * 2 ^ (D - d.1)) * (Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
          ∃ a ∈ A, ∀ s ∈ S, π.symm a ≤ π.symm s).card := by
      rw [← h1]
      exact Nat.mul_le_mul_right _ hcardS_le
    have hpow_pos : 0 < 2 ^ (D - d.1) := by positivity
    have h3 : Fintype.card (Equiv.Perm (Fin m)) ≤
        2 * (Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
          ∃ a ∈ A, ∀ s ∈ S, π.symm a ≤ π.symm s).card := by
      have : 2 ^ (D - d.1) * Fintype.card (Equiv.Perm (Fin m)) ≤
          2 ^ (D - d.1) * (2 * (Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
            ∃ a ∈ A, ∀ s ∈ S, π.symm a ≤ π.symm s).card) := by
        calc _ ≤ _ := h2
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_left this hpow_pos
    exact h3.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))
  have htot_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin m)) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin m)))
  rw [le_div_iff₀ htot_pos]
  have h2_r : (Fintype.card (Equiv.Perm (Fin m)) : ℝ) ≤
      2 * ((Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
        ∃ idx : Fin (2 ^ (D - d.1)),
          IsBadPermHung eEquiv (.child d idx .root) (by intro h; cases h) π).card : ℝ) := by
    exact_mod_cast h2_le
  linarith

/-! ### Expected root load `≥ D / 4` and Reverse Markov on `T_D` and `T̃_D` (`main.tex:529`) -/

/-- For a fixed child label `d : Fin D`, at most one label-`d` child edge of the root can be bad
under `π` (namely the first arriving one). -/
theorem isBadPerm_root_unique {D m : ℕ}
    (eEquiv : Fin m ≃ (genTreeGraph D D).edgeSet) (d : Fin D) (π : Equiv.Perm (Fin m))
    {idx₁ idx₂ : Fin (2 ^ (D - d.1))}
    (h1 : IsBadPerm eEquiv (.child d idx₁ .root) (by intro h; cases h) π)
    (h2 : IsBadPerm eEquiv (.child d idx₂ .root) (by intro h; cases h) π) :
    idx₁ = idx₂ := by
  by_contra hne
  have hne_v : (GenTree.child d idx₂ .root : GenTree D D) ≠ .child d idx₁ .root := by
    intro hEq; cases hEq; exact hne rfl
  have hf12 : IsForbiddenEdge (.child d idx₁ .root) (by intro h; cases h)
      (genParentEdge (.child d idx₂ .root) (by intro h; cases h)) :=
    Or.inr ⟨.child d idx₂ .root, (by intro h; cases h), rfl, hne_v, le_rfl, rfl⟩
  have hf21 : IsForbiddenEdge (.child d idx₂ .root) (by intro h; cases h)
      (genParentEdge (.child d idx₁ .root) (by intro h; cases h)) :=
    Or.inr ⟨.child d idx₁ .root, (by intro h; cases h), rfl, hne_v.symm, le_rfl, rfl⟩
  exact lt_asymm (h1 _ hf12) (h2 _ hf21)

/-- Hanging-tree (`T̃_D`) version of uniqueness of the bad label-`d` root child edge. -/
theorem isBadPermHung_root_unique {D m : ℕ}
    (eEquiv : Fin m ≃ (hungGenTreeGraph D).edgeSet) (d : Fin D) (π : Equiv.Perm (Fin m))
    {idx₁ idx₂ : Fin (2 ^ (D - d.1))}
    (h1 : IsBadPermHung eEquiv (.child d idx₁ .root) (by intro h; cases h) π)
    (h2 : IsBadPermHung eEquiv (.child d idx₂ .root) (by intro h; cases h) π) :
    idx₁ = idx₂ := by
  by_contra hne
  have hne_v : (GenTree.child d idx₂ .root : GenTree D D) ≠ .child d idx₁ .root := by
    intro hEq; cases hEq; exact hne rfl
  have hf12 : IsForbiddenEdge (.child d idx₁ .root) (by intro h; cases h)
      (genParentEdge (.child d idx₂ .root) (by intro h; cases h)) :=
    Or.inr ⟨.child d idx₂ .root, (by intro h; cases h), rfl, hne_v, le_rfl, rfl⟩
  have hf21 : IsForbiddenEdge (.child d idx₂ .root) (by intro h; cases h)
      (genParentEdge (.child d idx₁ .root) (by intro h; cases h)) :=
    Or.inr ⟨.child d idx₁ .root, (by intro h; cases h), rfl, hne_v.symm, le_rfl, rfl⟩
  exact lt_asymm (h1.2 _ hf12) (h2.2 _ hf21)

/-- **Expected Root Load on `T_D`** (`main.tex:529`):
for ANY deterministic online algorithm `A : DetGraphAlg (GenTree D D) m`, the expected root
in-degree over uniform `(ψ, π)` is at least `D / 4`. -/
theorem expected_root_load_ge_div_four {D m : ℕ}
    (eEquiv : Fin m ≃ (genTreeGraph D D).edgeSet)
    [Fintype (genTreeGraph D D).edgeSet]
    (A : DetGraphAlg (GenTree D D) m) :
    (D : ℝ) / 4 ≤
      (∑ p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m),
        (((A.runOrientation eEquiv p.1 p.2).inDegree .root : ℕ) : ℝ)) /
        (Fintype.card (Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m)) : ℝ) := by
  classical
  let Z (p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m)) : ℕ :=
    (Finset.univ.filter fun d : Fin D =>
      ∃ idx : Fin (2 ^ (D - d.1)),
        IsBadPerm eEquiv (.child d idx .root) (by intro h; cases h) p.2 ∧
          (A.runOrientation eEquiv p.1 p.2).target
            (genParentEdge (.child d idx .root) (by intro h; cases h)) = .root).card
  have hZ_le_deg : ∀ p, Z p ≤ (A.runOrientation eEquiv p.1 p.2).inDegree .root := by
    intro ⟨ψ, π⟩
    rw [GraphOrientation.inDegree_eq_card_filter]
    refine Finset.card_le_card_of_injOn
      (fun d => if h : ∃ idx : Fin (2 ^ (D - d.1)),
          IsBadPerm eEquiv (.child d idx .root) (by intro h; cases h) π ∧
            (A.runOrientation eEquiv ψ π).target
              (genParentEdge (.child d idx .root) (by intro h; cases h)) = .root
        then genParentEdge (.child d h.choose .root) (by intro h; cases h)
        else genParentEdge (.child d ⟨0, by positivity⟩ .root) (by intro h; cases h))
      ?_ ?_
    · intro d hd
      have hex := (Finset.mem_filter.mp hd).2
      dsimp only at hex
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only
      rw [dite_eq_left hex]
      exact hex.choose_spec.2
    · intro d₁ hd₁ d₂ hd₂ hEq
      have h1 := (Finset.mem_filter.mp hd₁).2
      have h2 := (Finset.mem_filter.mp hd₂).2
      dsimp only at h1 h2 hEq
      rw [dite_eq_left h1, dite_eq_left h2] at hEq
      have hv := genParentEdge_inj hEq
      cases hv
      rfl
  have h4_per_d : ∀ d : Fin D,
      Fintype.card (Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m)) ≤
        4 * (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
          ∃ idx : Fin (2 ^ (D - d.1)),
            IsBadPerm eEquiv (.child d idx .root) (by intro h; cases h) p.2 ∧
              (A.runOrientation eEquiv p.1 p.2).target
                (genParentEdge (.child d idx .root) (by intro h; cases h)) = .root).card := by
    intro d
    have hdisj_targ : (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
          ∃ idx : Fin (2 ^ (D - d.1)),
            IsBadPerm eEquiv (.child d idx .root) (by intro h; cases h) p.2 ∧
              (A.runOrientation eEquiv p.1 p.2).target
                (genParentEdge (.child d idx .root) (by intro h; cases h)) = .root).card =
        ∑ idx : Fin (2 ^ (D - d.1)),
          (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
            IsBadPerm eEquiv (.child d idx .root) (by intro h; cases h) p.2 ∧
              (A.runOrientation eEquiv p.1 p.2).target
                (genParentEdge (.child d idx .root) (by intro h; cases h)) = .root).card := by
      have hbi : (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
            ∃ idx : Fin (2 ^ (D - d.1)),
              IsBadPerm eEquiv (.child d idx .root) (by intro h; cases h) p.2 ∧
                (A.runOrientation eEquiv p.1 p.2).target
                  (genParentEdge (.child d idx .root) (by intro h; cases h)) = .root) =
          Finset.univ.biUnion fun idx : Fin (2 ^ (D - d.1)) =>
            Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
              IsBadPerm eEquiv (.child d idx .root) (by intro h; cases h) p.2 ∧
                (A.runOrientation eEquiv p.1 p.2).target
                  (genParentEdge (.child d idx .root) (by intro h; cases h)) = .root := by
        ext p; simp
      rw [hbi, Finset.card_biUnion]
      intro i₁ _ i₂ _ hne
      exact Finset.disjoint_filter.mpr fun p _ h1 h2 =>
        hne (isBadPerm_root_unique eEquiv d p.2 h1.1 h2.1)
    have hdisj_bad : (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
          ∃ idx : Fin (2 ^ (D - d.1)),
            IsBadPerm eEquiv (.child d idx .root) (by intro h; cases h) p.2).card =
        ∑ idx : Fin (2 ^ (D - d.1)),
          (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
            IsBadPerm eEquiv (.child d idx .root) (by intro h; cases h) p.2).card := by
      have hbi : (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
            ∃ idx : Fin (2 ^ (D - d.1)),
              IsBadPerm eEquiv (.child d idx .root) (by intro h; cases h) p.2) =
          Finset.univ.biUnion fun idx : Fin (2 ^ (D - d.1)) =>
            Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
              IsBadPerm eEquiv (.child d idx .root) (by intro h; cases h) p.2 := by
        ext p; simp
      rw [hbi, Finset.card_biUnion]
      intro i₁ _ i₂ _ hne
      exact Finset.disjoint_filter.mpr fun p _ h1 h2 =>
        hne (isBadPerm_root_unique eEquiv d p.2 h1 h2)
    have hhalf_claim : 2 * (Finset.univ.filter fun p :
            Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
          ∃ idx : Fin (2 ^ (D - d.1)),
            IsBadPerm eEquiv (.child d idx .root) (by intro h; cases h) p.2 ∧
              (A.runOrientation eEquiv p.1 p.2).target
                (genParentEdge (.child d idx .root) (by intro h; cases h)) = .root).card =
        (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
          ∃ idx : Fin (2 ^ (D - d.1)),
            IsBadPerm eEquiv (.child d idx .root) (by intro h; cases h) p.2).card := by
      rw [hdisj_targ, hdisj_bad, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      have h := detAlg_orient_half_of_bad eEquiv A (.child d idx .root) (by intro h; cases h)
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
        Fintype.card_subtype] at h
      exact h
    have hprod_bad : (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
          ∃ idx : Fin (2 ^ (D - d.1)),
            IsBadPerm eEquiv (.child d idx .root) (by intro h; cases h) p.2).card =
        Fintype.card (Equiv.Perm (GenTree D D)) *
          (Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
            ∃ idx : Fin (2 ^ (D - d.1)),
              IsBadPerm eEquiv (.child d idx .root) (by intro h; cases h) π).card := by
      rw [← Finset.card_univ (α := Equiv.Perm (GenTree D D)), ← Finset.card_product]
      congr 1; ext ⟨ψ, π⟩; simp
    have hlem := prob_first_root_edge_bad_ge_half eEquiv d
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hlem
    have htot_m : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin m)) : ℝ) := by
      exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin m)))
    have h2_bad : Fintype.card (Equiv.Perm (Fin m)) ≤
        2 * (Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
          ∃ idx : Fin (2 ^ (D - d.1)),
            IsBadPerm eEquiv (.child d idx .root) (by intro h; cases h) π).card := by
      have hr : (Fintype.card (Equiv.Perm (Fin m)) : ℝ) ≤
          2 * ((Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
            ∃ idx : Fin (2 ^ (D - d.1)),
              IsBadPerm eEquiv (.child d idx .root) (by intro h; cases h) π).card : ℝ) := by
        rw [le_div_iff₀ htot_m] at hlem; linarith
      exact_mod_cast hr
    rw [Fintype.card_prod]
    calc Fintype.card (Equiv.Perm (GenTree D D)) * Fintype.card (Equiv.Perm (Fin m))
        ≤ Fintype.card (Equiv.Perm (GenTree D D)) *
            (2 * (Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
              ∃ idx : Fin (2 ^ (D - d.1)),
                IsBadPerm eEquiv (.child d idx .root) (by intro h; cases h) π).card) :=
          Nat.mul_le_mul_left _ h2_bad
      _ = 2 * (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
            ∃ idx : Fin (2 ^ (D - d.1)),
              IsBadPerm eEquiv (.child d idx .root) (by intro h; cases h) p.2).card := by
          rw [hprod_bad]; ring
      _ = _ := by rw [← hhalf_claim]; ring
  have hsum_Z : D * Fintype.card (Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m)) ≤
      4 * ∑ p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m), Z p := by
    have hswap : ∑ p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m), Z p =
        ∑ d : Fin D, (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
          ∃ idx : Fin (2 ^ (D - d.1)),
            IsBadPerm eEquiv (.child d idx .root) (by intro h; cases h) p.2 ∧
              (A.runOrientation eEquiv p.1 p.2).target
                (genParentEdge (.child d idx .root) (by intro h; cases h)) = .root).card := by
      simp_rw [Z, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    calc D * Fintype.card (Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m))
        = ∑ _d : Fin D, Fintype.card (Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun d _ => h4_per_d d
  have hsum_deg : D * Fintype.card (Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m)) ≤
      4 * ∑ p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m),
        (A.runOrientation eEquiv p.1 p.2).inDegree .root :=
    hsum_Z.trans (Nat.mul_le_mul_left 4 (Finset.sum_le_sum fun p _ => hZ_le_deg p))
  have htot_pos : (0 : ℝ) <
      (Fintype.card (Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m)) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m)))
  rw [le_div_iff₀ htot_pos]
  have hsum_r : (D : ℝ) * (Fintype.card (Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m)) : ℝ) ≤
      4 * ∑ p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m),
        (((A.runOrientation eEquiv p.1 p.2).inDegree .root : ℕ) : ℝ) := by
    exact_mod_cast hsum_deg
  linarith

/-- **Reverse-Markov Constant-Probability Lower Bound on `T̃_D`**:
for ANY `D ≥ 1` and ANY deterministic online algorithm `A : DetGraphAlg (Option (GenTree D D)) m`,
the fraction of `(ψ, π) : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m)` (with super-root `none`
fixed via `liftOptionPerm ψ`) for which `8 * maxLoad < D` is at most `6 / 7` (exact integer form:
`7 * card ≤ 6 * Fintype.card`). -/
theorem card_hung_maxLoad_lt_div_eight_le {D m : ℕ} (hD : 1 ≤ D)
    [Fintype (hungGenTreeGraph D).edgeSet]
    (eEquiv : Fin m ≃ (hungGenTreeGraph D).edgeSet)
    (A : DetGraphAlg (Option (GenTree D D)) m) :
    7 * (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
          8 * (A.runOrientation eEquiv (liftOptionPerm p.1) p.2).maxLoad < D).card ≤
      6 * Fintype.card (Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m)) := by
  classical
  let Z (p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m)) : ℕ :=
    (Finset.univ.filter fun d : Fin D =>
      ∃ idx : Fin (2 ^ (D - d.1)),
        IsBadPermHung eEquiv (.child d idx .root) (by intro h; cases h) p.2 ∧
          (A.runOrientation eEquiv (liftOptionPerm p.1) p.2).target
            (hungLiftEdge (genParentEdge (.child d idx .root) (by intro h; cases h))) =
              some .root).card
  have hZ_le_D : ∀ p, Z p ≤ D := fun p =>
    (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
  have hZ_le_max : ∀ p,
      Z p ≤ (A.runOrientation eEquiv (liftOptionPerm p.1) p.2).maxLoad := by
    intro ⟨ψ, π⟩
    refine le_trans ?_
      ((A.runOrientation eEquiv (liftOptionPerm ψ) π).inDegree_le_maxLoad (some .root))
    rw [GraphOrientation.inDegree_eq_card_filter]
    refine Finset.card_le_card_of_injOn
      (fun d => if h : ∃ idx : Fin (2 ^ (D - d.1)),
          IsBadPermHung eEquiv (.child d idx .root) (by intro h; cases h) π ∧
            (A.runOrientation eEquiv (liftOptionPerm ψ) π).target
              (hungLiftEdge (genParentEdge (.child d idx .root) (by intro h; cases h))) =
                some .root
        then hungLiftEdge (genParentEdge (.child d h.choose .root) (by intro h; cases h))
        else hungLiftEdge (genParentEdge (.child d ⟨0, by positivity⟩ .root) (by intro h; cases h)))
      ?_ ?_
    · intro d hd
      have hex := (Finset.mem_filter.mp hd).2
      dsimp only at hex
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only
      rw [dite_eq_left hex]
      exact hex.choose_spec.2
    · intro d₁ hd₁ d₂ hd₂ hEq
      have h1 := (Finset.mem_filter.mp hd₁).2
      have h2 := (Finset.mem_filter.mp hd₂).2
      dsimp only at h1 h2 hEq
      rw [dite_eq_left h1, dite_eq_left h2] at hEq
      have hlift : genParentEdge (.child d₁ h1.choose .root) (by intro h; cases h) =
          genParentEdge (.child d₂ h2.choose .root) (by intro h; cases h) :=
        Subtype.ext (Sym2.map.injective (Option.some_injective _) (congrArg Subtype.val hEq))
      have hv := genParentEdge_inj hlift
      cases hv
      rfl
  have h4_per_d : ∀ d : Fin D,
      Fintype.card (Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m)) ≤
        4 * (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
          ∃ idx : Fin (2 ^ (D - d.1)),
            IsBadPermHung eEquiv (.child d idx .root) (by intro h; cases h) p.2 ∧
              (A.runOrientation eEquiv (liftOptionPerm p.1) p.2).target
                (hungLiftEdge (genParentEdge (.child d idx .root) (by intro h; cases h))) =
                  some .root).card := by
    intro d
    have hdisj_targ : (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
          ∃ idx : Fin (2 ^ (D - d.1)),
            IsBadPermHung eEquiv (.child d idx .root) (by intro h; cases h) p.2 ∧
              (A.runOrientation eEquiv (liftOptionPerm p.1) p.2).target
                (hungLiftEdge (genParentEdge (.child d idx .root) (by intro h; cases h))) =
                  some .root).card =
        ∑ idx : Fin (2 ^ (D - d.1)),
          (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
            IsBadPermHung eEquiv (.child d idx .root) (by intro h; cases h) p.2 ∧
              (A.runOrientation eEquiv (liftOptionPerm p.1) p.2).target
                (hungLiftEdge (genParentEdge (.child d idx .root) (by intro h; cases h))) =
                  some .root).card := by
      have hbi : (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
            ∃ idx : Fin (2 ^ (D - d.1)),
              IsBadPermHung eEquiv (.child d idx .root) (by intro h; cases h) p.2 ∧
                (A.runOrientation eEquiv (liftOptionPerm p.1) p.2).target
                  (hungLiftEdge (genParentEdge (.child d idx .root) (by intro h; cases h))) =
                    some .root) =
          Finset.univ.biUnion fun idx : Fin (2 ^ (D - d.1)) =>
            Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
              IsBadPermHung eEquiv (.child d idx .root) (by intro h; cases h) p.2 ∧
                (A.runOrientation eEquiv (liftOptionPerm p.1) p.2).target
                  (hungLiftEdge (genParentEdge (.child d idx .root) (by intro h; cases h))) =
                    some .root := by
        ext p; simp
      rw [hbi, Finset.card_biUnion]
      intro i₁ _ i₂ _ hne
      exact Finset.disjoint_filter.mpr fun p _ h1 h2 =>
        hne (isBadPermHung_root_unique eEquiv d p.2 h1.1 h2.1)
    have hdisj_bad : (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
          ∃ idx : Fin (2 ^ (D - d.1)),
            IsBadPermHung eEquiv (.child d idx .root) (by intro h; cases h) p.2).card =
        ∑ idx : Fin (2 ^ (D - d.1)),
          (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
            IsBadPermHung eEquiv (.child d idx .root) (by intro h; cases h) p.2).card := by
      have hbi : (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
            ∃ idx : Fin (2 ^ (D - d.1)),
              IsBadPermHung eEquiv (.child d idx .root) (by intro h; cases h) p.2) =
          Finset.univ.biUnion fun idx : Fin (2 ^ (D - d.1)) =>
            Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
              IsBadPermHung eEquiv (.child d idx .root) (by intro h; cases h) p.2 := by
        ext p; simp
      rw [hbi, Finset.card_biUnion]
      intro i₁ _ i₂ _ hne
      exact Finset.disjoint_filter.mpr fun p _ h1 h2 =>
        hne (isBadPermHung_root_unique eEquiv d p.2 h1 h2)
    have hhalf_claim : 2 * (Finset.univ.filter fun p :
            Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
          ∃ idx : Fin (2 ^ (D - d.1)),
            IsBadPermHung eEquiv (.child d idx .root) (by intro h; cases h) p.2 ∧
              (A.runOrientation eEquiv (liftOptionPerm p.1) p.2).target
                (hungLiftEdge (genParentEdge (.child d idx .root) (by intro h; cases h))) =
                  some .root).card =
        (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
          ∃ idx : Fin (2 ^ (D - d.1)),
            IsBadPermHung eEquiv (.child d idx .root) (by intro h; cases h) p.2).card := by
      rw [hdisj_targ, hdisj_bad, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      have h := detAlg_orient_half_of_bad_hung eEquiv A (.child d idx .root) (by intro h; cases h)
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
        Fintype.card_subtype] at h
      exact h
    have hprod_bad : (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
          ∃ idx : Fin (2 ^ (D - d.1)),
            IsBadPermHung eEquiv (.child d idx .root) (by intro h; cases h) p.2).card =
        Fintype.card (Equiv.Perm (GenTree D D)) *
          (Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
            ∃ idx : Fin (2 ^ (D - d.1)),
              IsBadPermHung eEquiv (.child d idx .root) (by intro h; cases h) π).card := by
      rw [← Finset.card_univ (α := Equiv.Perm (GenTree D D)), ← Finset.card_product]
      congr 1; ext ⟨ψ, π⟩; simp
    have hlem := prob_first_root_edge_bad_hung_ge_half eEquiv d
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hlem
    have htot_m : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin m)) : ℝ) := by
      exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin m)))
    have h2_bad : Fintype.card (Equiv.Perm (Fin m)) ≤
        2 * (Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
          ∃ idx : Fin (2 ^ (D - d.1)),
            IsBadPermHung eEquiv (.child d idx .root) (by intro h; cases h) π).card := by
      have hr : (Fintype.card (Equiv.Perm (Fin m)) : ℝ) ≤
          2 * ((Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
            ∃ idx : Fin (2 ^ (D - d.1)),
              IsBadPermHung eEquiv (.child d idx .root) (by intro h; cases h) π).card : ℝ) := by
        rw [le_div_iff₀ htot_m] at hlem; linarith
      exact_mod_cast hr
    rw [Fintype.card_prod]
    calc Fintype.card (Equiv.Perm (GenTree D D)) * Fintype.card (Equiv.Perm (Fin m))
        ≤ Fintype.card (Equiv.Perm (GenTree D D)) *
            (2 * (Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
              ∃ idx : Fin (2 ^ (D - d.1)),
                IsBadPermHung eEquiv (.child d idx .root) (by intro h; cases h) π).card) :=
          Nat.mul_le_mul_left _ h2_bad
      _ = 2 * (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
            ∃ idx : Fin (2 ^ (D - d.1)),
              IsBadPermHung eEquiv (.child d idx .root) (by intro h; cases h) p.2).card := by
          rw [hprod_bad]; ring
      _ = _ := by rw [← hhalf_claim]; ring
  have hsum_Z : D * Fintype.card (Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m)) ≤
      4 * ∑ p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m), Z p := by
    have hswap : ∑ p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m), Z p =
        ∑ d : Fin D, (Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
          ∃ idx : Fin (2 ^ (D - d.1)),
            IsBadPermHung eEquiv (.child d idx .root) (by intro h; cases h) p.2 ∧
              (A.runOrientation eEquiv (liftOptionPerm p.1) p.2).target
                (hungLiftEdge (genParentEdge (.child d idx .root) (by intro h; cases h))) =
                  some .root).card := by
      simp_rw [Z, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    calc D * Fintype.card (Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m))
        = ∑ _d : Fin D, Fintype.card (Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun d _ => h4_per_d d
  -- Reverse Markov: `2 D N ≤ ∑_p 8 Z(p) ≤ |Good| * D + (N - |Good|) * (8 D)`.
  let Good := Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
    8 * (A.runOrientation eEquiv (liftOptionPerm p.1) p.2).maxLoad < D
  let Bad := Finset.univ.filter fun p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m) =>
    ¬ (8 * (A.runOrientation eEquiv (liftOptionPerm p.1) p.2).maxLoad < D)
  have hsplit : ∑ p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m), 8 * Z p =
      (∑ p ∈ Good, 8 * Z p) + (∑ p ∈ Bad, 8 * Z p) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hgood_sum : ∑ p ∈ Good, 8 * Z p ≤ Good.card * D := by
    calc ∑ p ∈ Good, 8 * Z p ≤ ∑ _p ∈ Good, D := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hlt := (Finset.mem_filter.mp hp).2
          have hz := hZ_le_max p
          omega
      _ = Good.card * D := by rw [Finset.sum_const, smul_eq_mul]
  have hbad_sum : ∑ p ∈ Bad, 8 * Z p ≤ Bad.card * (8 * D) := by
    calc ∑ p ∈ Bad, 8 * Z p ≤ ∑ _p ∈ Bad, (8 * D) :=
          Finset.sum_le_sum fun p _ => Nat.mul_le_mul_left 8 (hZ_le_D p)
      _ = Bad.card * (8 * D) := by rw [Finset.sum_const, smul_eq_mul]
  have hcard_tot : Good.card + Bad.card =
      Fintype.card (Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m)) := by
    have hdisj : Disjoint Good Bad := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.card_univ]
    congr 1; ext p; simp [Good, Bad]; omega
  have h8sum : 2 * D * Fintype.card (Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m)) ≤
      ∑ p : Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m), 8 * Z p := by
    rw [← Finset.mul_sum]
    calc 2 * D * Fintype.card (Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m))
        = 2 * (D * Fintype.card (Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m))) := by ring
      _ ≤ 2 * (4 * ∑ p, Z p) := Nat.mul_le_mul_left 2 hsum_Z
      _ = 8 * ∑ p, Z p := by ring
  have hmulD : (7 * Good.card) * D ≤
      (6 * Fintype.card (Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m))) * D := by
    have h1 : 2 * D * (Good.card + Bad.card) ≤ Good.card * D + Bad.card * (8 * D) := by
      rw [hcard_tot]
      exact h8sum.trans (hsplit.le.trans (Nat.add_le_add hgood_sum hbad_sum))
    have hcomb : 2 * D * (Good.card + Bad.card) + 7 * Good.card * D ≤
        (Good.card * D + Bad.card * (8 * D)) + 7 * Good.card * D :=
      Nat.add_le_add_right h1 _
    have hEqR : (Good.card * D + Bad.card * (8 * D)) + 7 * Good.card * D =
        8 * (Good.card + Bad.card) * D := by ring
    have hEqL : 2 * D * (Good.card + Bad.card) + 7 * Good.card * D =
        (7 * Good.card) * D + 2 * (Good.card + Bad.card) * D := by ring
    rw [hEqL, hEqR] at hcomb
    have hsub : (7 * Good.card) * D ≤ 6 * (Good.card + Bad.card) * D := by
      have : 8 * (Good.card + Bad.card) * D =
          6 * (Good.card + Bad.card) * D + 2 * (Good.card + Bad.card) * D := by ring
      omega
    rwa [hcard_tot] at hsub
  exact Nat.le_of_mul_le_mul_right hmulD (by omega)

end

end Papers.arxiv_2405_07949
