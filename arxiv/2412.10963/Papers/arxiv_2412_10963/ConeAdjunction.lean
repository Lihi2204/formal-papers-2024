module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz Kharoof, "The geometry of simplicial
   distributions on suspension scenarios", arXiv:2412.10963 (v1),
   https://arxiv.org/abs/2412.10963v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_10963/README.md. -/

public import Papers.arxiv_2412_10963.ConeBase
import Mathlib.Tactic.FinCases

/-!
# Cone Simplex Decomposition and Connected Cone–Décalage Adjunction

Formalizes the explicit degreewise simplex decomposition `coneSimplexEquiv` of $CX$,
connectedness (`isConnectedSSet_coneSSet`) and finite generation
(`isFinitelyGeneratedSSet_coneSSet`) of cones, and the connected cone–décalage bijection
(`connectedConeHomEquiv`) $\mathbf{sSet}(X, \mathrm{Dec}^0(Y)) \simeq \mathbf{sSet}(CX, Y)$ from
Section 4.2 of `arXiv:2412.10963v1`.

## Main declarations

- `Papers.arxiv_2412_10963.coneSimplexEquiv`: explicit equivalence
  $(CX)_n \simeq \{c_n\} \sqcup X_n \sqcup \bigsqcup_{k+l+1=n} \{c_k\} \times X_l$.
- `Papers.arxiv_2412_10963.isConnectedSSet_coneSSet`,
  `Papers.arxiv_2412_10963.isFinitelyGeneratedSSet_coneSSet`,
  `Papers.arxiv_2412_10963.finite_coneSSet`: connectedness and finiteness of $CX$.
- `Papers.arxiv_2412_10963.decalageToConstZero_const_of_isConnected`,
  `Papers.arxiv_2412_10963.connectedConeHomEquiv`: connected cone–décalage bijection together
  with its transpose formula and naturality laws.

## Source correspondence

- Section 4.2 of `main.tex` (`arXiv:2412.10963v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_10963

open CategoryTheory Simplicial Opposite

private lemma opp_simplex_cases {P : SimplexCategoryᵒᵖ → Prop}
    (h : ∀ n : ℕ, P (op ⦋n⦌)) (q : SimplexCategoryᵒᵖ) : P q := by
  induction q using Opposite.rec with
  | op q => induction q using SimplexCategory.rec with | _ n => exact h n

private lemma simplexHom_ext {m n : ℕ} {f g : ⦋m⦌ ⟶ ⦋n⦌}
    (h : ∀ u : Fin (m + 1), (f.toOrderHom u : ℕ) = (g.toOrderHom u : ℕ)) : f = g :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun u ↦ Fin.ext (h u)))

private lemma mem_joinFiber_one_of_zero_eq_one {X : SSet.{0}} {n : ℕ}
    {s : (coneSSet X) _⦋n⦌} (h0 : SSet.yonedaEquiv (SSet.join.objEquiv s).p 0 = 1)
    {a : ℕ} (y : Δ[n] _⦋a⦌) :
    y ∈ (SSet.joinFiber (SSet.join.objEquiv s).p 1).obj (op ⦋a⦌) := by
  rw [SSet.mem_joinFiber_iff]; intro t; rw [SSet.stdSimplex.hom_app_apply]
  exact le_antisymm (Fin.le_last _) (h0 ▸ SSet.stdSimplex.monotone_apply _ (Fin.zero_le (y t)))

private lemma coneSimplex_eq_degenerateVertex {X : SSet.{0}} {n : ℕ} {s : (coneSSet X) _⦋n⦌}
    (hs : ∀ t : Fin (n + 1), SSet.yonedaEquiv (SSet.join.objEquiv s).p t = 0) :
    s = coneDegenerateVertex X n := by
  apply SSet.join.objEquiv.injective
  refine SSet.JoinData.ext ?_ (fun _ _ _ _ ↦ stdSimplex_zero_eq _ _) (fun q y hy _ ↦ ?_)
  · apply SSet.yonedaEquiv.injective; refine SSet.stdSimplex.ext _ _ fun t ↦ ?_
    rw [hs t, coneDegenerateVertex_def, objEquiv_inl_app, SSet.JoinData.precomp_p,
      SSet.join.homEquiv_p, SSet.join.inl_π, SSet.yonedaEquiv_comp, SSet.stdSimplex.const_app_apply]
  · exfalso; obtain ⟨q⟩ := q; induction q using SimplexCategory.rec with | _ a =>
      have hy0 := SSet.yonedaEquiv_apply_of_mem_joinFiber hy 0
      rw [hs (y 0)] at hy0; exact absurd hy0 (by decide)

private lemma coneSimplex_eq_coneIncl {X : SSet.{0}} {n : ℕ} {s : (coneSSet X) _⦋n⦌}
    (h0 : SSet.yonedaEquiv (SSet.join.objEquiv s).p 0 = 1) :
    s = (coneIncl X).app (op ⦋n⦌) ((SSet.join.objEquiv s).right.app (op ⦋n⦌)
      ⟨SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{0})), mem_joinFiber_one_of_zero_eq_one h0 _⟩) := by
  apply SSet.join.objEquiv.injective
  refine SSet.JoinData.ext ?_ (fun q y hy _ ↦ ?_) (fun q y hy hy' ↦ ?_)
  · apply SSet.yonedaEquiv.injective; refine SSet.stdSimplex.ext _ _ fun t ↦ ?_
    have h1 : SSet.yonedaEquiv (SSet.join.objEquiv s).p t = 1 :=
      le_antisymm (Fin.le_last _) (h0 ▸ SSet.stdSimplex.monotone_apply _ (Fin.zero_le t))
    rw [h1, coneIncl_def, objEquiv_inr_app, SSet.JoinData.precomp_p, SSet.join.homEquiv_p,
      SSet.join.inr_π, SSet.yonedaEquiv_comp, SSet.stdSimplex.const_app_apply]
  · exfalso; obtain ⟨q⟩ := q; induction q using SimplexCategory.rec with | _ a =>
      have hy0 := SSet.yonedaEquiv_apply_of_mem_joinFiber hy 0
      have h1 : (1 : Fin 2) ≤ SSet.yonedaEquiv (SSet.join.objEquiv s).p (y 0) :=
        h0 ▸ SSet.stdSimplex.monotone_apply _ (Fin.zero_le (y 0))
      rw [hy0] at h1; exact absurd h1 (by decide)
  · obtain ⟨q⟩ := q; induction q using SimplexCategory.rec with | _ a =>
      refine Eq.trans ?_ (coneIncl_right_eval _ y hy').symm
      have hnat := (SSet.join.objEquiv s).right.naturality_apply (SSet.stdSimplex.objEquiv y).op
        ⟨SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{0})), mem_joinFiber_one_of_zero_eq_one h0 _⟩
      refine Eq.trans ?_ hnat; congr 1; apply Subtype.ext; refine SSet.stdSimplex.ext _ _ fun t ↦ ?_
      change y t = ((Δ[n] : SSet.{0}).map (SSet.stdSimplex.objEquiv y).op
        (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{0})))) t
      rw [SSet.stdSimplex.obj_map_apply, SSet.stdSimplex.yonedaEquiv_id_apply]; rfl

private lemma join_split_of_exists_one {n : ℕ} (y : Δ[1] _⦋n⦌) (h0 : y 0 ≠ 1)
    (hex : ∃ j : ℕ, ∃ hj : j < n + 1, y ⟨j, hj⟩ = 1) :
    let j₁ := Nat.find hex
    (j₁ - 1) + (n - j₁) + 1 = n ∧ ∀ t : Fin (n + 1), y t = if (t : ℕ) ≤ j₁ - 1 then 0 else 1 := by
  have hj₁ := Nat.find_spec hex
  have hpos : 0 < Nat.find hex := by
    by_contra hle; have hz : Nat.find hex = 0 := by omega
    exact h0 ((congrArg y (Fin.ext hz.symm)).trans hj₁.2)
  refine ⟨by obtain ⟨hlt, _⟩ := hj₁; omega, fun t ↦ ?_⟩
  by_cases ht : (t : ℕ) ≤ Nat.find hex - 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    by_contra hne0; exact Nat.find_min hex (by omega) ⟨t.isLt, Fin.eq_one_of_ne_zero _ hne0⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht]
    exact le_antisymm (Fin.le_last _)
      (hj₁.2 ▸ SSet.stdSimplex.monotone_apply y (Fin.mk_le_mk.2 (by omega)))

private lemma mem_joinFiber_one_of_split {X : SSet.{0}} {n k l : ℕ} (hkl : k + l + 1 = n)
    {s : (coneSSet X) _⦋n⦌}
    (hp : ∀ t : Fin (n + 1),
      SSet.yonedaEquiv (SSet.join.objEquiv s).p t = if (t : ℕ) ≤ k then 0 else 1) :
    (SSet.stdSimplex.objEquiv.{0}).symm (coneTailIncl k l hkl) ∈
      (SSet.joinFiber (SSet.join.objEquiv s).p 1).obj (op ⦋l⦌) := by
  rw [SSet.mem_joinFiber_iff]; intro u; rw [SSet.stdSimplex.hom_app_apply, hp]
  have hu : k < (((SSet.stdSimplex.objEquiv.{0}).symm (coneTailIncl k l hkl)) u : ℕ) := by
    change k < k + 1 + u.val; omega
  exact ite_eq_right_iff.mpr fun h ↦ absurd hu (not_lt.2 h)

private lemma coneSimplex_eq_coneCellSimplex {X : SSet.{0}} {n k l : ℕ} (hkl : k + l + 1 = n)
    {s : (coneSSet X) _⦋n⦌}
    (hp : ∀ t : Fin (n + 1),
      SSet.yonedaEquiv (SSet.join.objEquiv s).p t = if (t : ℕ) ≤ k then 0 else 1) :
    s = coneCellSimplex k l hkl ((SSet.join.objEquiv s).right.app (op ⦋l⦌)
      ⟨(SSet.stdSimplex.objEquiv.{0}).symm (coneTailIncl k l hkl),
        mem_joinFiber_one_of_split hkl hp⟩) := by
  apply SSet.join.objEquiv.injective
  refine SSet.JoinData.ext ?_ (fun _ _ _ _ ↦ stdSimplex_zero_eq _ _) (fun q y hy hy' ↦ ?_)
  · apply SSet.yonedaEquiv.injective; refine SSet.stdSimplex.ext _ _ fun t ↦ ?_
    rw [hp t, objEquiv_coneCellSimplex_p, yonedaEquiv_stdSimplex_map_apply]; rfl
  · obtain ⟨q⟩ := q; induction q using SimplexCategory.rec with | _ a =>
      refine Eq.trans ?_ (coneCellSimplex_right_eval k l hkl _ y hy').symm
      have hfac : SSet.stdSimplex.objEquiv y =
          (SSet.stdSimplex.objEquiv y ≫ coneShiftHom k l hkl) ≫ coneTailIncl k l hkl := by
        refine simplexHom_ext fun t ↦ ?_
        have hyt := SSet.yonedaEquiv_apply_of_mem_joinFiber hy t; rw [hp] at hyt
        have hgt : k < (y t : ℕ) := by
          by_contra hle; split_ifs at hyt with h
          · exact absurd hyt (by decide)
          · exact h (not_lt.1 hle)
        change (y t : ℕ) = k + 1 + ((y t : ℕ) - (k + 1)); omega
      have hnat := (SSet.join.objEquiv s).right.naturality_apply
        (SSet.stdSimplex.objEquiv y ≫ coneShiftHom k l hkl).op
        ⟨(SSet.stdSimplex.objEquiv.{0}).symm (coneTailIncl k l hkl),
          mem_joinFiber_one_of_split hkl hp⟩
      refine Eq.trans ?_ hnat; congr 1; apply Subtype.ext; refine SSet.stdSimplex.ext _ _ fun t ↦ ?_
      exact Fin.ext (congrArg (fun φ : ⦋a⦌ ⟶ ⦋n⦌ ↦ (φ.toOrderHom t : ℕ)) hfac)

private lemma coneCellSimplex_sigma_eq {X : SSet.{0}} {n k l k' l' : ℕ}
    (hk : k' = k) (hl : l' = l) (hkl : k + l + 1 = n) (hkl' : k' + l' + 1 = n)
    (x : X _⦋l⦌) (y : X _⦋l'⦌)
    (hy : ∀ η : ⦋l'⦌ ⟶ ⦋l⦌,
      (∀ u : Fin (l' + 1), (η.toOrderHom u : ℕ) = u.val) → y = X.map η.op x) :
    (⟨k', l', ⟨y, hkl'⟩⟩ : Σ k l : ℕ, { _x : X _⦋l⦌ // k + l + 1 = n }) = ⟨k, l, ⟨x, hkl⟩⟩ := by
  subst hk; subst hl; have hy' := hy (𝟙 _) fun _ ↦ rfl; rw [op_id, X.map_id] at hy'; subst hy'; rfl

private lemma coneSimplex_exists_one {X : SSet.{0}} {n : ℕ} {s : (coneSSet X) _⦋n⦌}
    (hzero : ¬ ∀ t : Fin (n + 1), SSet.yonedaEquiv (SSet.join.objEquiv s).p t = 0) :
    ∃ j : ℕ, ∃ hj : j < n + 1, SSet.yonedaEquiv (SSet.join.objEquiv s).p ⟨j, hj⟩ = 1 := by
  by_contra hall; push Not at hall
  exact hzero fun t ↦ by by_contra hne0; exact hall t.val t.isLt (Fin.eq_one_of_ne_zero _ hne0)

private noncomputable def coneSimplexToFun (X : SSet.{0}) (n : ℕ) (s : (coneSSet X) _⦋n⦌) :
    Unit ⊕ X _⦋n⦌ ⊕ Σ (k l : ℕ), { _x : X _⦋l⦌ // k + l + 1 = n } :=
  if hzero : ∀ t : Fin (n + 1), SSet.yonedaEquiv (SSet.join.objEquiv s).p t = 0 then Sum.inl ()
  else if h0 : SSet.yonedaEquiv (SSet.join.objEquiv s).p 0 = 1 then
    Sum.inr (Sum.inl ((SSet.join.objEquiv s).right.app (op ⦋n⦌)
      ⟨SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{0})), mem_joinFiber_one_of_zero_eq_one h0 _⟩))
  else
    have hex := coneSimplex_exists_one hzero
    have hs := join_split_of_exists_one (SSet.yonedaEquiv (SSet.join.objEquiv s).p) h0 hex
    Sum.inr (Sum.inr ⟨Nat.find hex - 1, n - Nat.find hex,
      ⟨(SSet.join.objEquiv s).right.app (op ⦋n - Nat.find hex⦌)
        ⟨(SSet.stdSimplex.objEquiv.{0}).symm
          (coneTailIncl (Nat.find hex - 1) (n - Nat.find hex) hs.1),
          mem_joinFiber_one_of_split hs.1 hs.2⟩, hs.1⟩⟩)

private def coneSimplexInvFun (X : SSet.{0}) (n : ℕ) :
    (Unit ⊕ X _⦋n⦌ ⊕ Σ (k l : ℕ), { _x : X _⦋l⦌ // k + l + 1 = n }) → (coneSSet X) _⦋n⦌
  | Sum.inl () => coneDegenerateVertex X n
  | Sum.inr (Sum.inl x) => (coneIncl X).app (op ⦋n⦌) x
  | Sum.inr (Sum.inr ⟨k, l, ⟨x, hkl⟩⟩) => coneCellSimplex k l hkl x

private lemma coneSimplexToFun_left_inv (X : SSet.{0}) (n : ℕ) (s : (coneSSet X) _⦋n⦌) :
    coneSimplexInvFun X n (coneSimplexToFun X n s) = s := by
  dsimp only [coneSimplexToFun]
  split_ifs with hzero h0
  · exact (coneSimplex_eq_degenerateVertex hzero).symm
  · exact (coneSimplex_eq_coneIncl h0).symm
  · exact (coneSimplex_eq_coneCellSimplex _
      (join_split_of_exists_one _ h0 (coneSimplex_exists_one hzero)).2).symm

private lemma coneSimplexToFun_right_inv (X : SSet.{0}) (n : ℕ)
    (r : Unit ⊕ X _⦋n⦌ ⊕ Σ (k l : ℕ), { _x : X _⦋l⦌ // k + l + 1 = n }) :
    coneSimplexToFun X n (coneSimplexInvFun X n r) = r := by
  dsimp only [coneSimplexToFun, coneSimplexInvFun]
  rcases r with ⟨⟩ | x | ⟨k, l, ⟨x, hkl⟩⟩
  · have hz : ∀ t : Fin (n + 1),
        SSet.yonedaEquiv (SSet.join.objEquiv (coneDegenerateVertex X n)).p t = 0 := fun t ↦ by
      rw [coneDegenerateVertex_def, objEquiv_inl_app, SSet.JoinData.precomp_p, SSet.join.homEquiv_p,
        SSet.join.inl_π, SSet.yonedaEquiv_comp, SSet.stdSimplex.const_app_apply]
    split_ifs with h
    · rfl
    · exact absurd hz h
  · have h1 : ∀ t : Fin (n + 1),
        SSet.yonedaEquiv (SSet.join.objEquiv ((coneIncl X).app (op ⦋n⦌) x)).p t = 1 := fun t ↦ by
      rw [coneIncl_def, objEquiv_inr_app, SSet.JoinData.precomp_p, SSet.join.homEquiv_p,
        SSet.join.inr_π, SSet.yonedaEquiv_comp, SSet.stdSimplex.const_app_apply]
    split_ifs with hz h0
    · exact absurd (hz 0) (by rw [h1 0]; decide)
    · congr 2
      refine (coneIncl_right_eval x (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{0}))) _).trans ?_
      have hid : SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{0}))) = 𝟙 ⦋n⦌ :=
        simplexHom_ext fun t ↦ by
          change (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{0})) t : ℕ) = t.val
          rw [SSet.stdSimplex.yonedaEquiv_id_apply]
      rw [hid, op_id, X.map_id]; rfl
    · exact absurd (h1 0) h0
  · have hp : ∀ t : Fin (n + 1), SSet.yonedaEquiv
        (SSet.join.objEquiv (coneCellSimplex k l hkl x)).p t =
        if (t : ℕ) ≤ k then 0 else 1 := fun t ↦ by
      rw [objEquiv_coneCellSimplex_p, yonedaEquiv_stdSimplex_map_apply]; rfl
    have h0 : SSet.yonedaEquiv (SSet.join.objEquiv (coneCellSimplex k l hkl x)).p 0 ≠ 1 := by
      rw [hp 0]; change (if (0 : ℕ) ≤ k then (0 : Fin 2) else 1) ≠ 1; simp
    have hne0 : ¬ ∀ t : Fin (n + 1),
        SSet.yonedaEquiv (SSet.join.objEquiv (coneCellSimplex k l hkl x)).p t = 0 := by
      intro hz; have h1 := hz ⟨k + 1, by omega⟩; rw [hp ⟨k + 1, by omega⟩] at h1
      change (if k + 1 ≤ k then (0 : Fin 2) else 1) = 0 at h1; simp at h1
    split_ifs with hz
    · exact absurd hz hne0
    · congr 2
      have hfind : Nat.find (coneSimplex_exists_one hz) = k + 1 := by
        refine (Nat.find_eq_iff (coneSimplex_exists_one hz)).2 ⟨⟨by omega, by
          rw [hp ⟨k + 1, by omega⟩]
          change (if (k + 1 : ℕ) ≤ k then (0 : Fin 2) else 1) = 1
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)⟩,
          fun m hm ⟨hlt, hmeq⟩ ↦ ?_⟩
        rw [hp ⟨m, hlt⟩] at hmeq; change (if m ≤ k then (0 : Fin 2) else 1) = 1 at hmeq
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h (by omega)] at hmeq; exact absurd hmeq (by decide)
      refine coneCellSimplex_sigma_eq (by omega) (by omega) hkl _ x _ fun η hη ↦ ?_
      refine (coneCellSimplex_right_eval k l hkl x _ _).trans ?_
      refine congrArg (fun g : ⦋n - Nat.find (coneSimplex_exists_one hz)⦌ ⟶ ⦋l⦌ ↦
        X.map g.op x) (simplexHom_ext fun u ↦ ?_)
      rw [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        Equiv.apply_symm_apply]
      have hsub : Nat.find (coneSimplex_exists_one hz) - 1 + 1 + u.val - (k + 1) = u.val := by
        omega
      change Nat.find (coneSimplex_exists_one hz) - 1 + 1 + u.val - (k + 1) =
        (η.toOrderHom u).val
      rw [hsub, hη u]

/-- Explicit degreewise simplex equivalence
$(CX)_n \simeq \{c_n\} \sqcup X_n \sqcup \bigsqcup_{k + l + 1 = n} \{c_k\} \times X_l$. -/
noncomputable def coneSimplexEquiv (X : SSet.{0}) (n : ℕ) :
    (coneSSet X) _⦋n⦌ ≃ Unit ⊕ X _⦋n⦌ ⊕ Σ (k l : ℕ), { _x : X _⦋l⦌ // k + l + 1 = n } where
  toFun := coneSimplexToFun X n
  invFun := coneSimplexInvFun X n
  left_inv := coneSimplexToFun_left_inv X n
  right_inv := coneSimplexToFun_right_inv X n

@[simp] theorem coneSimplexEquiv_symm_inl (X : SSet.{0}) (n : ℕ) :
    (coneSimplexEquiv X n).symm (Sum.inl ()) = coneDegenerateVertex X n := by rfl
@[simp] theorem coneSimplexEquiv_symm_inr_inl {X : SSet.{0}} {n : ℕ} (x : X _⦋n⦌) :
    (coneSimplexEquiv X n).symm (Sum.inr (Sum.inl x)) = (coneIncl X).app (op ⦋n⦌) x := by rfl
@[simp] theorem coneSimplexEquiv_symm_inr_inr {X : SSet.{0}} {n k l : ℕ} (hkl : k + l + 1 = n)
    (x : X _⦋l⦌) :
    (coneSimplexEquiv X n).symm (Sum.inr (Sum.inr ⟨k, l, ⟨x, hkl⟩⟩)) =
      coneCellSimplex k l hkl x := by rfl
@[simp] theorem coneSimplexEquiv_coneDegenerateVertex (X : SSet.{0}) (n : ℕ) :
    coneSimplexEquiv X n (coneDegenerateVertex X n) = Sum.inl () := by
  rw [← coneSimplexEquiv_symm_inl, Equiv.apply_symm_apply]
@[simp] theorem coneSimplexEquiv_coneIncl {X : SSet.{0}} {n : ℕ} (x : X _⦋n⦌) :
    coneSimplexEquiv X n ((coneIncl X).app (op ⦋n⦌) x) = Sum.inr (Sum.inl x) := by
  rw [← coneSimplexEquiv_symm_inr_inl, Equiv.apply_symm_apply]
@[simp] theorem coneSimplexEquiv_coneCellSimplex {X : SSet.{0}} {n k l : ℕ} (hkl : k + l + 1 = n)
    (x : X _⦋l⦌) :
    coneSimplexEquiv X n (coneCellSimplex k l hkl x) = Sum.inr (Sum.inr ⟨k, l, ⟨x, hkl⟩⟩) := by
  rw [← coneSimplexEquiv_symm_inr_inr (hkl := hkl), Equiv.apply_symm_apply]
@[simp] theorem coneSimplexEquiv_conePairSimplex {X : SSet.{0}} {n : ℕ} (x : X _⦋n⦌) :
    coneSimplexEquiv X (n + 1) (conePairSimplex x) =
      Sum.inr (Sum.inr ⟨0, n, ⟨x, by omega⟩⟩) :=
  coneSimplexEquiv_coneCellSimplex (k := 0) (l := n) (by omega) x

/-- Every cone $CX$ is connected (`IsConnectedSSet (coneSSet X)`), even when $X$ is empty or
disconnected. -/
theorem isConnectedSSet_coneSSet (X : SSet.{0}) : IsConnectedSSet (coneSSet X) := by
  rw [isConnectedSSet_iff_isConnected, SSet.isConnected_iff]
  refine ⟨⟨fun a b ↦ ?_⟩, SSet.Nonempty.mk (coneVertex X)⟩
  have hvertex : ∀ u : (coneSSet X) _⦋0⦌, SSet.π₀.mk u = SSet.π₀.mk (coneVertex X) := fun u ↦ by
    obtain ⟨r, rfl⟩ := (coneSimplexEquiv X 0).symm.surjective u
    rcases r with ⟨⟩ | x | ⟨k, l, ⟨_, hkl⟩⟩
    · rw [coneSimplexEquiv_symm_inl, coneDegenerateVertex_zero]
    · rw [coneSimplexEquiv_symm_inr_inl, ← conePairSimplex_δ_zero, ← conePairSimplex_δ_one_zero x]
      exact (SSet.π₀.sound (SSet.Edge.mk' (conePairSimplex x))).symm
    · omega
  induction a using SSet.π₀.rec with | mk u =>
  induction b using SSet.π₀.rec with | mk v => exact (hvertex u).trans (hvertex v).symm

private lemma coneCellSimplex_eq_map_conePairSimplex {X : SSet.{0}} {n k l : ℕ}
    (hkl : k + l + 1 = n) (x : X _⦋l⦌) :
    coneCellSimplex k l hkl x =
      (coneSSet X).map (coneCollapseHom k l hkl).op (conePairSimplex x) := by
  rw [conePairSimplex_def, coneCellSimplex_map_split (k := 0) (l := l) (k' := k) (l' := l)
    (by omega) hkl x (coneCollapseHom k l hkl)]
  · have hid : coneTailIncl k l hkl ≫ coneCollapseHom k l hkl ≫ coneShiftHom 0 l (by omega) =
        𝟙 ⦋l⦌ := simplexHom_ext fun u ↦ by
      have hu := u.isLt
      change (if (k + 1 + u.val : ℕ) ≤ k then (0 : Fin (l + 2))
        else ⟨k + 1 + u.val - k, by omega⟩).val - 1 = u.val
      split_ifs <;> simp <;> omega
    rw [hid, op_id, X.map_id]; rfl
  · intro t
    change (t : ℕ) ≤ k ↔
      (if (t : ℕ) ≤ k then (0 : Fin (l + 2)) else ⟨t.val - k, by omega⟩).val ≤ 0
    split_ifs <;> simp <;> omega

/-- If $X$ is finitely generated (`IsFinitelyGeneratedSSet X`), then its cone $CX$ is finitely
generated (`IsFinitelyGeneratedSSet (coneSSet X)`). -/
theorem isFinitelyGeneratedSSet_coneSSet {X : SSet.{0}} (hX : IsFinitelyGeneratedSSet X) :
    IsFinitelyGeneratedSSet (coneSSet X) := by
  classical
  rw [isFinitelyGeneratedSSet_iff] at hX ⊢; rcases hX with ⟨G, hG⟩
  refine ⟨insert ⟨0, coneVertex X⟩ (G.image fun g ↦ ⟨g.1 + 1, conePairSimplex g.2⟩),
    fun n s ↦ ?_⟩
  obtain ⟨r, rfl⟩ := (coneSimplexEquiv X n).symm.surjective s
  rcases r with ⟨⟩ | x | ⟨k, l, ⟨x, hkl⟩⟩
  · refine ⟨⟨0, coneVertex X⟩, Finset.mem_insert_self _ _, SimplexCategory.const ⦋n⦌ ⦋0⦌ 0, ?_⟩
    rw [coneSimplexEquiv_symm_inl]; exact coneDegenerateVertex_map X _
  · rcases hG n x with ⟨g, hg, θ, rfl⟩
    refine ⟨⟨g.1 + 1, conePairSimplex g.2⟩,
      Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨g, hg, rfl⟩), θ ≫ SimplexCategory.δ 0, ?_⟩
    change (coneSSet X).map θ.op ((coneSSet X).δ 0 (conePairSimplex g.2)) = _
    rw [conePairSimplex_δ_zero, ← NatTrans.naturality_apply, coneSimplexEquiv_symm_inr_inl]
  · rcases hG l x with ⟨g, hg, θ, rfl⟩
    refine ⟨⟨g.1 + 1, conePairSimplex g.2⟩,
      Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨g, hg, rfl⟩),
      coneCollapseHom k l hkl ≫ SimplexCategory.joinInitialVertex.map θ, ?_⟩
    change (coneSSet X).map (coneCollapseHom k l hkl).op ((coneSSet X).map
      (SimplexCategory.joinInitialVertex.map θ).op (conePairSimplex g.2)) = _
    rw [conePairSimplex_map, ← coneCellSimplex_eq_map_conePairSimplex,
      coneSimplexEquiv_symm_inr_inr]

/-- If $X$ is a finite simplicial set (`SSet.Finite X`), then its cone $CX$ is finite. -/
theorem finite_coneSSet {X : SSet.{0}} (hX : X.Finite) : (coneSSet X).Finite :=
  (isFinitelyGeneratedSSet_iff_finite _).1
    (isFinitelyGeneratedSSet_coneSSet ((isFinitelyGeneratedSSet_iff_finite _).2 hX))

/-! ### 5. Connected Cone–Décalage Adjunction -/

/-- For a connected simplicial set $X$ and any simplicial map
$\varphi \colon X \to \mathrm{Dec}^0(Y)$, the composite $X \xrightarrow{\varphi}
\mathrm{Dec}^0(Y) \xrightarrow{\mathrm{decalageToConstZero}} Y_0$ is independent of the
simplex and its dimension. -/
theorem decalageToConstZero_const_of_isConnected {X Y : SSet.{0}} (hX : IsConnectedSSet X)
    (φ : X ⟶ (SimplicialObject.decalage (Type 0)).obj Y) {n₁ n₂ : ℕ}
    (x₁ : X _⦋n₁⦌) (x₂ : X _⦋n₂⦌) :
    Y.map (SimplexCategory.const ⦋0⦌ ⦋n₁ + 1⦌ 0).op (φ.app (op ⦋n₁⦌) x₁) =
      Y.map (SimplexCategory.const ⦋0⦌ ⦋n₂ + 1⦌ 0).op (φ.app (op ⦋n₂⦌) x₂) := by
  let ψ : X ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (Y _⦋0⦌) :=
    φ ≫ SimplicialObject.decalageToConstZero Y
  have hconst : ∀ {n : ℕ} (x : X _⦋n⦌),
      Y.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op (φ.app (op ⦋n⦌) x) =
        ψ.app (op ⦋0⦌) (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x) := fun {n} x ↦ by
    have h₁ : ψ.app (op ⦋n⦌) x =
        Y.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op (φ.app (op ⦋n⦌) x) := by
      dsimp only [ψ]; rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
        SimplicialObject.decalageToConstZero_app_op_mk]; rfl
    exact h₁.symm.trans (ψ.naturality_apply (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x).symm
  let χ : SSet.π₀ X → Y _⦋0⦌ := SSet.π₀.lift (fun u : X _⦋0⦌ ↦ ψ.app (op ⦋0⦌) u)
    (fun u v e ↦ calc
      ψ.app (op ⦋0⦌) u = ψ.app (op ⦋0⦌) (X.δ 1 e.edge) := congrArg (ψ.app (op ⦋0⦌)) e.src_eq.symm
      _ = ψ.app (op ⦋0⦌) (X.δ 0 e.edge) :=
        (ψ.naturality_apply (SimplexCategory.δ 1).op e.edge).trans
          (ψ.naturality_apply (SimplexCategory.δ 0).op e.edge).symm
      _ = ψ.app (op ⦋0⦌) v := congrArg (ψ.app (op ⦋0⦌)) e.tgt_eq)
  have hverts : ∀ u v : X _⦋0⦌, ψ.app (op ⦋0⦌) u = ψ.app (op ⦋0⦌) v := fun u v ↦ by
    let _ : X.IsConnected := (isConnectedSSet_iff_isConnected X).1 hX
    exact congrArg χ (Subsingleton.elim (SSet.π₀.mk u) (SSet.π₀.mk v))
  exact (hconst x₁).trans ((hverts _ _).trans (hconst x₂).symm)

private lemma exists_cone_split_of_mixed {m n k : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (hnle : ¬ ∀ t : Fin (m + 1), (θ.toOrderHom t : ℕ) ≤ k)
    (hngt : ¬ ∀ t : Fin (m + 1), k < (θ.toOrderHom t : ℕ)) :
    ∃ k' l' : ℕ, ∃ _hkl' : k' + l' + 1 = m,
      ∀ t : Fin (m + 1), (t : ℕ) ≤ k' ↔ (θ.toOrderHom t : ℕ) ≤ k := by
  have hex : ∃ j : ℕ, ∃ hj : j < m + 1, k < (θ.toOrderHom ⟨j, hj⟩ : ℕ) := by
    by_contra hall; push Not at hall; exact hnle fun t ↦ hall t.val t.isLt
  have h0 : (θ.toOrderHom 0 : ℕ) ≤ k := by
    by_contra hlt; exact hngt fun t ↦
      lt_of_lt_of_le (not_le.1 hlt) (Fin.le_def.1 (θ.toOrderHom.monotone (Fin.zero_le t)))
  have hpos : 0 < Nat.find hex := by
    by_contra hz; have hz0 : Nat.find hex = 0 := by omega
    rcases Nat.find_spec hex with ⟨hlt, hk⟩
    have hzfin : (0 : Fin (m + 1)) = ⟨Nat.find hex, hlt⟩ := Fin.ext hz0.symm
    rw [hzfin] at h0; exact absurd hk (not_lt.2 h0)
  have hlt_m : Nat.find hex < m + 1 := (Nat.find_spec hex).1
  refine ⟨Nat.find hex - 1, m - Nat.find hex, by omega, fun t ↦ ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩⟩
  · by_contra hkt
    exact Nat.find_min hex (by omega : (t : ℕ) < Nat.find hex) ⟨t.isLt, not_le.1 hkt⟩
  · by_contra hk'
    have hle' : (⟨Nat.find hex, hlt_m⟩ : Fin (m + 1)) ≤ t := Fin.mk_le_mk.2 (by omega)
    exact absurd (lt_of_lt_of_le (Nat.find_spec hex).2 (Fin.le_def.1 (θ.toOrderHom.monotone hle')))
      (not_lt.2 ht)

private noncomputable def coneFromDecalageFun {X Y : SSet.{0}} (hX : IsConnectedSSet X)
    (φ : X ⟶ (SimplicialObject.decalage (Type 0)).obj Y) (n : ℕ)
    (s : (coneSSet X) _⦋n⦌) : Y _⦋n⦌ :=
  let x₀ : X _⦋0⦌ := Classical.choice ((isConnectedSSet_iff X).1 hX).1
  match coneSimplexEquiv X n s with
  | Sum.inl () => Y.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (Y.δ 1 (φ.app (op ⦋0⦌) x₀))
  | Sum.inr (Sum.inl x) => Y.δ 0 (φ.app (op ⦋n⦌) x)
  | Sum.inr (Sum.inr ⟨k, l, ⟨x, hkl⟩⟩) => Y.map (coneCollapseHom k l hkl).op (φ.app (op ⦋l⦌) x)

private lemma coneFromDecalageFun_degenerate {X Y : SSet.{0}} (hX : IsConnectedSSet X)
    (φ : X ⟶ (SimplicialObject.decalage (Type 0)).obj Y) (n : ℕ) :
    coneFromDecalageFun hX φ n (coneDegenerateVertex X n) =
      Y.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
        (Y.δ 1 (φ.app (op ⦋0⦌) (Classical.choice ((isConnectedSSet_iff X).1 hX).1))) := by
  dsimp only [coneFromDecalageFun]; rw [coneSimplexEquiv_coneDegenerateVertex]

private lemma coneFromDecalageFun_coneIncl {X Y : SSet.{0}} (hX : IsConnectedSSet X)
    (φ : X ⟶ (SimplicialObject.decalage (Type 0)).obj Y) {n : ℕ} (x : X _⦋n⦌) :
    coneFromDecalageFun hX φ n ((coneIncl X).app (op ⦋n⦌) x) = Y.δ 0 (φ.app (op ⦋n⦌) x) := by
  dsimp only [coneFromDecalageFun]; rw [coneSimplexEquiv_coneIncl]

private lemma coneFromDecalageFun_coneCell {X Y : SSet.{0}} (hX : IsConnectedSSet X)
    (φ : X ⟶ (SimplicialObject.decalage (Type 0)).obj Y) {n k l : ℕ} (hkl : k + l + 1 = n)
    (x : X _⦋l⦌) :
    coneFromDecalageFun hX φ n (coneCellSimplex k l hkl x) =
      Y.map (coneCollapseHom k l hkl).op (φ.app (op ⦋l⦌) x) := by
  dsimp only [coneFromDecalageFun]; rw [coneSimplexEquiv_coneCellSimplex]

private lemma coneFromDecalageFun_naturality {X Y : SSet.{0}} (hX : IsConnectedSSet X)
    (φ : X ⟶ (SimplicialObject.decalage (Type 0)).obj Y) {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (s : (coneSSet X) _⦋n⦌) :
    coneFromDecalageFun hX φ m ((coneSSet X).map θ.op s) =
      Y.map θ.op (coneFromDecalageFun hX φ n s) := by
  obtain ⟨r, rfl⟩ := (coneSimplexEquiv X n).symm.surjective s
  rcases r with ⟨⟩ | x | ⟨k, l, ⟨x, hkl⟩⟩
  · rw [coneSimplexEquiv_symm_inl, coneDegenerateVertex_map, coneFromDecalageFun_degenerate,
      coneFromDecalageFun_degenerate, ← Functor.map_comp_apply, ← op_comp]
    exact congrArg (fun g : ⦋m⦌ ⟶ ⦋0⦌ ↦ Y.map g.op _)
      (simplexHom_ext fun _ ↦ congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm))
  · rw [coneSimplexEquiv_symm_inr_inl, ← NatTrans.naturality_apply, coneFromDecalageFun_coneIncl,
      coneFromDecalageFun_coneIncl, φ.naturality_apply θ.op x]
    have hnat := ((SimplicialObject.decalageForget (Type 0)).app Y).naturality_apply
      θ.op (φ.app (op ⦋n⦌) x)
    simp only [SimplicialObject.decalageForget_app_app_op_mk] at hnat; exact hnat
  · let y₀ : Y _⦋l + 1⦌ := φ.app (op ⦋l⦌) x
    rw [coneSimplexEquiv_symm_inr_inr, coneFromDecalageFun_coneCell]
    suffices hgoal :
        coneFromDecalageFun hX φ m ((coneSSet X).map θ.op (coneCellSimplex k l hkl x)) =
          Y.map (θ ≫ coneCollapseHom k l hkl).op y₀ from
      hgoal.trans (Functor.map_comp_apply Y (coneCollapseHom k l hkl).op θ.op y₀)
    by_cases hle : ∀ t : Fin (m + 1), (θ.toOrderHom t : ℕ) ≤ k
    · rw [coneCellSimplex_map_of_le hkl x θ hle, coneFromDecalageFun_degenerate]
      have h0 : Y.δ 1 (φ.app (op ⦋0⦌) (Classical.choice ((isConnectedSSet_iff X).1 hX).1)) =
          Y.map (SimplexCategory.const ⦋0⦌ ⦋l + 1⦌ 0).op y₀ := by
        rw [← SimplicialObject.decalageToConstZero_app_op_mk_zero,
          SimplicialObject.decalageToConstZero_app_op_mk]
        exact decalageToConstZero_const_of_isConnected hX φ _ x
      rw [h0]
      refine (Functor.map_comp_apply Y (SimplexCategory.const ⦋0⦌ ⦋l + 1⦌ 0).op
        (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op y₀).symm.trans ?_
      refine congrArg (fun g : ⦋m⦌ ⟶ ⦋l + 1⦌ ↦ Y.map g.op y₀) (simplexHom_ext fun t ↦ ?_)
      have hθlt : (θ.toOrderHom t : ℕ) < n + 1 := (θ.toOrderHom t).isLt
      change 0 = (if (θ.toOrderHom t : ℕ) ≤ k then (0 : Fin (l + 2))
        else ⟨(θ.toOrderHom t).val - k, by omega⟩).val
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (hle t) h]; rfl
    · by_cases hgt : ∀ t : Fin (m + 1), k < (θ.toOrderHom t : ℕ)
      · rw [coneCellSimplex_map_of_gt hkl x θ hgt, coneFromDecalageFun_coneIncl,
          φ.naturality_apply (θ ≫ coneShiftHom k l hkl).op x]
        have hnat := ((SimplicialObject.decalageForget (Type 0)).app Y).naturality_apply
          (θ ≫ coneShiftHom k l hkl).op (φ.app (op ⦋l⦌) x)
        simp only [SimplicialObject.decalageForget_app_app_op_mk] at hnat
        refine hnat.trans ((Functor.map_comp_apply Y (SimplexCategory.δ 0).op
          (θ ≫ coneShiftHom k l hkl).op y₀).symm.trans ?_)
        refine congrArg (fun g : ⦋m⦌ ⟶ ⦋l + 1⦌ ↦ Y.map g.op y₀) (simplexHom_ext fun t ↦ ?_)
        have ht := hgt t; have hθlt : (θ.toOrderHom t : ℕ) < n + 1 := (θ.toOrderHom t).isLt
        change ((0 : Fin (l + 2)).succAbove ⟨(θ.toOrderHom t).val - (k + 1), by omega⟩).val =
          (if (θ.toOrderHom t : ℕ) ≤ k then (0 : Fin (l + 2))
            else ⟨(θ.toOrderHom t).val - k, by omega⟩).val
        rw [fin_val_succAbove, Fin.val_zero,
          ite_eq_right_iff.mpr fun h ↦ absurd ht (not_lt.2 h)]
        split_ifs <;> dsimp <;> omega
      · obtain ⟨k', l', hkl', hiff⟩ := exists_cone_split_of_mixed θ hle hgt
        rw [coneCellSimplex_map_split (k' := k') (l' := l') hkl hkl' x θ hiff,
          coneFromDecalageFun_coneCell]
        let η : ⦋l'⦌ ⟶ ⦋l⦌ := coneTailIncl k' l' hkl' ≫ θ ≫ coneShiftHom k l hkl
        rw [φ.naturality_apply η.op x]
        refine (Functor.map_comp_apply Y (SimplexCategory.joinInitialVertex.map η).op
          (coneCollapseHom k' l' hkl').op y₀).symm.trans ?_
        refine congrArg (fun g : ⦋m⦌ ⟶ ⦋l + 1⦌ ↦ Y.map g.op y₀) (simplexHom_ext fun t ↦ ?_)
        have hθlt : (θ.toOrderHom t : ℕ) < n + 1 := (θ.toOrderHom t).isLt
        by_cases ht : (t : ℕ) ≤ k'
        · have hθt : (θ.toOrderHom t : ℕ) ≤ k := (hiff t).1 ht
          have hc0 : (coneCollapseHom k' l' hkl').toOrderHom t = (0 : Fin (l' + 2)) := by
            apply Fin.ext
            change (if (t : ℕ) ≤ k' then (0 : Fin (l' + 2)) else ⟨t.val - k', by omega⟩).val = 0
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]; rfl
          have hmap0 : ((SimplexCategory.joinInitialVertex.map η).toOrderHom
              ⟨((coneCollapseHom k' l' hkl').toOrderHom t).val,
                ((coneCollapseHom k' l' hkl').toOrderHom t).isLt⟩ : ℕ) = 0 := by
            have hidx : (⟨((coneCollapseHom k' l' hkl').toOrderHom t).val,
                ((coneCollapseHom k' l' hkl').toOrderHom t).isLt⟩ :
                Fin ((SimplexCategory.joinInitialVertex.obj ⦋l'⦌).len + 1)) = 0 :=
              Fin.ext (congrArg Fin.val hc0)
            rw [hidx, SimplexCategory.joinInitialVertex_map_zero]; rfl
          change ((SimplexCategory.joinInitialVertex.map η).toOrderHom
            ((coneCollapseHom k' l' hkl').toOrderHom t) : ℕ) =
            (if (θ.toOrderHom t : ℕ) ≤ k then (0 : Fin (l + 2))
              else ⟨(θ.toOrderHom t).val - k, by omega⟩).val
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hθt h]
          exact hmap0
        · have hθt : ¬ (θ.toOrderHom t : ℕ) ≤ k := fun h ↦ ht ((hiff t).2 h)
          let u : Fin (l' + 1) := ⟨t.val - (k' + 1), by omega⟩
          have hcu : ((coneCollapseHom k' l' hkl').toOrderHom t : ℕ) = u.succ.val := by
            change (if (t : ℕ) ≤ k' then (0 : Fin (l' + 2))
              else ⟨t.val - k', by omega⟩).val = t.val - (k' + 1) + 1
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht)]; dsimp; omega
          have htu : (coneTailIncl k' l' hkl').toOrderHom u = t := by
            apply Fin.ext
            change k' + 1 + (t.val - (k' + 1)) = t.val
            omega
          have hmapu : ((SimplexCategory.joinInitialVertex.map η).toOrderHom
              ((coneCollapseHom k' l' hkl').toOrderHom t) : ℕ) =
              (η.toOrderHom u).val + 1 := by
            have hstep : ((SimplexCategory.joinInitialVertex.map η).toOrderHom
                ((coneCollapseHom k' l' hkl').toOrderHom t) : ℕ) =
                ((SimplexCategory.joinInitialVertex.map η).toOrderHom u.succ : ℕ) :=
              congrArg (fun a : Fin (l' + 2) ↦
                ((SimplexCategory.joinInitialVertex.map η).toOrderHom a : ℕ)) (Fin.ext hcu)
            rw [hstep, SimplexCategory.joinInitialVertex_map_succ]; rfl
          change ((SimplexCategory.joinInitialVertex.map η).toOrderHom
            ((coneCollapseHom k' l' hkl').toOrderHom t) : ℕ) =
            (if (θ.toOrderHom t : ℕ) ≤ k then (0 : Fin (l + 2))
              else ⟨(θ.toOrderHom t).val - k, by omega⟩).val
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hθt]
          have hηu : (η.toOrderHom u : ℕ) = (θ.toOrderHom t).val - (k + 1) := by
            change ((coneShiftHom k l hkl).toOrderHom
              (θ.toOrderHom ((coneTailIncl k' l' hkl').toOrderHom u)) : ℕ) = _
            rw [htu]; rfl
          change _ = (θ.toOrderHom t).val - k
          rw [hmapu, hηu]; omega

private noncomputable def coneFromDecalage {X Y : SSet.{0}} (hX : IsConnectedSSet X)
    (φ : X ⟶ (SimplicialObject.decalage (Type 0)).obj Y) : coneSSet X ⟶ Y :=
  ssetHomMk (coneFromDecalageFun hX φ) (coneFromDecalageFun_naturality hX φ)

/-- Connected cone–décalage bijection:
for a connected simplicial set $X$ (`IsConnectedSSet X`) and any simplicial set $Y$,
$\mathbf{sSet}(X, \mathrm{Dec}^0(Y)) \simeq \mathbf{sSet}(CX, Y)$, sending $\varphi$ to
$\varphi'$ with $\varphi'_{n+1}(c, x) = \varphi_n(x)$. -/
noncomputable def connectedConeHomEquiv {X : SSet.{0}} (hX : IsConnectedSSet X) (Y : SSet.{0}) :
    (X ⟶ (SimplicialObject.decalage (Type 0)).obj Y) ≃ (coneSSet X ⟶ Y) where
  toFun := coneFromDecalage hX
  invFun ψ := conePairMap X ≫ (SimplicialObject.decalage (Type 0)).map ψ
  left_inv φ := by
    refine SSet.hom_ext (opp_simplex_cases fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    change coneFromDecalageFun hX φ (n + 1) (coneCellSimplex 0 n (by omega) x) = φ.app (op ⦋n⦌) x
    rw [coneFromDecalageFun_coneCell]
    have hid : coneCollapseHom 0 n (by omega : 0 + n + 1 = n + 1) = 𝟙 ⦋n + 1⦌ :=
      simplexHom_ext fun j ↦ by
        change (if (j : ℕ) ≤ 0 then (0 : Fin (n + 2)) else ⟨j.val - 0, by omega⟩).val = j.val
        split_ifs with hj
        · simp [Nat.le_zero.mp hj]
        · rfl
    rw [hid, op_id, Y.map_id]; rfl
  right_inv ψ := by
    refine SSet.hom_ext (opp_simplex_cases fun n ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_)
    obtain ⟨r, rfl⟩ := (coneSimplexEquiv X n).symm.surjective s
    change coneFromDecalageFun hX (conePairMap X ≫ (SimplicialObject.decalage (Type 0)).map ψ)
      n ((coneSimplexEquiv X n).symm r) = _
    rcases r with ⟨⟩ | x | ⟨k, l, ⟨x, hkl⟩⟩
    · rw [coneSimplexEquiv_symm_inl, coneFromDecalageFun_degenerate]
      let x₀ := Classical.choice ((isConnectedSSet_iff X).1 hX).1
      change Y.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
          (Y.map (SimplexCategory.δ 1).op (ψ.app (op ⦋1⦌) (conePairSimplex x₀))) =
        ψ.app (op ⦋n⦌) (coneDegenerateVertex X n)
      rw [← ψ.naturality_apply (SimplexCategory.δ 1).op (conePairSimplex x₀),
        show (coneSSet X).map (SimplexCategory.δ 1).op (conePairSimplex x₀) =
          (coneSSet X).δ 1 (conePairSimplex x₀) from rfl,
        conePairSimplex_δ_one_zero, ← ψ.naturality_apply (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op,
        ← coneDegenerateVertex_zero, coneDegenerateVertex_map]
    · rw [coneSimplexEquiv_symm_inr_inl, coneFromDecalageFun_coneIncl]
      change Y.map (SimplexCategory.δ 0).op (ψ.app (op ⦋n + 1⦌) (conePairSimplex x)) = _
      rw [← ψ.naturality_apply (SimplexCategory.δ 0).op (conePairSimplex x),
        show (coneSSet X).map (SimplexCategory.δ 0).op (conePairSimplex x) =
          (coneSSet X).δ 0 (conePairSimplex x) from rfl, conePairSimplex_δ_zero]
    · rw [coneSimplexEquiv_symm_inr_inr, coneFromDecalageFun_coneCell]
      change Y.map (coneCollapseHom k l hkl).op (ψ.app (op ⦋l + 1⦌) (conePairSimplex x)) = _
      rw [← ψ.naturality_apply (coneCollapseHom k l hkl).op (conePairSimplex x),
        ← coneCellSimplex_eq_map_conePairSimplex]

/-- Transpose identity: $\varphi'_{n+1}(c, x) = \varphi_n(x)$. -/
@[simp, grind =] theorem connectedConeHomEquiv_conePairSimplex {X : SSet.{0}}
    (hX : IsConnectedSSet X) {Y : SSet.{0}}
    (φ : X ⟶ (SimplicialObject.decalage (Type 0)).obj Y) {n : ℕ} (x : X _⦋n⦌) :
    (connectedConeHomEquiv hX Y φ).app (op ⦋n + 1⦌) (conePairSimplex x) = φ.app (op ⦋n⦌) x :=
  congrArg (fun f : X ⟶ (SimplicialObject.decalage (Type 0)).obj Y ↦ f.app (op ⦋n⦌) x)
    ((connectedConeHomEquiv hX Y).left_inv φ)

/-- The inverse of `connectedConeHomEquiv hX Y` sends $\psi \colon CX \to Y$ to
`conePairMap X ≫ (decalage (Type 0)).map ψ`. -/
theorem connectedConeHomEquiv_symm_apply {X : SSet.{0}} (hX : IsConnectedSSet X) {Y : SSet.{0}}
    (ψ : coneSSet X ⟶ Y) :
    (connectedConeHomEquiv hX Y).symm ψ =
      conePairMap X ≫ (SimplicialObject.decalage (Type 0)).map ψ := by rfl

@[simp, grind =] theorem connectedConeHomEquiv_symm_app {X : SSet.{0}} (hX : IsConnectedSSet X)
    {Y : SSet.{0}} (ψ : coneSSet X ⟶ Y) {n : ℕ} (x : X _⦋n⦌) :
    ((connectedConeHomEquiv hX Y).symm ψ).app (op ⦋n⦌) x =
      ψ.app (op ⦋n + 1⦌) (conePairSimplex x) := by rfl

/-- Restricting the transpose $\varphi' \colon CX \to Y$ along the base inclusion
$i \colon X \hookrightarrow CX$ yields $d_0 \circ \varphi \colon X \to Y$. -/
@[simp] theorem coneIncl_comp_connectedConeHomEquiv {X : SSet.{0}} (hX : IsConnectedSSet X)
    {Y : SSet.{0}} (φ : X ⟶ (SimplicialObject.decalage (Type 0)).obj Y) :
    coneIncl X ≫ connectedConeHomEquiv hX Y φ =
      φ ≫ (SimplicialObject.decalageForget (Type 0)).app Y := by
  refine SSet.hom_ext (opp_simplex_cases fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  change coneFromDecalageFun hX φ n ((coneIncl X).app (op ⦋n⦌) x) =
    ((SimplicialObject.decalageForget (Type 0)).app Y).app (op ⦋n⦌) (φ.app (op ⦋n⦌) x)
  rw [coneFromDecalageFun_coneIncl, SimplicialObject.decalageForget_app_app_op_mk]; rfl

/-- Naturality of `connectedConeHomEquiv` in $Y$. -/
@[simp] theorem connectedConeHomEquiv_comp {X : SSet.{0}} (hX : IsConnectedSSet X)
    {Y Y' : SSet.{0}} (φ : X ⟶ (SimplicialObject.decalage (Type 0)).obj Y) (g : Y ⟶ Y') :
    connectedConeHomEquiv hX Y' (φ ≫ (SimplicialObject.decalage (Type 0)).map g) =
      connectedConeHomEquiv hX Y φ ≫ g := by
  apply (connectedConeHomEquiv hX Y').symm.injective
  rw [Equiv.symm_apply_apply, connectedConeHomEquiv_symm_apply, Functor.map_comp,
    ← Category.assoc, ← connectedConeHomEquiv_symm_apply hX, Equiv.symm_apply_apply]

/-- Naturality of `connectedConeHomEquiv` in connected bases $X' \to X$. -/
theorem coneMap_comp_connectedConeHomEquiv {X' X : SSet.{0}} (hX' : IsConnectedSSet X')
    (hX : IsConnectedSSet X) {Y : SSet.{0}} (f : X' ⟶ X)
    (φ : X ⟶ (SimplicialObject.decalage (Type 0)).obj Y) :
    coneMap f ≫ connectedConeHomEquiv hX Y φ = connectedConeHomEquiv hX' Y (f ≫ φ) := by
  apply (connectedConeHomEquiv hX' Y).symm.injective
  rw [Equiv.symm_apply_apply, connectedConeHomEquiv_symm_apply, Functor.map_comp, ← Category.assoc]
  have hnat : conePairMap X' ≫ (SimplicialObject.decalage (Type 0)).map (coneMap f) =
      f ≫ conePairMap X := by
    refine SSet.hom_ext (opp_simplex_cases fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    change (coneMap f).app (op ⦋n + 1⦌) (conePairSimplex x) = conePairSimplex (f.app (op ⦋n⦌) x)
    exact coneMap_conePairSimplex f x
  rw [hnat, Category.assoc, ← connectedConeHomEquiv_symm_apply hX, Equiv.symm_apply_apply]

/-- Image of the cone vertex $c \in (CX)_0$ under $\varphi' \colon CX \to Y$. -/
@[simp] theorem connectedConeHomEquiv_coneVertex {X : SSet.{0}} (hX : IsConnectedSSet X)
    {Y : SSet.{0}} (φ : X ⟶ (SimplicialObject.decalage (Type 0)).obj Y) (x₀ : X _⦋0⦌) :
    (connectedConeHomEquiv hX Y φ).app (op ⦋0⦌) (coneVertex X) =
      Y.δ 1 (φ.app (op ⦋0⦌) x₀) := by
  rw [← conePairSimplex_δ_one_zero x₀]
  change (connectedConeHomEquiv hX Y φ).app (op ⦋0⦌)
      ((coneSSet X).map (SimplexCategory.δ 1).op (conePairSimplex x₀)) =
    Y.map (SimplexCategory.δ 1).op (φ.app (op ⦋0⦌) x₀)
  rw [(connectedConeHomEquiv hX Y φ).naturality_apply]; congr 1
  exact connectedConeHomEquiv_conePairSimplex hX φ x₀

end Papers.arxiv_2412_10963
