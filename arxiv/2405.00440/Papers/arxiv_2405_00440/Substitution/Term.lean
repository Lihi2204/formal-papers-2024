module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fairouz Kamareddine, Joe Wells,
   "Intersection Types via Finite-Set Declarations", arXiv:2405.00440 (v1),
   https://arxiv.org/abs/2405.00440. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00440.Syntax.Term

import Mathlib.Data.Nat.Notation

/-!
# Capture-Avoiding Substitution on $\mathsf{f}$-Cube Terms (`Term.subst`)

This module defines capture-avoiding substitution $A[x := B]$ on `Term`, together with
permutation equivariance, binder and restriction equations, degree preservation when
$\sharp(B) = \sharp(x)$, free-variable bounds, non-free/identity simplifications, and Barendregt's
substitution commutation lemma.

## Main declarations

- `Papers.arxiv_2405_00440.Term.subst`: capture-avoiding substitution `M.subst x N`
  representing $M[x := N]$.
- `Papers.arxiv_2405_00440.Term.subst_sort`, `Papers.arxiv_2405_00440.Term.subst_var_self`,
  `Papers.arxiv_2405_00440.Term.subst_var_ne`, `Papers.arxiv_2405_00440.Term.subst_app`,
  `Papers.arxiv_2405_00440.Term.subst_bind`, `Papers.arxiv_2405_00440.Term.subst_bind_self`:
  defining equations on `Term`.
- `Papers.arxiv_2405_00440.Term.perm_subst`, `Papers.arxiv_2405_00440.Term.swapVar_subst`,
  `Papers.arxiv_2405_00440.Term.sharp_subst_of_sharp_eq`,
  `Papers.arxiv_2405_00440.Term.freeVars_subst_subset`,
  `Papers.arxiv_2405_00440.Term.subst_comm`: algebraic and degree laws.

## Source correspondence

Corresponds to `main.tex`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_00440

public section

namespace Term

private def rawSubst (x : Var) (N : RawTerm) : RawTerm → RawTerm
  | .sort s => .sort s
  | .var v => if v = x then N else .var v
  | .app A B => .app (rawSubst x N A) (rawSubst x N B)
  | .bind b y ρ A B =>
    let z := Var.mk y.sort
      (freshNat (y.idx :: x.idx :: (B.freeVars.map Var.idx ++ N.freeVars.map Var.idx)))
    .bind b z (ρ.attach.map fun ⟨a, _⟩ ↦ rawSubst x N a) (rawSubst x N A)
      (rawSubst x N (RawTerm.swapVar y z B))
termination_by M => M.size
decreasing_by
  all_goals first
    | exact RawTerm.size_lt_bind_of_mem ‹_›
    | (simp only [RawTerm.size_app, RawTerm.size_bind, RawTerm.size_swapVar]; omega)

private lemma rawSubst_sort (x : Var) (N : RawTerm) (s : CubeSort) :
    rawSubst x N (.sort s) = .sort s := by rw [rawSubst]

private lemma rawSubst_var (x : Var) (N : RawTerm) (v : Var) :
    rawSubst x N (.var v) = if v = x then N else .var v := by rw [rawSubst]

private lemma rawSubst_app (x : Var) (N A B : RawTerm) :
    rawSubst x N (.app A B) = .app (rawSubst x N A) (rawSubst x N B) := by rw [rawSubst]

private lemma rawSubst_bind (x : Var) (N : RawTerm) (b : Binder) (y : Var)
    (ρ : List RawTerm) (A B : RawTerm) :
    rawSubst x N (.bind b y ρ A B) =
      let z := Var.mk y.sort
        (freshNat (y.idx :: x.idx :: (B.freeVars.map Var.idx ++ N.freeVars.map Var.idx)))
      .bind b z (ρ.map (rawSubst x N)) (rawSubst x N A)
        (rawSubst x N (RawTerm.swapVar y z B)) := by
  rw [rawSubst]
  dsimp only
  congr 1
  induction ρ with
  | nil => rfl
  | cons a as _ => simp [List.attach]

private lemma notMem_freeVars_of_idx_notMem {v : Var} {t : RawTerm}
    (h : v.idx ∉ t.freeVars.map Var.idx) : v ∉ t.freeVars :=
  fun hv ↦ h (List.mem_map.mpr ⟨v, hv, rfl⟩)

private lemma swapVar_eq_self_of_notMem {a b : Var} {M : RawTerm}
    (ha : a ∉ M.freeVars) (hb : b ∉ M.freeVars) :
    AlphaEq (RawTerm.swapVar a b M) M := by
  rw [RawTerm.swapVar_def]
  conv_rhs => rw [← RawTerm.perm_refl M]
  refine AlphaEq.perm_of_eqOn_freeVars fun u hu ↦ ?_
  have hua : u ≠ a := fun h ↦ ha (h ▸ hu)
  have hub : u ≠ b := fun h ↦ hb (h ▸ hu)
  simpa using VarPerm.swap_apply_of_ne hua hub

private lemma swapVar_swapVar_fresh_raw (y z w : Var) {B : RawTerm}
    (hzs : z.sort = y.sort) (hws : w.sort = y.sort)
    (hz : z ∉ B.freeVars) (hw : w ∉ B.freeVars) :
    AlphaEq (RawTerm.swapVar z w (RawTerm.swapVar y z B)) (RawTerm.swapVar y w B) := by
  simp only [RawTerm.swapVar_def, ← RawTerm.perm_comp]
  refine AlphaEq.perm_of_eqOn_freeVars fun u hu ↦ ?_
  have huz : u ≠ z := fun h ↦ hz (h ▸ hu)
  have huw : u ≠ w := fun h ↦ hw (h ▸ hu)
  simp only [VarPerm.apply_comp]
  by_cases hus : u.sort = y.sort
  · by_cases huy : u = y
    · subst huy
      rw [VarPerm.swap_apply_left hzs.symm, VarPerm.swap_apply_left (hzs.trans hws.symm),
        VarPerm.swap_apply_left hws.symm]
    · rw [VarPerm.swap_apply_of_ne huy huz, VarPerm.swap_apply_of_ne huz huw,
        VarPerm.swap_apply_of_ne huy huw]
  · rw [VarPerm.swap_apply_ne_sort hus, VarPerm.swap_apply_ne_sort (hzs.symm ▸ hus),
      VarPerm.swap_apply_ne_sort hus]

private lemma perm_swapVar (π : VarPerm) (x y : Var) (B : RawTerm) :
    (RawTerm.swapVar x y B).perm π = RawTerm.swapVar (π.apply x) (π.apply y) (B.perm π) := by
  simp only [RawTerm.swapVar_def, ← RawTerm.perm_comp]
  congr 1
  have happ : ∀ v : Var,
      ((VarPerm.swap (π.apply x) (π.apply y)).comp π).apply v =
        (π.comp (VarPerm.swap x y)).apply v := by
    intro v
    simp only [VarPerm.apply_comp]
    by_cases hs : x.sort = y.sort
    · have hps : (π.apply x).sort = (π.apply y).sort := by simpa using hs
      by_cases hvx : v = x
      · subst hvx; simp [VarPerm.swap_apply_left hs, VarPerm.swap_apply_left hps]
      · by_cases hvy : v = y
        · subst hvy; simp [VarPerm.swap_apply_right hs, VarPerm.swap_apply_right hps]
        · have hpvx : π.apply v ≠ π.apply x := π.apply_injective.ne hvx
          have hpvy : π.apply v ≠ π.apply y := π.apply_injective.ne hvy
          rw [VarPerm.swap_apply_of_ne hvx hvy, VarPerm.swap_apply_of_ne hpvx hpvy]
    · have hps : (π.apply x).sort ≠ (π.apply y).sort := by simpa using hs
      rw [VarPerm.swap_of_ne_sort hs, VarPerm.swap_of_ne_sort hps]
      simp
  ext u
  · simpa using (congrArg Var.idx (happ (.star u))).symm
  · simpa using (congrArg Var.idx (happ (.box u))).symm

private theorem rawSubst_perm_and_congr (n : ℕ) :
    (∀ M : RawTerm, M.size ≤ n → ∀ (π : VarPerm) (x : Var) (N : RawTerm),
      AlphaEq ((rawSubst x N M).perm π)
        (rawSubst (π.apply x) (N.perm π) (M.perm π))) ∧
    (∀ M₁ M₂ : RawTerm, max M₁.size M₂.size ≤ n → ∀ (x : Var) (N₁ N₂ : RawTerm),
      AlphaEq M₁ M₂ → AlphaEq N₁ N₂ →
      AlphaEq (rawSubst x N₁ M₁) (rawSubst x N₂ M₂)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    refine ⟨?_, ?_⟩
    · intro M hsz π x N
      cases M with
      | sort s =>
        rw [rawSubst_sort, RawTerm.perm_sort, rawSubst_sort]
      | var v =>
        rw [rawSubst_var, RawTerm.perm_var, rawSubst_var]
        by_cases hv : v = x
        · subst hv; simp [AlphaEq.refl]
        · simp [hv, π.apply_injective.ne hv, AlphaEq.refl]
      | app A B =>
        simp only [RawTerm.size_app] at hsz
        rw [rawSubst_app, RawTerm.perm_app, RawTerm.perm_app, rawSubst_app]
        exact .app ((ih A.size (by omega)).1 A (Nat.le_refl _) π x N)
          ((ih B.size (by omega)).1 B (Nat.le_refl _) π x N)
      | bind b y ρ A B =>
        simp only [RawTerm.size_bind] at hsz
        rw [rawSubst_bind, RawTerm.perm_bind, RawTerm.perm_bind, rawSubst_bind]
        let L₁ := y.idx :: x.idx :: (B.freeVars.map Var.idx ++ N.freeVars.map Var.idx)
        let L₂ := (π.apply y).idx :: (π.apply x).idx ::
          ((B.perm π).freeVars.map Var.idx ++ (N.perm π).freeVars.map Var.idx)
        let z₁ := Var.mk y.sort (freshNat L₁)
        let z₂ := Var.mk (π.apply y).sort (freshNat L₂)
        have hz₁_mem : freshNat L₁ ∉ L₁ := freshNat_not_mem L₁
        have hz₂_mem : freshNat L₂ ∉ L₂ := freshNat_not_mem L₂
        have hz₁x : z₁ ≠ x := fun h ↦ hz₁_mem (by
          have hi : freshNat L₁ = x.idx := by simpa [z₁] using congrArg Var.idx h
          simp [L₁, hi])
        have hz₁B : z₁ ∉ B.freeVars := notMem_freeVars_of_idx_notMem fun hm ↦ hz₁_mem (by
          simp only [L₁, z₁, Var.idx_mk, List.mem_cons, List.mem_append] at hm ⊢
          exact Or.inr (Or.inr (Or.inl hm)))
        have hz₁N : z₁ ∉ N.freeVars := notMem_freeVars_of_idx_notMem fun hm ↦ hz₁_mem (by
          simp only [L₁, z₁, Var.idx_mk, List.mem_cons, List.mem_append] at hm ⊢
          exact Or.inr (Or.inr (Or.inr hm)))
        have hz₂x : z₂ ≠ π.apply x := fun h ↦ hz₂_mem (by
          have hi : freshNat L₂ = (π.apply x).idx := by simpa [z₂] using congrArg Var.idx h
          simp [L₂, hi])
        have hz₂B : z₂ ∉ (B.perm π).freeVars := notMem_freeVars_of_idx_notMem fun hm ↦ hz₂_mem (by
          simp only [L₂, z₂, Var.idx_mk, List.mem_cons, List.mem_append] at hm ⊢
          exact Or.inr (Or.inr (Or.inl hm)))
        have hz₂N : z₂ ∉ (N.perm π).freeVars := notMem_freeVars_of_idx_notMem fun hm ↦ hz₂_mem (by
          simp only [L₂, z₂, Var.idx_mk, List.mem_cons, List.mem_append] at hm ⊢
          exact Or.inr (Or.inr (Or.inr hm)))
        let avoid := (π.apply z₁).idx :: z₂.idx :: (π.apply x).idx :: (π.apply y).idx ::
          ((B.perm π).freeVars.map Var.idx ++ (N.perm π).freeVars.map Var.idx)
        refine .bind avoid (by simp) (alphaEqSub_iff.mpr ?_) (alphaEqSub_iff.mpr ?_)
          ((ih A.size (by omega)).1 A (Nat.le_refl _) π x N) fun w hw ↦ ?_
        · intro a' ha'
          simp only [List.mem_map] at ha'
          rcases ha' with ⟨_, ⟨a, ha, rfl⟩, rfl⟩
          have hlt : a.size < n :=
            lt_of_le_of_lt (RawTerm.size_le_sizeList_of_mem ha) (by omega)
          exact ⟨(rawSubst (π.apply x) (N.perm π) (a.perm π)),
            List.mem_map.mpr ⟨a.perm π, List.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩,
            (ih a.size hlt).1 a (Nat.le_refl _) π x N⟩
        · intro b' hb'
          simp only [List.mem_map] at hb'
          rcases hb' with ⟨_, ⟨a, ha, rfl⟩, rfl⟩
          have hlt : a.size < n :=
            lt_of_le_of_lt (RawTerm.size_le_sizeList_of_mem ha) (by omega)
          exact ⟨(rawSubst x N a).perm π,
            List.mem_map.mpr ⟨rawSubst x N a, List.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩,
            ((ih a.size hlt).1 a (Nat.le_refl _) π x N).symm⟩
        · let wv := Var.mk y.sort w
          have hwx : wv ≠ π.apply x := fun h ↦ hw (by
            have hi : w = (π.apply x).idx := by simpa [wv] using congrArg Var.idx h
            simp [avoid, hi])
          have hwB : wv ∉ (B.perm π).freeVars := notMem_freeVars_of_idx_notMem fun hm ↦ hw (by
            simp only [avoid, wv, Var.idx_mk, List.mem_cons, List.mem_append] at hm ⊢
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm)))))
          have hwN : wv ∉ (N.perm π).freeVars := notMem_freeVars_of_idx_notMem fun hm ↦ hw (by
            simp only [avoid, wv, Var.idx_mk, List.mem_cons, List.mem_append] at hm ⊢
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hm)))))
          have hpz₁x : π.apply z₁ ≠ π.apply x := by simp [hz₁x]
          have hpz₁B : π.apply z₁ ∉ (B.perm π).freeVars := by simp [hz₁B]
          have hpz₁N : π.apply z₁ ∉ (N.perm π).freeVars := by simp [hz₁N]
          have ih_perm1 := (ih B.size (by omega)).1 (RawTerm.swapVar y z₁ B)
            (by simp) π x N
          have ih_permL := (ih B.size (by omega)).1 ((RawTerm.swapVar y z₁ B).perm π)
            (by simp) (VarPerm.swap (π.apply z₁) wv) (π.apply x) (N.perm π)
          have hL1 := AlphaEq.swapVar_congr (π.apply z₁) wv ih_perm1
          have hEx1 : (VarPerm.swap (π.apply z₁) wv).apply (π.apply x) = π.apply x :=
            VarPerm.swap_apply_of_ne hpz₁x.symm hwx.symm
          have hL2 : AlphaEq
              (RawTerm.swapVar (π.apply z₁) wv
                (rawSubst (π.apply x) (N.perm π) ((RawTerm.swapVar y z₁ B).perm π)))
              (rawSubst (π.apply x) (RawTerm.swapVar (π.apply z₁) wv (N.perm π))
                (RawTerm.swapVar (π.apply z₁) wv ((RawTerm.swapVar y z₁ B).perm π))) := by
            simpa [RawTerm.swapVar_def, hEx1] using ih_permL
          have hN1 := swapVar_eq_self_of_notMem hpz₁N hwN
          have hA1 : AlphaEq
              (RawTerm.swapVar (π.apply z₁) wv ((RawTerm.swapVar y z₁ B).perm π))
              (RawTerm.swapVar (π.apply y) wv (B.perm π)) := by
            rw [perm_swapVar]
            exact swapVar_swapVar_fresh_raw (π.apply y) (π.apply z₁) wv
              (by simp [z₁]) (by simp [wv]) hpz₁B hwB
          have hL3 := (ih B.size (by omega)).2 _ _ (by simp) (π.apply x) _ _ hA1 hN1
          have hL := (hL1.trans hL2).trans hL3
          have ih_permR := (ih B.size (by omega)).1 (RawTerm.swapVar (π.apply y) z₂ (B.perm π))
            (by simp) (VarPerm.swap z₂ wv) (π.apply x) (N.perm π)
          have hEx2 : (VarPerm.swap z₂ wv).apply (π.apply x) = π.apply x :=
            VarPerm.swap_apply_of_ne hz₂x.symm hwx.symm
          have hR1 : AlphaEq
              (RawTerm.swapVar z₂ wv
                (rawSubst (π.apply x) (N.perm π) (RawTerm.swapVar (π.apply y) z₂ (B.perm π))))
              (rawSubst (π.apply x) (RawTerm.swapVar z₂ wv (N.perm π))
                (RawTerm.swapVar z₂ wv (RawTerm.swapVar (π.apply y) z₂ (B.perm π)))) := by
            simpa [RawTerm.swapVar_def, hEx2] using ih_permR
          have hN2 := swapVar_eq_self_of_notMem hz₂N hwN
          have hA2 := swapVar_swapVar_fresh_raw (π.apply y) z₂ wv
            (by simp [z₂]) (by simp [wv]) hz₂B hwB
          have hR2 := (ih B.size (by omega)).2 _ _ (by simp) (π.apply x) _ _ hA2 hN2
          have hRes := hL.trans (hR1.trans hR2).symm
          dsimp only [z₁, z₂, wv] at hRes
          simpa using hRes
    · intro M₁ M₂ hsz x N₁ N₂ hM hN
      cases hM with
      | sort s =>
        rw [rawSubst_sort, rawSubst_sort]
      | var v =>
        rw [rawSubst_var, rawSubst_var]
        by_cases hv : v = x
        · simp [hv, hN]
        · simp [hv, AlphaEq.refl]
      | @app A₁ A₂ B₁ B₂ hA hB =>
        simp only [RawTerm.size_app] at hsz
        rw [rawSubst_app, rawSubst_app]
        exact .app
          ((ih (max A₁.size A₂.size) (by omega)).2 A₁ A₂ (Nat.le_refl _) x N₁ N₂ hA hN)
          ((ih (max B₁.size B₂.size) (by omega)).2 B₁ B₂ (Nat.le_refl _) x N₁ N₂ hB hN)
      | @bind b x₁ x₂ ρ₁ ρ₂ A₁ A₂ B₁ B₂ L hs hρ₁ hρ₂ hA hB =>
        simp only [RawTerm.size_bind] at hsz
        rw [rawSubst_bind, rawSubst_bind]
        let L₁ := x₁.idx :: x.idx :: (B₁.freeVars.map Var.idx ++ N₁.freeVars.map Var.idx)
        let L₂ := x₂.idx :: x.idx :: (B₂.freeVars.map Var.idx ++ N₂.freeVars.map Var.idx)
        let z₁ := Var.mk x₁.sort (freshNat L₁)
        let z₂ := Var.mk x₂.sort (freshNat L₂)
        have hz₁_mem : freshNat L₁ ∉ L₁ := freshNat_not_mem L₁
        have hz₂_mem : freshNat L₂ ∉ L₂ := freshNat_not_mem L₂
        have hz₁x : z₁ ≠ x := fun h ↦ hz₁_mem (by
          have hi : freshNat L₁ = x.idx := by simpa [z₁] using congrArg Var.idx h
          simp [L₁, hi])
        have hz₁B : z₁ ∉ B₁.freeVars := notMem_freeVars_of_idx_notMem fun hm ↦ hz₁_mem (by
          simp only [L₁, z₁, Var.idx_mk, List.mem_cons, List.mem_append] at hm ⊢
          exact Or.inr (Or.inr (Or.inl hm)))
        have hz₁N : z₁ ∉ N₁.freeVars := notMem_freeVars_of_idx_notMem fun hm ↦ hz₁_mem (by
          simp only [L₁, z₁, Var.idx_mk, List.mem_cons, List.mem_append] at hm ⊢
          exact Or.inr (Or.inr (Or.inr hm)))
        have hz₂x : z₂ ≠ x := fun h ↦ hz₂_mem (by
          have hi : freshNat L₂ = x.idx := by simpa [z₂] using congrArg Var.idx h
          simp [L₂, hi])
        have hz₂B : z₂ ∉ B₂.freeVars := notMem_freeVars_of_idx_notMem fun hm ↦ hz₂_mem (by
          simp only [L₂, z₂, Var.idx_mk, List.mem_cons, List.mem_append] at hm ⊢
          exact Or.inr (Or.inr (Or.inl hm)))
        have hz₂N : z₂ ∉ N₂.freeVars := notMem_freeVars_of_idx_notMem fun hm ↦ hz₂_mem (by
          simp only [L₂, z₂, Var.idx_mk, List.mem_cons, List.mem_append] at hm ⊢
          exact Or.inr (Or.inr (Or.inr hm)))
        let avoid := z₁.idx :: z₂.idx :: x.idx :: L ++
          B₁.freeVars.map Var.idx ++ B₂.freeVars.map Var.idx ++
          N₁.freeVars.map Var.idx ++ N₂.freeVars.map Var.idx
        refine .bind avoid (by simpa [z₁, z₂] using hs) (alphaEqSub_iff.mpr ?_)
          (alphaEqSub_iff.mpr ?_)
          ((ih (max A₁.size A₂.size) (by omega)).2 A₁ A₂ (Nat.le_refl _) x N₁ N₂ hA hN)
          fun w hw ↦ ?_
        · intro a' ha'
          rw [List.mem_map] at ha'
          rcases ha' with ⟨a, ha, rfl⟩
          rcases alphaEqSub_iff.mp hρ₁ a ha with ⟨b', hb', hab⟩
          have hlt : max a.size b'.size < n := by
            have ha' := RawTerm.size_le_sizeList_of_mem ha
            have hb'' := RawTerm.size_le_sizeList_of_mem hb'
            omega
          exact ⟨rawSubst x N₂ b', List.mem_map.mpr ⟨b', hb', rfl⟩,
            (ih (max a.size b'.size) hlt).2 a b' (Nat.le_refl _) x N₁ N₂ hab hN⟩
        · intro b'' hb''
          rw [List.mem_map] at hb''
          rcases hb'' with ⟨b', hb', rfl⟩
          rcases alphaEqSub_iff.mp hρ₂ b' hb' with ⟨a, ha, hba⟩
          have hlt : max a.size b'.size < n := by
            have ha' := RawTerm.size_le_sizeList_of_mem ha
            have hb'' := RawTerm.size_le_sizeList_of_mem hb'
            omega
          exact ⟨rawSubst x N₁ a, List.mem_map.mpr ⟨a, ha, rfl⟩,
            ((ih (max a.size b'.size) hlt).2 a b' (Nat.le_refl _) x N₁ N₂ hba.symm hN).symm⟩
        · let wv₁ := Var.mk x₁.sort w
          let wv₂ := Var.mk x₂.sort w
          have hwv : wv₂ = wv₁ := by simp [wv₁, wv₂, hs]
          have hwx : wv₁ ≠ x := fun h ↦ hw (by
            have hi : w = x.idx := by simpa [wv₁] using congrArg Var.idx h
            simp [avoid, hi])
          have hwL : w ∉ L := fun h ↦ hw (by simp [avoid, h])
          have hwB₁ : wv₁ ∉ B₁.freeVars := notMem_freeVars_of_idx_notMem fun hm ↦ hw (by
            have hm' : w ∈ B₁.freeVars.map Var.idx := by simpa [wv₁] using hm
            simp [avoid, hm'])
          have hwB₂ : wv₁ ∉ B₂.freeVars := notMem_freeVars_of_idx_notMem fun hm ↦ hw (by
            have hm' : w ∈ B₂.freeVars.map Var.idx := by simpa [wv₁] using hm
            simp [avoid, hm'])
          have hwN₁ : wv₁ ∉ N₁.freeVars := notMem_freeVars_of_idx_notMem fun hm ↦ hw (by
            have hm' : w ∈ N₁.freeVars.map Var.idx := by simpa [wv₁] using hm
            simp [avoid, hm'])
          have hwN₂ : wv₁ ∉ N₂.freeVars := notMem_freeVars_of_idx_notMem fun hm ↦ hw (by
            have hm' : w ∈ N₂.freeVars.map Var.idx := by simpa [wv₁] using hm
            simp [avoid, hm'])
          have ih_permL := (ih B₁.size (by omega)).1 (RawTerm.swapVar x₁ z₁ B₁)
            (by simp) (VarPerm.swap z₁ wv₁) x N₁
          have hEx1 : (VarPerm.swap z₁ wv₁).apply x = x :=
            VarPerm.swap_apply_of_ne hz₁x.symm hwx.symm
          have hL1 : AlphaEq
              (RawTerm.swapVar z₁ wv₁ (rawSubst x N₁ (RawTerm.swapVar x₁ z₁ B₁)))
              (rawSubst x (RawTerm.swapVar z₁ wv₁ N₁)
                (RawTerm.swapVar z₁ wv₁ (RawTerm.swapVar x₁ z₁ B₁))) := by
            simpa [RawTerm.swapVar_def, hEx1] using ih_permL
          have hN₁ := swapVar_eq_self_of_notMem hz₁N hwN₁
          have hA₁ := swapVar_swapVar_fresh_raw x₁ z₁ wv₁ (by simp [z₁]) (by simp [wv₁]) hz₁B hwB₁
          have hL2 := (ih B₁.size (by omega)).2 _ _ (by simp) x _ _ hA₁ hN₁
          have ih_permR := (ih B₂.size (by omega)).1 (RawTerm.swapVar x₂ z₂ B₂)
            (by simp) (VarPerm.swap z₂ wv₁) x N₂
          have hEx2 : (VarPerm.swap z₂ wv₁).apply x = x :=
            VarPerm.swap_apply_of_ne hz₂x.symm hwx.symm
          have hR1 : AlphaEq
              (RawTerm.swapVar z₂ wv₁ (rawSubst x N₂ (RawTerm.swapVar x₂ z₂ B₂)))
              (rawSubst x (RawTerm.swapVar z₂ wv₁ N₂)
                (RawTerm.swapVar z₂ wv₁ (RawTerm.swapVar x₂ z₂ B₂))) := by
            simpa [RawTerm.swapVar_def, hEx2] using ih_permR
          have hN₂ := swapVar_eq_self_of_notMem hz₂N hwN₂
          have hA₂ := swapVar_swapVar_fresh_raw x₂ z₂ wv₁
            (by simp [z₂]) (by simp [hs, wv₁]) hz₂B (hwv ▸ hwB₂)
          have hR2 := (ih B₂.size (by omega)).2 _ _ (by simp) x _ _ hA₂ hN₂
          have hMid := (ih (max B₁.size B₂.size) (by omega)).2
            (RawTerm.swapVar x₁ wv₁ B₁) (RawTerm.swapVar x₂ wv₁ B₂) (by simp) x N₁ N₂
            (by
              change AlphaEq (RawTerm.swapVar x₁ (Var.mk x₁.sort w) B₁)
                (RawTerm.swapVar x₂ wv₁ B₂)
              rw [← hwv]
              exact hB w hwL)
            hN
          simpa [z₁, z₂, wv₁, wv₂, hs] using ((hL1.trans hL2).trans hMid).trans (hR1.trans hR2).symm

/-- Capture-avoiding substitution $M[x := N]$ on `Term`. -/
noncomputable def subst (M : Term) (x : Var) (N : Term) : Term :=
  Quotient.lift₂ (fun rM rN ↦ Quotient.mk AlphaEq.setoid (rawSubst x rN rM))
    (fun rM₁ rN₁ rM₂ rN₂ hM hN ↦ Quotient.sound
      ((rawSubst_perm_and_congr (max rM₁.size rM₂.size)).2 rM₁ rM₂ (Nat.le_refl _)
        x rN₁ rN₂ hM hN))
    M N

lemma subst_sort (s : CubeSort) (x : Var) (N : Term) : (sort s).subst x N = sort s := by
  induction N using Quotient.inductionOn with
  | h rN =>
    dsimp only [subst]
    rw [sort_mk, Quotient.lift₂_mk, rawSubst_sort]

@[simp]
lemma subst_var_self (x : Var) (N : Term) : (var x).subst x N = N := by
  induction N using Quotient.inductionOn with
  | h rN =>
    dsimp only [subst]
    rw [var_mk, Quotient.lift₂_mk, rawSubst_var]
    simp

@[simp]
lemma subst_var_ne {v x : Var} (hvx : v ≠ x) (N : Term) : (var v).subst x N = var v := by
  induction N using Quotient.inductionOn with
  | h rN =>
    dsimp only [subst]
    rw [var_mk, Quotient.lift₂_mk, rawSubst_var]
    simp [hvx]

lemma subst_var (v x : Var) (N : Term) :
    (var v).subst x N = if v = x then N else var v := by
  by_cases h : v = x
  · subst h; simp
  · simp [h]

@[simp]
lemma subst_app (A B : Term) (x : Var) (N : Term) :
    (app A B).subst x N = app (A.subst x N) (B.subst x N) := by
  induction A using Quotient.inductionOn with | h rA =>
  induction B using Quotient.inductionOn with | h rB =>
  induction N using Quotient.inductionOn with | h rN =>
    dsimp only [subst]
    rw [app_mk, Quotient.lift₂_mk, Quotient.lift₂_mk, Quotient.lift₂_mk,
      rawSubst_app, app_mk]

/-- Permutation equivariance of `Term.subst`. -/
theorem perm_subst (π : VarPerm) (M : Term) (x : Var) (N : Term) :
    (M.subst x N).perm π = (M.perm π).subst (π.apply x) (N.perm π) := by
  induction M using Quotient.inductionOn with | h rM =>
  induction N using Quotient.inductionOn with | h rN =>
    dsimp only [subst]
    rw [Quotient.lift₂_mk, perm_mk, perm_mk, perm_mk, Quotient.lift₂_mk]
    exact Quotient.sound ((rawSubst_perm_and_congr rM.size).1 rM (Nat.le_refl _) π x rN)

/-- Swapping equivariance of `Term.subst`. -/
lemma swapVar_subst (u v : Var) (M : Term) (x : Var) (N : Term) :
    swapVar u v (M.subst x N) =
      (swapVar u v M).subst ((VarPerm.swap u v).apply x) (swapVar u v N) := by
  rw [swapVar_def, swapVar_def, swapVar_def, perm_subst]

@[simp]
lemma subst_bind (b : Binder) {y x : Var} {ρ : Finset Term} {A B N : Term}
    (hyx : y ≠ x) (hyN : y ∉ N.freeVars) :
    (bind b y ρ A B).subst x N =
      bind b y (ρ.image fun a ↦ a.subst x N) (A.subst x N) (B.subst x N) := by
  classical
  induction A using Quotient.inductionOn with | h rA =>
  induction B using Quotient.inductionOn with | h rB =>
  induction N using Quotient.inductionOn with | h rN =>
    obtain ⟨l, hl⟩ : ∃ l : List RawTerm,
        ∀ t, t ∈ ρ ↔ ∃ a ∈ l, Quotient.mk AlphaEq.setoid a = t := by
      induction ρ using Finset.induction_on with
      | empty => exact ⟨[], fun t ↦ by simp⟩
      | @insert u s _ ih =>
        obtain ⟨ru, hru⟩ := Quotient.exists_rep u
        rcases ih with ⟨ls, hls⟩
        refine ⟨ru :: ls, fun t ↦ ?_⟩
        simp only [Finset.mem_insert, List.mem_cons]
        constructor
        · rintro (rfl | hts)
          · exact ⟨ru, Or.inl rfl, hru⟩
          · rcases (hls t).mp hts with ⟨a, ha, rfl⟩
            exact ⟨a, Or.inr ha, rfl⟩
        · rintro ⟨a, rfl | ha, rfl⟩
          · exact Or.inl hru
          · exact Or.inr ((hls _).mpr ⟨a, ha, rfl⟩)
    have hsub_mk (t : RawTerm) :
        subst (Quotient.mk AlphaEq.setoid t) x (Quotient.mk AlphaEq.setoid rN) =
          Quotient.mk AlphaEq.setoid (rawSubst x rN t) := by
      dsimp only [subst]; rw [Quotient.lift₂_mk]
    have hl' : ∀ t, t ∈ ρ.image (fun a ↦ a.subst x (Quotient.mk AlphaEq.setoid rN)) ↔
        ∃ a ∈ l.map (rawSubst x rN), Quotient.mk AlphaEq.setoid a = t := by
      intro t
      simp only [Finset.mem_image, List.mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩
        rcases (hl a).mp ha with ⟨ra, hra, rfl⟩
        exact ⟨rawSubst x rN ra, ⟨ra, hra, rfl⟩, (hsub_mk ra).symm⟩
      · rintro ⟨_, ⟨ra, hra, rfl⟩, rfl⟩
        exact ⟨Quotient.mk AlphaEq.setoid ra, (hl _).mpr ⟨ra, hra, rfl⟩, hsub_mk ra⟩
    rw [bind_mk b y hl rA rB, hsub_mk, hsub_mk rA, hsub_mk rB, rawSubst_bind,
      bind_mk b y hl' (rawSubst x rN rA) (rawSubst x rN rB)]
    apply Quotient.sound
    let L₀ := y.idx :: x.idx :: (rB.freeVars.map Var.idx ++ rN.freeVars.map Var.idx)
    let z := Var.mk y.sort (freshNat L₀)
    have hz_mem : freshNat L₀ ∉ L₀ := freshNat_not_mem L₀
    have hzx : z ≠ x := fun h ↦ hz_mem (by
      have hi : freshNat L₀ = x.idx := by simpa [z] using congrArg Var.idx h
      simp [L₀, hi])
    have hzB : z ∉ rB.freeVars := notMem_freeVars_of_idx_notMem fun hm ↦ hz_mem (by
      simp only [L₀, z, Var.idx_mk, List.mem_cons, List.mem_append] at hm ⊢
      exact Or.inr (Or.inr (Or.inl hm)))
    have hzN : z ∉ rN.freeVars := notMem_freeVars_of_idx_notMem fun hm ↦ hz_mem (by
      simp only [L₀, z, Var.idx_mk, List.mem_cons, List.mem_append] at hm ⊢
      exact Or.inr (Or.inr (Or.inr hm)))
    let avoid := z.idx :: y.idx :: x.idx ::
      (rB.freeVars.map Var.idx ++ rN.freeVars.map Var.idx)
    refine .bind avoid (by simp) (alphaEqSub_iff.mpr fun a ha ↦ ⟨a, ha, AlphaEq.refl a⟩)
      (alphaEqSub_iff.mpr fun a ha ↦ ⟨a, ha, AlphaEq.refl a⟩) (AlphaEq.refl _) fun w hw ↦ ?_
    let wv := Var.mk y.sort w
    have hwx : wv ≠ x := fun h ↦ hw (by
      have hi : w = x.idx := by simpa [wv] using congrArg Var.idx h
      simp [avoid, hi])
    have hwB : wv ∉ rB.freeVars := notMem_freeVars_of_idx_notMem fun hm ↦ hw (by
      simp only [avoid, wv, Var.idx_mk, List.mem_cons, List.mem_append] at hm ⊢
      exact Or.inr (Or.inr (Or.inr (Or.inl hm))))
    have hwN : wv ∉ rN.freeVars := notMem_freeVars_of_idx_notMem fun hm ↦ hw (by
      simp only [avoid, wv, Var.idx_mk, List.mem_cons, List.mem_append] at hm ⊢
      exact Or.inr (Or.inr (Or.inr (Or.inr hm))))
    have hyN' : y ∉ rN.freeVars := fun hmem ↦ hyN ((mem_freeVars_mk rN y).mpr hmem)
    have h1 := (rawSubst_perm_and_congr rB.size).1 (RawTerm.swapVar y z rB)
      (by simp) (VarPerm.swap z wv) x rN
    have hEx1 : (VarPerm.swap z wv).apply x = x := VarPerm.swap_apply_of_ne hzx.symm hwx.symm
    have hN1 := swapVar_eq_self_of_notMem hzN hwN
    have hA1 := swapVar_swapVar_fresh_raw y z wv (by simp [z]) (by simp [wv]) hzB hwB
    have hL : AlphaEq (RawTerm.swapVar z wv (rawSubst x rN (RawTerm.swapVar y z rB)))
        (rawSubst x rN (RawTerm.swapVar y wv rB)) := by
      have h1' : AlphaEq (RawTerm.swapVar z wv (rawSubst x rN (RawTerm.swapVar y z rB)))
          (rawSubst x (RawTerm.swapVar z wv rN)
            (RawTerm.swapVar z wv (RawTerm.swapVar y z rB))) := by
        simpa [RawTerm.swapVar_def, hEx1] using h1
      exact h1'.trans ((rawSubst_perm_and_congr rB.size).2 _ _ (by simp) x _ _ hA1 hN1)
    have h2 := (rawSubst_perm_and_congr rB.size).1 rB (Nat.le_refl _) (VarPerm.swap y wv) x rN
    have hEx2 : (VarPerm.swap y wv).apply x = x := VarPerm.swap_apply_of_ne hyx.symm hwx.symm
    have hN2 := swapVar_eq_self_of_notMem hyN' hwN
    have hR : AlphaEq (RawTerm.swapVar y wv (rawSubst x rN rB))
        (rawSubst x rN (RawTerm.swapVar y wv rB)) := by
      have h2' : AlphaEq (RawTerm.swapVar y wv (rawSubst x rN rB))
          (rawSubst x (RawTerm.swapVar y wv rN) (RawTerm.swapVar y wv rB)) := by
        simpa [RawTerm.swapVar_def, hEx2] using h2
      exact h2'.trans ((rawSubst_perm_and_congr rB.size).2 _ _ (by simp) x _ _
        (AlphaEq.refl _) hN2)
    simpa [z, wv] using hL.trans hR.symm

lemma subst_bind_self (b : Binder) (x : Var) (ρ : Finset Term) (A B N : Term) :
    (bind b x ρ A B).subst x N =
      bind b x (ρ.image fun a ↦ a.subst x N) (A.subst x N) B := by
  classical
  let s := insert x (B.freeVars ∪ N.freeVars)
  let z := freshVar x.sort s
  have hzx : z ≠ x := fun h ↦ by
    have hz : freshVar x.sort s ∈ s := by
      change z ∈ s
      rw [h]
      exact Finset.mem_insert_self _ _
    exact freshVar_not_mem x.sort s hz
  have hzs : z.sort = x.sort := sort_freshVar x.sort s
  have hzB : z ∉ B.freeVars := fun h ↦
    freshVar_not_mem x.sort s (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
  have hzN : z ∉ N.freeVars := fun h ↦
    freshVar_not_mem x.sort s (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
  rw [bind_alpha b x z hzs ρ A B (Or.inr hzB), subst_bind b hzx hzN]
  have hswap : ∀ K : Term, z ∉ K.freeVars → (swapVar x z K).subst x N = swapVar x z K := by
    intro K hzK
    induction K using recOn_fresh (insert x (insert z N.freeVars)) with
    | hsort _ => simp [subst_sort]
    | hvar v =>
      by_cases hvx : v = x
      · subst hvx
        rw [swapVar_var, VarPerm.swap_apply_left hzs.symm, subst_var_ne hzx]
      · by_cases hvz : v = z
        · subst hvz; exfalso; apply hzK; simp
        · rw [swapVar_var, VarPerm.swap_apply_of_ne hvx hvz, subst_var_ne hvx]
    | happ K₁ K₂ ih₁ ih₂ =>
      have hz₁ : z ∉ K₁.freeVars := fun h ↦ hzK (by simp [h])
      have hz₂ : z ∉ K₂.freeVars := fun h ↦ hzK (by simp [h])
      simp only [swapVar_app, subst_app, ih₁ hz₁, ih₂ hz₂]
    | hbind b' y ρ' A' B' hy ihρ ihA ihB =>
      have hyx : y ≠ x := fun h ↦ hy (by simp [h])
      have hyz : y ≠ z := fun h ↦ hy (by simp [h])
      have hyN : y ∉ N.freeVars := fun h ↦ hy (by simp [h])
      have hρ' : ∀ a ∈ ρ', z ∉ a.freeVars := fun a ha h ↦
        hzK (mem_freeVars_bind_iff.mpr (Or.inl ⟨a, ha, h⟩))
      have hzA' : z ∉ A'.freeVars := fun h ↦
        hzK (mem_freeVars_bind_iff.mpr (Or.inr (Or.inl h)))
      have hzB' : z ∉ B'.freeVars := fun h ↦
        hzK (mem_freeVars_bind_iff.mpr (Or.inr (Or.inr ⟨h, hyz.symm⟩)))
      rw [swapVar_bind, VarPerm.swap_apply_of_ne hyx hyz, subst_bind b' hyx hyN, ihA hzA',
        ihB hzB']
      congr 1
      ext t
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨a, ha, (ihρ a ha (hρ' a ha)).symm⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨swapVar x z a, ⟨a, ha, rfl⟩, ihρ a ha (hρ' a ha)⟩
  rw [hswap B hzB,
    ← bind_alpha b x z hzs (ρ.image fun a ↦ a.subst x N) (A.subst x N) B (Or.inr hzB)]

@[simp]
lemma subst_of_notMem_freeVars {M : Term} {x : Var} (hx : x ∉ M.freeVars) (N : Term) :
    M.subst x N = M := by
  classical
  induction M using recOn_fresh (insert x N.freeVars) with
  | hsort _ => simp [subst_sort]
  | hvar v =>
    have hvx : v ≠ x := fun h ↦ hx (by simp [h])
    simp [hvx]
  | happ A B ihA ihB =>
    have hxA : x ∉ A.freeVars := fun h ↦ hx (by simp [h])
    have hxB : x ∉ B.freeVars := fun h ↦ hx (by simp [h])
    simp [ihA hxA, ihB hxB]
  | hbind b y ρ A B hy ihρ ihA ihB =>
    have hyx : y ≠ x := fun h ↦ hy (by simp [h])
    have hyN : y ∉ N.freeVars := fun h ↦ hy (by simp [h])
    have hxρ : ∀ a ∈ ρ, x ∉ a.freeVars := fun a ha h ↦
      hx (mem_freeVars_bind_iff.mpr (Or.inl ⟨a, ha, h⟩))
    have hxA : x ∉ A.freeVars := fun h ↦
      hx (mem_freeVars_bind_iff.mpr (Or.inr (Or.inl h)))
    have hxB : x ∉ B.freeVars := fun h ↦
      hx (mem_freeVars_bind_iff.mpr (Or.inr (Or.inr ⟨h, hyx.symm⟩)))
    rw [subst_bind b hyx hyN, ihA hxA, ihB hxB]
    congr 1
    ext t
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rwa [ihρ a ha (hxρ a ha)]
    · intro ht
      exact ⟨t, ht, ihρ t ht (hxρ t ht)⟩

@[simp]
lemma subst_id (M : Term) (x : Var) : M.subst x (var x) = M := by
  classical
  induction M using recOn_fresh {x} with
  | hsort _ => simp
  | hvar v => rw [subst_var]; split_ifs with h <;> simp [h]
  | happ A B ihA ihB => simp [ihA, ihB]
  | hbind b y ρ A B hy ihρ ihA ihB =>
    have hyx : y ≠ x := fun h ↦ hy (by simp [h])
    rw [subst_bind b hyx (by simp [hyx]), ihA, ihB]
    congr 1
    ext t
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩; rwa [ihρ a ha]
    · intro ht; exact ⟨t, ht, ihρ t ht⟩

/-- Substitution preserves degree $\sharp$ when the substitute matches `(var x).sharp`. -/
lemma sharp_subst_of_sharp_eq {x : Var} {N : Term} (hsharp : N.sharp = (var x).sharp) (M : Term) :
    (M.subst x N).sharp = M.sharp := by
  induction M using recOn_fresh (insert x N.freeVars) with
  | hsort _ => simp
  | hvar v =>
    rw [subst_var]
    split_ifs with h
    · subst h; exact hsharp
    · rfl
  | happ A B ihA _ =>
    simp [ihA]
  | hbind b y ρ A B hy _ _ ihB =>
    have hyx : y ≠ x := fun h ↦ hy (by simp [h])
    have hyN : y ∉ N.freeVars := fun h ↦ hy (by simp [h])
    rw [subst_bind b hyx hyN, sharp_bind, sharp_bind, ihB]

lemma freeVars_subst_subset (M : Term) (x : Var) (N : Term) :
    (M.subst x N).freeVars ⊆ M.freeVars.erase x ∪ N.freeVars := by
  classical
  induction M using recOn_fresh (insert x N.freeVars) with
  | hsort _ => simp
  | hvar v =>
    rw [subst_var]
    split_ifs with h
    · subst h; exact Finset.subset_union_right
    · intro u hu
      simp only [freeVars_var, Finset.mem_singleton] at hu
      subst hu
      simp [Finset.mem_union, Finset.mem_erase, h]
  | happ A B ihA ihB =>
    intro u hu
    simp only [subst_app, freeVars_app, Finset.mem_union] at hu
    rcases hu with huA | huB
    · have := ihA huA
      simp only [Finset.mem_union, Finset.mem_erase, freeVars_app] at this ⊢
      rcases this with ⟨hux, huA'⟩ | huN
      · exact Or.inl ⟨hux, Or.inl huA'⟩
      · exact Or.inr huN
    · have := ihB huB
      simp only [Finset.mem_union, Finset.mem_erase, freeVars_app] at this ⊢
      rcases this with ⟨hux, huB'⟩ | huN
      · exact Or.inl ⟨hux, Or.inr huB'⟩
      · exact Or.inr huN
  | hbind b y ρ A B hy ihρ ihA ihB =>
    have hyx : y ≠ x := fun h ↦ hy (by simp [h])
    have hyN : y ∉ N.freeVars := fun h ↦ hy (by simp [h])
    rw [subst_bind b hyx hyN]
    intro u hu
    rw [mem_freeVars_bind_iff] at hu
    simp only [Finset.mem_image] at hu
    simp only [Finset.mem_union, Finset.mem_erase, mem_freeVars_bind_iff]
    rcases hu with ⟨_, ⟨a, ha, rfl⟩, hua⟩ | huA | ⟨huB, huy⟩
    · rcases (by simpa [Finset.mem_union, Finset.mem_erase] using ihρ a ha hua) with
        ⟨hux, hua'⟩ | huN
      · exact Or.inl ⟨hux, Or.inl ⟨a, ha, hua'⟩⟩
      · exact Or.inr huN
    · rcases (by simpa [Finset.mem_union, Finset.mem_erase] using ihA huA) with
        ⟨hux, huA'⟩ | huN
      · exact Or.inl ⟨hux, Or.inr (Or.inl huA')⟩
      · exact Or.inr huN
    · rcases (by simpa [Finset.mem_union, Finset.mem_erase] using ihB huB) with
        ⟨hux, huB'⟩ | huN
      · exact Or.inl ⟨hux, Or.inr (Or.inr ⟨huB', huy⟩)⟩
      · exact Or.inr huN

/-- Barendregt's substitution commutation lemma on `Term`. -/
theorem subst_comm (M N L : Term) {x y : Var} (hxy : x ≠ y) (hxL : x ∉ L.freeVars) :
    (M.subst x N).subst y L = (M.subst y L).subst x (N.subst y L) := by
  classical
  induction M using recOn_fresh ({x, y} ∪ N.freeVars ∪ L.freeVars) with
  | hsort _ => simp
  | hvar v =>
    by_cases hvx : v = x
    · subst hvx
      rw [subst_var_self, subst_var_ne hxy, subst_var_self]
    · by_cases hvy : v = y
      · subst hvy
        rw [subst_var_ne hvx, subst_var_self, subst_of_notMem_freeVars hxL]
      · rw [subst_var_ne hvx, subst_var_ne hvy, subst_var_ne hvx]
  | happ A B ihA ihB =>
    simp [ihA, ihB]
  | hbind b z ρ A B hz ihρ ihA ihB =>
    have hzx : z ≠ x := fun h ↦ hz (by simp [h])
    have hzy : z ≠ y := fun h ↦ hz (by simp [h])
    have hzN : z ∉ N.freeVars := fun h ↦ hz (by simp [h])
    have hzL : z ∉ L.freeVars := fun h ↦ hz (by simp [h])
    have hzNL : z ∉ (N.subst y L).freeVars := fun h ↦ by
      have := freeVars_subst_subset N y L h
      simp only [Finset.mem_union, Finset.mem_erase] at this
      rcases this with ⟨_, h1⟩ | h2
      · exact hzN h1
      · exact hzL h2
    rw [subst_bind b hzx hzN, subst_bind b hzy hzL, subst_bind b hzy hzL,
      subst_bind b hzx hzNL, ihA, ihB]
    congr 1
    ext t
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a.subst y L, ⟨a, ha, rfl⟩, (ihρ a ha).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a.subst x N, ⟨a, ha, rfl⟩, ihρ a ha⟩

end Term

end

end Papers.arxiv_2405_00440
