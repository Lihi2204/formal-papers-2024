module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Costantino Delizia, Mikel E. Garciarena,
   Marialaura Noce, "On verbal subgroups of the group of automorphisms of regular rooted trees",
   arXiv:2402.08501, https://arxiv.org/abs/2402.08501. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.MarkedGroup.Word
public import Papers.arxiv_2402_08501.DerivedSubgroup
import Papers.arxiv_2402_08501.PermPrelims

/-!
# Endomorphic Closure, Full Invariance, and Preliminary Closure Lemmas

This module formalizes Section 3 (lines 441–578) of Delizia, Garciarena, and Noce
(*On verbal subgroups of the group of automorphisms of regular rooted trees*, `arXiv:2402.08501`):

1. **Endomorphic closure and fully invariant subgroups**:
   `endomorphicClosure g` ($\langle\langle g \rangle\rangle$), `IsFullyInvariant`, containment
   $\langle g \rangle^G \le \langle\langle g \rangle\rangle$
   (`normalClosure_singleton_le_endomorphicClosure`), characterization
   `isFullyInvariant_iff_forall_endomorphicClosure_le`, and full invariance of verbal subgroups
   (`isFullyInvariant_verbalSubgroup`).
2. **Coordinate-shift and lifting endomorphisms (Lemmas 9–11)**:
   - `mem_endomorphicClosure_const_of_single` (**Lemma 9**, `Lemma: Circular`), proved via
     inner automorphisms `rootedPermHom (Equiv.swap 0 k)` (repairing the source shift map
     $\theta$);
   - `endomorphicClosure_le_of_mem`, `wreathPair_conj_mem_normalClosure`,
     `wreathPair_zpow_pm_one_mem_normalClosure`, and
     `branchingProduct_endomorphicClosure_le_of_single` (**Lemma 10(i)–(iv)**) via `overlinePhi`;
   - `levelLiftEndo` and `map_rigidLift_endomorphicClosure_le` for deep rigid-lift propagation;
   - `commutator_inf_st1_le_endomorphicClosure_of_pair` (**Lemma 11**, `Lemma: Split`).
3. **Endomorphic closures of specific classes of elements (Lemmas 12–14)**:
   - `endomorphicClosure_eq_top_of_not_mem_commutator` (**Lemma 12**);
   - `commutator_inf_st1_le_endomorphicClosure_pair` (**Lemma 13**);
   - `endomorphicClosure_eq_commutator_of_mem_commutator_not_mem_st1` (**Lemma 14**), using
     $x = (a^{-1}, 1, \dots, 1)$ so $h^x h^{-1} = (a, a^{-1}, 1, \dots, 1)$.

All results hold under standard Lean axioms.

## Source correspondence

- `survey.tex`, Section 1 (line 164) and Section 3 (lines 441–578):
  Lemmas 9–14 and the lifted endomorphism $\overline{\varphi}$.

## Formalization notes

- Proof of Lemma 9 (`survey.tex` line 450): $\theta((x_1,\dots,x_d)\sigma) =
  (x_2,\dots,x_d,x_1)\sigma$ fails to preserve multiplication for $d \ge 3$; the formalization
  proves Lemma 9 via conjugation by `rootedPermHom`.
- Proof of Lemma 10(ii) (`survey.tex` line 480): displays $x_{\sigma(1)}$ instead of
  $x_{\sigma(d)}$ in the last coordinate of $g^x$; `wreathPair_conj_mem_normalClosure` proves the
  intended statement.
- Proof of Lemma 14 (`survey.tex` lines 576–577): $x = (a^{-1}, a, 1, \dots, 1)$ does not give
  $h^x h^{-1} = (a, a^{-1}, 1, \dots, 1)$; using $x = (a^{-1}, 1, \dots, 1)$ produces
  $(a, a^{-1}, 1, \dots, 1)$ directly.
-/

public section

namespace Papers.arxiv_2402_08501

/-! ### 1. Endomorphic Closure and Fully Invariant Subgroups -/

section EndomorphicAndFullyInvariant

variable {G : Type*} [Group G]

/-- Endomorphic closure $\langle\langle g \rangle\rangle := \langle \varphi(g) \mid
\varphi \in \mathrm{End}(G) \rangle$. -/
def endomorphicClosure (g : G) : Subgroup G :=
  Subgroup.closure {x : G | ∃ φ : G →* G, φ g = x}

/-- Definitional unfolding of `endomorphicClosure`. -/
theorem endomorphicClosure_def (g : G) :
    endomorphicClosure g = Subgroup.closure {x : G | ∃ φ : G →* G, φ g = x} := by rfl

/-- Any endomorphic image `φ g` lies in `endomorphicClosure g`. -/
theorem map_mem_endomorphicClosure (φ : G →* G) (g : G) : φ g ∈ endomorphicClosure g :=
  Subgroup.subset_closure ⟨φ, rfl⟩

/-- Every element `g` lies in `endomorphicClosure g`. -/
@[simp]
theorem mem_endomorphicClosure_self (g : G) : g ∈ endomorphicClosure g :=
  map_mem_endomorphicClosure (MonoidHom.id G) g

/-- A subgroup `H : Subgroup G` is fully invariant if `H.map φ ≤ H` for every endomorphism
`φ : G →* G`. -/
def IsFullyInvariant (H : Subgroup G) : Prop :=
  ∀ φ : G →* G, H.map φ ≤ H

/-- Definitional unfolding of `IsFullyInvariant`. -/
theorem isFullyInvariant_def (H : Subgroup G) :
    IsFullyInvariant H = (∀ φ : G →* G, H.map φ ≤ H) := by rfl

/-- Equivalence characterization of `IsFullyInvariant`. -/
@[simp, grind =]
theorem isFullyInvariant_iff {H : Subgroup G} :
    IsFullyInvariant H ↔ ∀ φ : G →* G, ∀ h ∈ H, φ h ∈ H := by
  rw [isFullyInvariant_def]
  refine forall_congr' fun φ ↦ ?_
  rw [Subgroup.map_le_iff_le_comap]
  exact ⟨fun h a ha ↦ h ha, fun h a ha ↦ h a ha⟩

/-- Apply a fully invariant subgroup to an endomorphism image. -/
theorem IsFullyInvariant.map_mem {H : Subgroup G} (hH : IsFullyInvariant H) (φ : G →* G)
    {x : G} (hx : x ∈ H) : φ x ∈ H :=
  isFullyInvariant_iff.mp hH φ x hx

/-- Every fully invariant subgroup is characteristic. -/
theorem IsFullyInvariant.characteristic {H : Subgroup G} (hH : IsFullyInvariant H) :
    H.Characteristic :=
  Subgroup.characteristic_iff_le_comap.mpr fun φ ↦
    Subgroup.map_le_iff_le_comap.mp (hH φ.toMonoidHom)

/-- Every fully invariant subgroup is normal. -/
theorem IsFullyInvariant.normal {H : Subgroup G} (hH : IsFullyInvariant H) : H.Normal :=
  ⟨fun n hn g ↦ by simpa [MulAut.conj_apply] using hH.map_mem (MulAut.conj g).toMonoidHom hn⟩

/-- `endomorphicClosure g` is fully invariant for every `g : G`. -/
theorem isFullyInvariant_endomorphicClosure (g : G) :
    IsFullyInvariant (endomorphicClosure g) := by
  intro ψ
  rw [Subgroup.map_le_iff_le_comap, endomorphicClosure_def, Subgroup.closure_le]
  rintro _ ⟨φ, rfl⟩
  change ψ (φ g) ∈ endomorphicClosure g
  rw [← MonoidHom.comp_apply]
  exact map_mem_endomorphicClosure (ψ.comp φ) g

/-- `endomorphicClosure g` is a normal subgroup of `G`. -/
instance instNormalEndomorphicClosure (g : G) : (endomorphicClosure g).Normal :=
  (isFullyInvariant_endomorphicClosure g).normal

/-- The normal closure $\langle g \rangle^G$ is contained in $\langle\langle g \rangle\rangle$. -/
theorem normalClosure_singleton_le_endomorphicClosure (g : G) :
    Subgroup.normalClosure ({g} : Set G) ≤ endomorphicClosure g := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro x hx
  rw [Set.mem_singleton_iff] at hx
  rw [hx]
  exact mem_endomorphicClosure_self g

/-- A subgroup `H` is fully invariant if and only if `endomorphicClosure h ≤ H` for all
`h ∈ H`. -/
theorem isFullyInvariant_iff_forall_endomorphicClosure_le (H : Subgroup G) :
    IsFullyInvariant H ↔ ∀ h ∈ H, endomorphicClosure h ≤ H := by
  constructor
  · intro hH h hh
    rw [endomorphicClosure_def, Subgroup.closure_le]
    rintro x ⟨φ, rfl⟩
    exact hH.map_mem φ hh
  · intro hH φ
    rw [Subgroup.map_le_iff_le_comap]
    intro h hh
    exact hH h hh (map_mem_endomorphicClosure φ h)

/-- If `H` is fully invariant and `g ∈ H`, then `endomorphicClosure g ≤ H`. -/
theorem endomorphicClosure_le_of_isFullyInvariant {H : Subgroup G} (hH : IsFullyInvariant H)
    {g : G} (hg : g ∈ H) : endomorphicClosure g ≤ H :=
  (isFullyInvariant_iff_forall_endomorphicClosure_le H).mp hH g hg

/-- **Lemma 10(i)**: if `h ∈ endomorphicClosure g`, then
`endomorphicClosure h ≤ endomorphicClosure g`. -/
theorem endomorphicClosure_le_of_mem {g h : G} (hh : h ∈ endomorphicClosure g) :
    endomorphicClosure h ≤ endomorphicClosure g :=
  endomorphicClosure_le_of_isFullyInvariant (isFullyInvariant_endomorphicClosure g) hh

/-- Intersection of two fully invariant subgroups is fully invariant. -/
theorem isFullyInvariant_inf {H K : Subgroup G} (hH : IsFullyInvariant H)
    (hK : IsFullyInvariant K) : IsFullyInvariant (H ⊓ K) := by
  intro φ
  exact le_inf ((Subgroup.map_mono inf_le_left).trans (hH φ))
    ((Subgroup.map_mono inf_le_right).trans (hK φ))

private lemma paperConj_mem_endomorphicClosure {g x : G} (hx : x ∈ endomorphicClosure g) (c : G) :
    paperConj x c ∈ endomorphicClosure g := by
  rw [paperConj_def]
  have h := (instNormalEndomorphicClosure g).conj_mem x hx c⁻¹
  simpa using h

private lemma paperConj_mem_normalClosure {S : Set G} {x : G} (hx : x ∈ Subgroup.normalClosure S)
    (c : G) : paperConj x c ∈ Subgroup.normalClosure S := by
  rw [paperConj_def]
  have hnorm : (Subgroup.normalClosure S).Normal := inferInstance
  have h := hnorm.conj_mem x hx c⁻¹
  simpa using h

end EndomorphicAndFullyInvariant

section ExplicitFullyInvariant

/-- The top subgroup `⊤` is fully invariant in any group. -/
theorem isFullyInvariant_top (G : Type*) [Group G] : IsFullyInvariant (⊤ : Subgroup G) :=
  fun _ ↦ le_top

/-- The trivial subgroup `⊥` is fully invariant in any group. -/
theorem isFullyInvariant_bot (G : Type*) [Group G] : IsFullyInvariant (⊥ : Subgroup G) := by
  rw [isFullyInvariant_iff]
  rintro φ _ rfl
  exact map_one φ

/-- The derived subgroup `commutator G` is fully invariant. -/
theorem isFullyInvariant_commutator (G : Type*) [Group G] : IsFullyInvariant (commutator G) := by
  intro φ
  rw [Subgroup.map_le_iff_le_comap, commutator_eq_closure_paperComm, Subgroup.closure_le]
  rintro _ ⟨a, b, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_comap, ← commutator_eq_closure_paperComm,
    show φ (paperComm a b) = paperComm (φ a) (φ b) by simp [paperComm_def]]
  exact paperComm_mem_commutator (φ a) (φ b)

/-- Every verbal subgroup `Group.verbalSubgroup G W` is fully invariant. -/
theorem isFullyInvariant_verbalSubgroup (G : Type*) [Group G] {α : Type*}
    (W : Set (FreeGroup α)) : IsFullyInvariant (Group.verbalSubgroup G W) := by
  intro φ
  exact Group.map_verbalSubgroup_le φ W

end ExplicitFullyInvariant

/-! ### 2. Lifting Endomorphisms and Lemmas 9–11 -/

section CircularAndSplit

private lemma list_prod_ite_eq {α G : Type*} [Group G] [DecidableEq α] (f : α → G) :
    ∀ {L : List α}, L.Nodup → ∀ a : α,
      (L.map (fun k ↦ if a = k then f k else 1)).prod = if a ∈ L then f a else 1
  | [], _, a => by simp
  | x :: L, hL, a => by
    rw [List.nodup_cons] at hL
    have ih := list_prod_ite_eq f hL.2 a
    rw [List.map_cons, List.prod_cons, ih]
    by_cases hax : a = x
    · subst hax; simp [hL.1]
    · simp [hax]

private lemma prod_single_coord_wreathPair {d : ℕ} (f : Fin d → TreeAut (Fin d)) :
    ((List.finRange d).map
        (fun k : Fin d ↦ wreathPair (fun j : Fin d ↦ if j = k then f k else 1) 1)).prod =
      wreathPair f 1 := by
  have hmap :
      (List.finRange d).map
          (fun k : Fin d ↦ wreathPair (fun j : Fin d ↦ if j = k then f k else 1) 1) =
        ((List.finRange d).map (fun k j : Fin d ↦ if j = k then f k else 1)).map
          (fun g ↦ wreathPair g 1) := by
    rw [List.map_map]; rfl
  rw [hmap, wreathPair_listProd, wreathPair_eq_iff]
  refine ⟨funext fun j ↦ ?_, rfl⟩
  have h := list_prod_ite_eq f (List.nodup_finRange d) j
  simp only [List.mem_finRange, ite_true] at h
  simpa [List.map_map, Function.comp_def] using h

/-- Coordinatewise endomorphism $\overline{\varphi}((x_1, \dots, x_d)\sigma) :=
(\varphi(x_1), \dots, \varphi(x_d))\sigma$ (`Equation: How endomorphism work`). -/
def overlinePhi {X : Type*} (φ : TreeAut X →* TreeAut X) : TreeAut X →* TreeAut X where
  toFun g := wreathPair (fun y ↦ φ (g.restrictLetter (g.firstLevelPerm.symm y))) g.firstLevelPerm
  map_one' := by
    simp only [TreeAut.firstLevelPerm_one, TreeAut.one_restrictLetter, map_one]
    exact wreathPair_one
  map_mul' g h := by
    obtain ⟨f₁, σ₁, rfl⟩ : ∃ f₁ σ₁, wreathPair f₁ σ₁ = g :=
      ⟨_, _, wreathPair_firstLevelPerm_inv g⟩
    obtain ⟨f₂, σ₂, rfl⟩ : ∃ f₂ σ₂, wreathPair f₂ σ₂ = h :=
      ⟨_, _, wreathPair_firstLevelPerm_inv h⟩
    have hspec (a : X → TreeAut X) (π : Equiv.Perm X) :
        wreathPair (fun y ↦ φ ((wreathPair a π).restrictLetter
          ((wreathPair a π).firstLevelPerm.symm y))) (wreathPair a π).firstLevelPerm =
          wreathPair (fun y ↦ φ (a y)) π := by simp
    rw [wreathPair_mul, hspec, hspec, hspec, wreathPair_mul]
    exact congrArg (wreathPair · _) (funext fun i ↦ map_mul φ _ _)

/-- Evaluation of `overlinePhi φ` on `wreathPair f σ`. -/
@[simp, grind =]
theorem overlinePhi_wreathPair {X : Type*} (φ : TreeAut X →* TreeAut X) (f : X → TreeAut X)
    (σ : Equiv.Perm X) :
    overlinePhi φ (wreathPair f σ) = wreathPair (fun i ↦ φ (f i)) σ := by
  dsimp [overlinePhi]; simp

/-- Level-`n` diagonal endomorphism lift `levelLiftEndo n φ`. -/
def levelLiftEndo {X : Type*} : ℕ → (TreeAut X →* TreeAut X) → (TreeAut X →* TreeAut X)
  | 0, φ => φ
  | n + 1, φ => overlinePhi (levelLiftEndo n φ)

private lemma rigidLift_cons_eq_wreathPair {X : Type*} [DecidableEq X] (x : X) (v : List X)
    (k : TreeAut X) :
    TreeAut.rigidLift (x :: v) k =
      wreathPair (fun i : X ↦ if i = x then TreeAut.rigidLift v k else 1) 1 := by
  rw [← List.singleton_append, TreeAut.rigidLift_append_apply]
  ext1 w
  cases w with
  | nil => simp
  | cons y u =>
    rw [wreathPair_cons, Equiv.Perm.one_apply]
    by_cases hy : y = x
    · subst hy; simpa using TreeAut.rigidLift_apply_append [y] (TreeAut.rigidLift v k) u
    · have hnot : ¬ ([x] : List X) <+: y :: u := by
        intro hpre
        obtain ⟨l', h1, _⟩ := List.cons_prefix_iff.mp hpre
        exact hy (List.cons.inj h1).1
      rw [TreeAut.rigidLift_apply_of_not_prefix hnot]
      simp [hy]

/-- `levelLiftEndo v.length φ` acts on `TreeAut.rigidLift v h` by applying `φ` inside `v`. -/
theorem levelLiftEndo_rigidLift {X : Type*} (φ : TreeAut X →* TreeAut X) (v : List X)
    (h : TreeAut X) :
    levelLiftEndo v.length φ (TreeAut.rigidLift v h) = TreeAut.rigidLift v (φ h) := by
  classical
  induction v with
  | nil => simp [levelLiftEndo, TreeAut.rigidLift_nil]
  | cons x v ih =>
    rw [List.length_cons, levelLiftEndo, rigidLift_cons_eq_wreathPair x v h,
      overlinePhi_wreathPair, rigidLift_cons_eq_wreathPair x v (φ h)]
    refine congrArg (wreathPair · 1) (funext fun i ↦ ?_)
    split_ifs
    · exact ih
    · exact map_one _

/-- Pushing `endomorphicClosure h` through `TreeAut.rigidLift v` lands inside
`endomorphicClosure (TreeAut.rigidLift v h)`. -/
theorem map_rigidLift_endomorphicClosure_le {X : Type*} (v : List X) (h : TreeAut X) :
    (endomorphicClosure h).map (TreeAut.rigidLift v) ≤
      endomorphicClosure (TreeAut.rigidLift v h) := by
  rw [Subgroup.map_le_iff_le_comap, endomorphicClosure_def, Subgroup.closure_le]
  rintro _ ⟨φ, rfl⟩
  change TreeAut.rigidLift v (φ h) ∈ endomorphicClosure (TreeAut.rigidLift v h)
  rw [← levelLiftEndo_rigidLift φ v h]
  exact map_mem_endomorphicClosure (levelLiftEndo v.length φ) (TreeAut.rigidLift v h)

/-- **Lemma 9** (`Lemma: Circular`): if $(x, 1, \dots, 1) \in \langle\langle g \rangle\rangle$,
then $(x, x, \dots, x) \in \langle\langle g \rangle\rangle$. -/
theorem mem_endomorphicClosure_const_of_single {d : ℕ} {g x : TreeAut (Fin d)}
    (hx : wreathPair (fun i : Fin d ↦ if i.1 = 0 then x else 1) 1 ∈ endomorphicClosure g) :
    wreathPair (fun _ : Fin d ↦ x) 1 ∈ endomorphicClosure g := by
  by_cases hd0 : d = 0
  · subst hd0
    have hconst : (fun _ : Fin 0 ↦ x) = (fun i : Fin 0 ↦ if i.1 = 0 then x else 1) :=
      funext fun i ↦ i.elim0
    simpa [hconst] using hx
  · let z₀ : Fin d := ⟨0, Nat.pos_of_ne_zero hd0⟩
    have hcoord (k : Fin d) :
        wreathPair (fun j : Fin d ↦ if j = k then x else 1) 1 ∈ endomorphicClosure g := by
      have hconj := paperConj_mem_endomorphicClosure hx (rootedPermHom (Equiv.swap z₀ k))
      rw [wreathPair_conj_rootedPermHom] at hconj
      convert hconj using 2
      · funext j
        have hj : (Equiv.swap z₀ k j).1 = 0 ↔ j = k := by
          rw [show ((Equiv.swap z₀ k j).1 = 0) ↔ Equiv.swap z₀ k j = z₀ from
            ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩]
          exact Equiv.swap_apply_eq_iff.trans (by simp [Equiv.swap_apply_left])
        simp [hj]
      · simp
    rw [← prod_single_coord_wreathPair (fun _ : Fin d ↦ x)]
    exact Subgroup.list_prod_mem _ fun y hy ↦ by
      rw [List.mem_map] at hy
      obtain ⟨k, _, rfl⟩ := hy
      exact hcoord k

/-- **Lemma 10(ii)**: conjugating `(g_1, ..., g_d) ∈ St(1)` by `(x_1, ..., x_d)σ` produces
$(g_{\sigma(1)}^{x_{\sigma(1)}}, \dots, g_{\sigma(d)}^{x_{\sigma(d)}}) \in
\langle g \rangle^{\mathrm{Aut}\,\mathcal{T}}$. -/
theorem wreathPair_conj_mem_normalClosure {X : Type*} (f x : X → TreeAut X) (σ : Equiv.Perm X) :
    wreathPair (fun i ↦ paperConj (f (σ i)) (x (σ i))) 1 ∈
      Subgroup.normalClosure ({wreathPair f 1} : Set (TreeAut X)) := by
  have hmem : wreathPair f 1 ∈ Subgroup.normalClosure ({wreathPair f 1} : Set (TreeAut X)) :=
    Subgroup.subset_normalClosure rfl
  have hconj := paperConj_mem_normalClosure hmem (wreathPair x σ)
  rw [wreathPair_conj] at hconj
  simpa [paperConj_def, Equiv.Perm.one_apply] using hconj

/-- **Lemma 10(iii)**: if `g = (g_1, ..., g_d) ∈ St(1)`, then `(g_1^{ε_1}, ..., g_d^{ε_d}) ∈
\langle g \rangle^{\mathrm{Aut}\,\mathcal{T}}` for all signs `ε_i ∈ {1, -1}`. -/
theorem wreathPair_zpow_pm_one_mem_normalClosure {X : Type*} [Finite X] (f : X → TreeAut X)
    (ε : X → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    wreathPair (fun i ↦ f i ^ ε i) 1 ∈
      Subgroup.normalClosure ({wreathPair f 1} : Set (TreeAut X)) := by
  choose x hx using fun i : X ↦ show ∃ y : TreeAut X, paperConj (f i) y = f i ^ ε i from by
    rcases hε i with h1 | hm1
    · exact ⟨1, by simp [h1]⟩
    · obtain ⟨y, hy⟩ := exists_paperConj_eq_inv (f i)
      exact ⟨y, by simpa [hm1] using hy⟩
  have hmem := wreathPair_conj_mem_normalClosure f x 1
  have heq : (fun i ↦ paperConj (f ((1 : Equiv.Perm X) i)) (x ((1 : Equiv.Perm X) i))) =
      fun i ↦ f i ^ ε i := funext fun i ↦ by simpa using hx i
  rwa [heq] at hmem

private lemma mem_endomorphicClosure_pair_of_inv_pair {d : ℕ} {g a : TreeAut (Fin d)}
    (ha : wreathPair (fun i : Fin d ↦ if i.1 = 0 then a else if i.1 = 1 then a⁻¹ else 1) 1 ∈
      endomorphicClosure g) :
    wreathPair (fun i : Fin d ↦ if i.1 = 0 ∨ i.1 = 1 then a else 1) 1 ∈ endomorphicClosure g := by
  let ε : Fin d → ℤ := fun i ↦ if i.1 = 1 then -1 else 1
  have hpm := wreathPair_zpow_pm_one_mem_normalClosure
    (fun i : Fin d ↦ if i.1 = 0 then a else if i.1 = 1 then a⁻¹ else 1) ε (fun i ↦ by
      dsimp [ε]; split_ifs <;> simp)
  have heq :
      (fun i : Fin d ↦ (if i.1 = 0 then a else if i.1 = 1 then a⁻¹ else 1) ^ ε i) =
        fun i : Fin d ↦ if i.1 = 0 ∨ i.1 = 1 then a else 1 := by
    ext1 i
    by_cases h0 : i.1 = 0
    · simp [ε, h0]
    · by_cases h1 : i.1 = 1
      · simp [ε, h1]
      · simp [ε, h0, h1]
  rw [heq] at hpm
  exact endomorphicClosure_le_of_mem ha (normalClosure_singleton_le_endomorphicClosure _ hpm)

/-- **Lemma 10(iv)**: if $g = (1, \dots, 1, g_i, 1, \dots, 1)$, then
$\langle\langle g_i \rangle\rangle \times \dots \times \langle\langle g_i \rangle\rangle \le
\langle\langle g \rangle\rangle$. -/
theorem branchingProduct_endomorphicClosure_le_of_single {d : ℕ} {g h : TreeAut (Fin d)}
    {i : Fin d} (hg : g = wreathPair (fun j : Fin d ↦ if j = i then h else 1) 1) :
    TreeAut.branchingProduct (endomorphicClosure h) ≤ endomorphicClosure g := by
  intro z hz
  obtain ⟨f, σ, rfl⟩ : ∃ f σ, wreathPair f σ = z :=
    ⟨_, _, wreathPair_firstLevelPerm_inv z⟩
  rw [mem_branchingProduct_iff_wreathPair] at hz
  obtain ⟨rfl, hf⟩ := hz
  let z₀ : Fin d := ⟨0, i.pos⟩
  have hsingle0 : wreathPair (fun j : Fin d ↦ if j = z₀ then h else 1) 1 ∈
      endomorphicClosure g := by
    have hconj := paperConj_mem_endomorphicClosure (mem_endomorphicClosure_self g)
      (rootedPermHom (Equiv.swap z₀ i))
    rw [hg, wreathPair_conj_rootedPermHom] at hconj
    convert hconj using 2
    · funext j; simp [Equiv.swap_apply_eq_iff]
    · simp
  have hsub : ∀ a ∈ endomorphicClosure h,
      wreathPair (fun j : Fin d ↦ if j = z₀ then a else 1) 1 ∈ endomorphicClosure g := by
    intro a ha
    have hmem := (map_rigidLift_endomorphicClosure_le [z₀] h) ⟨a, ha, rfl⟩
    rw [rigidLift_cons_eq_wreathPair z₀ [] a, rigidLift_cons_eq_wreathPair z₀ [] h] at hmem
    simpa [TreeAut.rigidLift_nil] using endomorphicClosure_le_of_mem hsingle0 hmem
  have hcoord (k : Fin d) :
      wreathPair (fun j : Fin d ↦ if j = k then f k else 1) 1 ∈ endomorphicClosure g := by
    have hconj := paperConj_mem_endomorphicClosure (hsub (f k) (hf k))
      (rootedPermHom (Equiv.swap z₀ k))
    rw [wreathPair_conj_rootedPermHom] at hconj
    convert hconj using 2
    · funext j; simp [Equiv.swap_apply_eq_iff]
    · simp
  rw [← prod_single_coord_wreathPair f]
  exact Subgroup.list_prod_mem _ fun y hy ↦ by
    rw [List.mem_map] at hy
    obtain ⟨k, _, rfl⟩ := hy
    exact hcoord k

private lemma swap_two_coords {d : ℕ} {j₀ j₁ k₀ k₁ : Fin d} (hj : j₀ ≠ j₁) (hk : k₀ ≠ k₁) :
    ∃ π : Equiv.Perm (Fin d), π k₀ = j₀ ∧ π k₁ = j₁ := by
  let π₁ := Equiv.swap k₀ j₀
  let b := π₁ k₁
  have hbj : b ≠ j₀ := fun h ↦ hk (π₁.injective (by simpa [b, π₁] using h.symm))
  refine ⟨Equiv.swap b j₁ * π₁, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, show π₁ k₀ = j₀ from Equiv.swap_apply_left k₀ j₀,
      Equiv.swap_apply_of_ne_of_ne hbj.symm hj]
  · rw [Equiv.Perm.mul_apply]; exact Equiv.swap_apply_left b j₁

/-- **Lemma 11** (`Lemma: Split`): if $\langle\langle g \rangle\rangle$ contains every
$(x, x, 1, \dots, 1)$, then $(\mathrm{Aut}\,\mathcal{T})' \cap \mathrm{St}(1) \le
\langle\langle g \rangle\rangle$. -/
theorem commutator_inf_st1_le_endomorphicClosure_of_pair {d : ℕ} {g : TreeAut (Fin d)}
    (hpair : ∀ x : TreeAut (Fin d),
      wreathPair (fun i : Fin d ↦ if i.1 = 0 ∨ i.1 = 1 then x else 1) 1 ∈
        endomorphicClosure g) :
    commutator (TreeAut (Fin d)) ⊓ TreeAut.levelStabilizer ⊤ 1 ≤ endomorphicClosure g := by
  by_cases hd : d ≤ 1
  · have : Subsingleton (TreeAut (Fin d)) :=
      ⟨fun a b ↦ TreeAut.ext fun w ↦ List.ext_getElem (by simp [TreeAut.length_apply])
        fun k _ _ ↦ have : Subsingleton (Fin d) := Fin.subsingleton_iff_le_one.mpr hd
          Subsingleton.elim _ _⟩
    intro h _
    rw [Subsingleton.elim h 1]
    exact Subgroup.one_mem _
  · have hd2 : 2 ≤ d := by omega
    let i₀ : Fin d := ⟨0, by omega⟩
    let i₁ : Fin d := ⟨1, by omega⟩
    have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    have hpair_inv (x : TreeAut (Fin d)) :
        wreathPair (fun i : Fin d ↦ if i.1 = 0 then x else if i.1 = 1 then x⁻¹ else 1) 1 ∈
          endomorphicClosure g := by
      let u := wreathPair (fun i : Fin d ↦ if i.1 = 0 ∨ i.1 = 1 then x else 1) 1
      let ε : Fin d → ℤ := fun i ↦ if i.1 = 1 then -1 else 1
      have hmem := wreathPair_zpow_pm_one_mem_normalClosure
        (fun i : Fin d ↦ if i.1 = 0 ∨ i.1 = 1 then x else 1) ε (fun i ↦ by
          dsimp [ε]; split_ifs <;> simp)
      have heq :
          (fun i : Fin d ↦ (if i.1 = 0 ∨ i.1 = 1 then x else 1) ^ ε i) =
            fun i : Fin d ↦ if i.1 = 0 then x else if i.1 = 1 then x⁻¹ else 1 := by
        ext1 i; by_cases h0 : i.1 = 0 <;> by_cases h1 : i.1 = 1 <;> simp [ε, h0, h1]
      rw [heq] at hmem
      exact endomorphicClosure_le_of_mem (hpair x)
        (normalClosure_singleton_le_endomorphicClosure u hmem)
    have hcomm_single (x y : TreeAut (Fin d)) :
        wreathPair (fun i : Fin d ↦ if i.1 = 0 then paperComm x y else 1) 1 ∈
          endomorphicClosure g := by
      let u := wreathPair (fun i : Fin d ↦ if i.1 = 0 ∨ i.1 = 1 then x else 1) 1
      have hconj := wreathPair_conj_mem_normalClosure
        (fun i : Fin d ↦ if i.1 = 0 ∨ i.1 = 1 then x else 1)
        (fun i : Fin d ↦ if i.1 = 0 then y else 1) 1
      have heq :
          (fun i : Fin d ↦ paperConj
            (if ((1 : Equiv.Perm (Fin d)) i).1 = 0 ∨ ((1 : Equiv.Perm (Fin d)) i).1 = 1
              then x else 1)
            (if ((1 : Equiv.Perm (Fin d)) i).1 = 0 then y else 1)) =
            fun i : Fin d ↦ if i.1 = 0 then paperConj x y else if i.1 = 1 then x else 1 := by
        ext1 i; by_cases h0 : i.1 = 0 <;> by_cases h1 : i.1 = 1 <;> simp [h0, h1]
      rw [heq] at hconj
      have h1 := endomorphicClosure_le_of_mem (hpair x)
        (normalClosure_singleton_le_endomorphicClosure u hconj)
      have hmul : u⁻¹ * wreathPair (fun i : Fin d ↦
          if i.1 = 0 then paperConj x y else if i.1 = 1 then x else 1) 1 =
          wreathPair (fun i : Fin d ↦ if i.1 = 0 then paperComm x y else 1) 1 := by
        simp only [u, wreathPair_inv, inv_one, Equiv.Perm.one_apply, wreathPair_mul, one_mul]
        refine congrArg (wreathPair · 1) (funext fun i ↦ ?_)
        by_cases h0 : i.1 = 0 <;> by_cases h1 : i.1 = 1 <;>
          simp [h0, h1, paperConj_def, paperComm_def, mul_assoc]
      rw [← hmul]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (hpair x)) h1
    have hcomm_mem {c : TreeAut (Fin d)} (hc : c ∈ commutator (TreeAut (Fin d))) :
        wreathPair (fun i : Fin d ↦ if i.1 = 0 then c else 1) 1 ∈ endomorphicClosure g := by
      let ι : TreeAut (Fin d) →* TreeAut (Fin d) :=
        { toFun := fun c ↦ wreathPair (fun i : Fin d ↦ if i.1 = 0 then c else 1) 1
          map_one' :=
            (wreathPair_eq_iff.mpr ⟨funext fun i ↦ by split_ifs <;> rfl, rfl⟩).trans wreathPair_one
          map_mul' := fun c₁ c₂ ↦ by
            simp only [wreathPair_mul, inv_one, Equiv.Perm.one_apply, one_mul]
            refine congrArg (wreathPair · 1) (funext fun i ↦ ?_); split_ifs <;> simp }
      have hsub : commutator (TreeAut (Fin d)) ≤ (endomorphicClosure g).comap ι := by
        rw [commutator_eq_closure_paperComm, Subgroup.closure_le]
        rintro _ ⟨x, y, rfl⟩
        exact hcomm_single x y
      exact hsub hc
    intro h hh
    obtain ⟨hh_comm, hh_st⟩ := Subgroup.mem_inf.mp hh
    obtain ⟨f, σ, rfl⟩ : ∃ f σ, wreathPair f σ = h :=
      ⟨_, _, wreathPair_firstLevelPerm_inv h⟩
    have hσ : σ = 1 := by simpa using (TreeAut.mem_levelStabilizer_one_iff.mp hh_st).2
    subst hσ
    have hf_prod : (List.ofFn f).prod ∈ commutator (TreeAut (Fin d)) :=
      (mem_commutator_wreathPair_iff.mp hh_comm).1
    let P : ℕ → TreeAut (Fin d) := fun k ↦ ((List.finRange d).take k |>.map f).prod
    have hP0 : P 0 = 1 := by simp [P]
    have hPd : P d = (List.ofFn f).prod := by
      dsimp [P]; rw [List.take_of_length_le (by simp), List.ofFn_eq_map]
    have hP_succ (k : ℕ) (hk : k < d) : P (k + 1) = P k * f ⟨k, hk⟩ := by
      dsimp [P]
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hk]), List.getElem_finRange]
      simp
    let factor : ℕ → TreeAut (Fin d) := fun k ↦ wreathPair (fun j : Fin d ↦
      if j.1 = k then P (k + 1) else if j.1 = k + 1 then (P (k + 1))⁻¹ else 1) 1
    have hfactor (k : ℕ) (hk : k + 1 < d) : factor k ∈ endomorphicClosure g := by
      let k₀ : Fin d := ⟨k, by omega⟩
      let k₁ : Fin d := ⟨k + 1, hk⟩
      have hk01 : k₀ ≠ k₁ := by simp [k₀, k₁, Fin.ext_iff]
      obtain ⟨π, hπ0, hπ1⟩ := swap_two_coords hi₀₁ hk01
      have hconj := paperConj_mem_endomorphicClosure (hpair_inv (P (k + 1))) (rootedPermHom π)
      rw [wreathPair_conj_rootedPermHom] at hconj
      convert hconj using 2
      · funext j
        have hj0 : (π j).1 = 0 ↔ j.1 = k := by
          rw [show ((π j).1 = 0) ↔ π j = i₀ from ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩,
            show j.1 = k ↔ j = k₀ from ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩, ← hπ0]
          exact π.apply_eq_iff_eq
        have hj1 : (π j).1 = 1 ↔ j.1 = k + 1 := by
          rw [show ((π j).1 = 1) ↔ π j = i₁ from ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩,
            show j.1 = k + 1 ↔ j = k₁ from ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩,
            ← hπ1]
          exact π.apply_eq_iff_eq
        simp [hj0, hj1]
      · simp
    have hprefix : ∀ n : ℕ, n ≤ d - 1 →
        ((List.range n).map factor).prod = wreathPair
          (fun j : Fin d ↦ if j.1 < n then f j else if j.1 = n then (P n)⁻¹ else 1) 1 := by
      intro n
      induction n with
      | zero =>
        intro _
        simp only [List.range_zero, List.map_nil, List.prod_nil, hP0, inv_one]
        rw [show (1 : TreeAut (Fin d)) = wreathPair 1 1 from wreathPair_one.symm]
        exact congrArg (wreathPair · 1) (funext fun j ↦ by simp)
      | succ n ih =>
        intro hn
        rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
          List.prod_singleton, ih (by omega), wreathPair_mul, wreathPair_eq_iff]
        refine ⟨funext fun j ↦ ?_, by simp⟩
        simp only [inv_one, Equiv.Perm.one_apply]
        have hlt : n < d := by omega
        by_cases hjn : j.1 < n
        · simp [hjn, show j.1 ≠ n by omega, show j.1 ≠ n + 1 by omega, show j.1 < n + 1 by omega]
        · by_cases hjeq : j.1 = n
          · have hjfin : (⟨n, hlt⟩ : Fin d) = j := Fin.ext hjeq.symm
            split_ifs <;> try omega
            rw [hP_succ n hlt, hjfin, inv_mul_cancel_left]
          · by_cases hj1 : j.1 = n + 1 <;> simp [hjn, hjeq, hj1, show ¬ j.1 < n + 1 by omega]
    have hlast :
        wreathPair (fun j : Fin d ↦ if j.1 = d - 1 then P d else 1) 1 ∈ endomorphicClosure g := by
      let kd : Fin d := ⟨d - 1, by omega⟩
      have hconj := paperConj_mem_endomorphicClosure (hcomm_mem hf_prod)
        (rootedPermHom (Equiv.swap i₀ kd))
      rw [wreathPair_conj_rootedPermHom] at hconj
      convert hconj using 2
      · funext j
        have hj : (Equiv.swap i₀ kd j).1 = 0 ↔ j.1 = d - 1 := by
          rw [show ((Equiv.swap i₀ kd j).1 = 0) ↔ Equiv.swap i₀ kd j = i₀ from
              ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩,
            show j.1 = d - 1 ↔ j = kd from ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩]
          exact Equiv.swap_apply_eq_iff.trans (by simp [Equiv.swap_apply_left])
        simp [hj, hPd]
      · simp
    have hdecomp :
        ((List.range (d - 1)).map factor).prod *
            wreathPair (fun j : Fin d ↦ if j.1 = d - 1 then P d else 1) 1 =
          wreathPair f 1 := by
      rw [hprefix (d - 1) le_rfl, wreathPair_mul, wreathPair_eq_iff]
      refine ⟨funext fun j ↦ ?_, by simp⟩
      simp only [inv_one, Equiv.Perm.one_apply]
      have hjlt : j.1 < d := j.isLt
      by_cases hlt : j.1 < d - 1
      · simp [hlt, show j.1 ≠ d - 1 by omega]
      · have heq : j.1 = d - 1 := by omega
        have hP_d : P d = P (d - 1) * f j := by
          simpa [show d - 1 + 1 = d by omega, show (⟨d - 1, by omega⟩ : Fin d) = j from
            Fin.ext heq.symm] using hP_succ (d - 1) (by omega)
        simp only [heq, lt_self_iff_false, ↓reduceIte, hP_d, inv_mul_cancel_left]
    rw [← hdecomp]
    refine Subgroup.mul_mem _ (Subgroup.list_prod_mem _ fun y hy ↦ ?_) hlast
    rw [List.mem_map] at hy
    obtain ⟨k, hk, rfl⟩ := hy
    rw [List.mem_range] at hk
    exact hfactor k (by omega)

end CircularAndSplit

/-! ### 3. Endomorphic Closures Outside `M₁` and in `M₁ \ M₂` (Lemmas 12–14) -/

section SpecificElements

/-- **Lemma 12**: if $d \ge 3$ and $g \notin (\mathrm{Aut}\,\mathcal{T}_d)'$, then
$\langle\langle g \rangle\rangle = \mathrm{Aut}\,\mathcal{T}_d$. -/
theorem endomorphicClosure_eq_top_of_not_mem_commutator {d : ℕ} (hd : 3 ≤ d)
    {g : TreeAut (Fin d)} (hg : g ∉ commutator (TreeAut (Fin d))) :
    endomorphicClosure g = ⊤ := by
  rw [eq_top_iff]
  have hg_ker : g ∉ (parityHom d).ker := by rwa [← commutator_eq_ker_parityHom d]
  have hcoord_ex : ∃ k : ℕ, parityCoordHom d k g ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hg_ker (MonoidHom.mem_ker.mpr (by ext k; simpa [parityHom_apply] using hall k))
  obtain ⟨k, hk⟩ := hcoord_ex
  have ha_mem : ∀ a : TreeAut (Fin d), a ^ 2 = 1 → a ∈ endomorphicClosure g := by
    intro a ha
    let φ : TreeAut (Fin d) →* TreeAut (Fin d) :=
      { toFun := fun h ↦ if h ∈ (parityCoordHom d k).ker then 1 else a
        map_one' := by simp
        map_mul' := fun h₁ h₂ ↦ by
          by_cases h1 : h₁ ∈ (parityCoordHom d k).ker <;>
            by_cases h2 : h₂ ∈ (parityCoordHom d k).ker
          · simp [h1, h2, Subgroup.mul_mem]
          · have h12 : h₁ * h₂ ∉ (parityCoordHom d k).ker := fun hmem ↦
              h2 (((parityCoordHom d k).ker.mul_mem_cancel_left h1).mp hmem)
            simp [h1, h2, h12]
          · have h12 : h₁ * h₂ ∉ (parityCoordHom d k).ker := fun hmem ↦
              h1 (((parityCoordHom d k).ker.mul_mem_cancel_right h2).mp hmem)
            simp [h1, h2, h12]
          · have hp (x : TreeAut (Fin d)) (hx : x ∉ (parityCoordHom d k).ker) :
                parityCoordHom d k x = Multiplicative.ofAdd 1 := by
              rw [MonoidHom.mem_ker] at hx
              have hsq : (parityCoordHom d k x).toAdd = 1 := by
                rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1)
                    (parityCoordHom d k x).toAdd with hz | hz
                · exfalso; apply hx; simpa using congrArg Multiplicative.ofAdd hz
                · exact hz
              simpa using congrArg Multiplicative.ofAdd hsq
            have h12 : h₁ * h₂ ∈ (parityCoordHom d k).ker := by
              rw [MonoidHom.mem_ker, map_mul, hp h₁ h1, hp h₂ h2, ← ofAdd_add]; decide
            simp [h1, h2, h12, ← pow_two, ha] }
    have hg_not_k : g ∉ (parityCoordHom d k).ker := by rwa [MonoidHom.mem_ker]
    have hφg : φ g = a := ite_eq_right_iff.mpr fun h ↦ absurd h hg_not_k
    rw [← hφg]
    exact map_mem_endomorphicClosure φ g
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let τPerm : Equiv.Perm (Fin d) := Equiv.swap i₀ i₁
  let τ : TreeAut (Fin d) := rootedPermHom τPerm
  have hτ_sq : τ ^ 2 = 1 := by rw [← map_pow, pow_two, Equiv.swap_mul_self, map_one]
  have hτ_mem : τ ∈ endomorphicClosure g := ha_mem τ hτ_sq
  have hpair : ∀ h : TreeAut (Fin d),
      wreathPair (fun i : Fin d ↦ if i.1 = 0 ∨ i.1 = 1 then h else 1) 1 ∈
        endomorphicClosure g := by
    intro h
    let x := wreathPair (fun i : Fin d ↦ if i.1 = 0 then h⁻¹ else 1) 1
    have hprod : paperConj τ x * τ ∈ endomorphicClosure g :=
      Subgroup.mul_mem _ (paperConj_mem_endomorphicClosure hτ_mem x) hτ_mem
    have hcalc : paperConj τ x * τ =
        wreathPair (fun i : Fin d ↦ if i.1 = 0 then h else if i.1 = 1 then h⁻¹ else 1) 1 := by
      rw [show τ = wreathPair 1 τPerm from rootedPermHom_apply τPerm, wreathPair_conj,
        wreathPair_mul, wreathPair_eq_iff]
      refine ⟨funext fun i ↦ ?_, by simp [τPerm]⟩
      by_cases h0 : i.1 = 0
      · have hi : i = i₀ := Fin.ext h0; simp [hi, τPerm, i₀, i₁]
      · by_cases h1 : i.1 = 1
        · have hi : i = i₁ := Fin.ext h1; simp [hi, τPerm, i₀, i₁]
        · have hi0 : i ≠ i₀ := fun e ↦ h0 (congrArg Fin.val e)
          have hi1 : i ≠ i₁ := fun e ↦ h1 (congrArg Fin.val e)
          simp [τPerm, Equiv.swap_apply_of_ne_of_ne hi0 hi1, h0, h1]
    rw [hcalc] at hprod
    exact mem_endomorphicClosure_pair_of_inv_pair hprod
  have hst1 := commutator_inf_st1_le_endomorphicClosure_of_pair hpair
  have hswap_all : ∀ a b : Fin d, Equiv.swap a b ∈ Subgroup.normalClosure ({τPerm} : Set _) := by
    intro a b
    by_cases hab : a = b
    · subst hab; rw [Equiv.swap_self]; exact Subgroup.one_mem _
    · obtain ⟨π, hπ0, hπ1⟩ := swap_two_coords hi₀₁ hab
      have hc : paperConj τPerm π = Equiv.swap a b := by
        rw [paperConj_def]
        ext1 x
        by_cases hxa : x = a
        · subst hxa
          rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hπ0]
          simp [τPerm, ← hπ1]
        · by_cases hxb : x = b
          · subst hxb
            rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hπ1]
            simp [τPerm, ← hπ0]
          · have h1 : π x ≠ i₀ := fun e ↦ hxa (π.injective (e.trans hπ0.symm))
            have h2 : π x ≠ i₁ := fun e ↦ hxb (π.injective (e.trans hπ1.symm))
            rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
            simp [Equiv.swap_apply_of_ne_of_ne hxa hxb]
      rw [← hc]
      exact paperConj_mem_normalClosure (Subgroup.subset_normalClosure rfl) π
  have hperm_top : Subgroup.normalClosure ({τPerm} : Set (Equiv.Perm (Fin d))) = ⊤ := by
    rw [eq_top_iff]
    intro σ _
    refine Equiv.Perm.swap_induction_on σ (Subgroup.one_mem _) fun σ' x y _ ih ↦ ?_
    exact Subgroup.mul_mem _ (hswap_all x y) ih
  have hrooted : ∀ σ : Equiv.Perm (Fin d), rootedPermHom σ ∈ endomorphicClosure g := by
    intro σ
    have hσ : σ ∈ Subgroup.normalClosure ({τPerm} : Set (Equiv.Perm (Fin d))) := by
      rw [hperm_top]; exact Subgroup.mem_top _
    have hle : (Subgroup.normalClosure ({τPerm} : Set (Equiv.Perm (Fin d)))).map rootedPermHom ≤
        Subgroup.normalClosure ({τ} : Set (TreeAut (Fin d))) :=
      Subgroup.map_le_iff_le_comap.mpr <| Subgroup.normalClosure_le_normal fun _ hx ↦ by
        rcases hx with rfl; exact Subgroup.subset_normalClosure rfl
    exact endomorphicClosure_le_of_mem hτ_mem
      (normalClosure_singleton_le_endomorphicClosure τ (hle ⟨σ, hσ, rfl⟩))
  have hcomm : commutator (TreeAut (Fin d)) ≤ endomorphicClosure g := by
    intro z hz
    have hz' : z ∈ (commutator (TreeAut (Fin d)) : Set (TreeAut (Fin d))) := hz
    rw [commutator_eq_inter_st1_mul_alt] at hz'
    obtain ⟨v, hv, _, ⟨σ, _, rfl⟩, rfl⟩ := Set.mem_mul.mp hz'
    exact Subgroup.mul_mem _ (hst1 hv) (hrooted σ)
  intro z _
  obtain ⟨a, ha_sq, _, hz_comm⟩ := exists_sq_eq_one_ne_one_in_coset_commutator hd z
  simpa using Subgroup.mul_mem _ (hcomm hz_comm) (ha_mem a ha_sq)

/-- **Lemma 13**: if $d \ge 3$ and $h_1 \notin (\mathrm{Aut}\,\mathcal{T}_d)'$, then
$(\mathrm{Aut}\,\mathcal{T}_d)' \cap \mathrm{St}(1) \le
\langle\langle (h_1, h_1, 1, \dots, 1) \rangle\rangle$. -/
theorem commutator_inf_st1_le_endomorphicClosure_pair {d : ℕ} (hd : 3 ≤ d)
    {h₁ : TreeAut (Fin d)} (hh₁ : h₁ ∉ commutator (TreeAut (Fin d))) :
    commutator (TreeAut (Fin d)) ⊓ TreeAut.levelStabilizer ⊤ 1 ≤
      endomorphicClosure (wreathPair (fun i : Fin d ↦ if i.1 = 0 ∨ i.1 = 1 then h₁ else 1) 1) := by
  let h := wreathPair (fun i : Fin d ↦ if i.1 = 0 ∨ i.1 = 1 then h₁ else 1) 1
  refine commutator_inf_st1_le_endomorphicClosure_of_pair fun a ↦ ?_
  let ι : TreeAut (Fin d) →* TreeAut (Fin d) :=
    { toFun := fun x ↦ wreathPair (fun i : Fin d ↦ if i.1 = 0 ∨ i.1 = 1 then x else 1) 1
      map_one' :=
        (wreathPair_eq_iff.mpr ⟨funext fun i ↦ by split_ifs <;> rfl, rfl⟩).trans wreathPair_one
      map_mul' := fun x y ↦ by
        simp only [wreathPair_mul, inv_one, Equiv.Perm.one_apply, one_mul]
        refine congrArg (wreathPair · 1) (funext fun i ↦ ?_); split_ifs <;> simp }
  have hsub : endomorphicClosure h₁ ≤ (endomorphicClosure h).comap ι := by
    rw [endomorphicClosure_def, Subgroup.closure_le]
    rintro _ ⟨φ, rfl⟩
    change ι (φ h₁) ∈ endomorphicClosure h
    have heq : ι (φ h₁) = overlinePhi φ h := by
      rw [overlinePhi_wreathPair]
      refine congrArg (wreathPair · 1) (funext fun i ↦ ?_); split_ifs <;> simp
    rw [heq]
    exact map_mem_endomorphicClosure (overlinePhi φ) h
  have ha : a ∈ endomorphicClosure h₁ := by
    rw [endomorphicClosure_eq_top_of_not_mem_commutator hd hh₁]
    exact Subgroup.mem_top a
  exact hsub ha

/-- **Lemma 14** (`Lemma: if g in the derivative of autT but not in the first level`): if
$d \neq 2, 4$ and $g \in (\mathrm{Aut}\,\mathcal{T}_d)' \setminus \mathrm{St}(1)$, then
$\langle\langle g \rangle\rangle = (\mathrm{Aut}\,\mathcal{T}_d)'$. -/
theorem endomorphicClosure_eq_commutator_of_mem_commutator_not_mem_st1 {d : ℕ}
    (hd2 : d ≠ 2) (hd4 : d ≠ 4) {g : TreeAut (Fin d)}
    (hg_comm : g ∈ commutator (TreeAut (Fin d)))
    (hg_st : g ∉ TreeAut.levelStabilizer ⊤ 1) :
    endomorphicClosure g = commutator (TreeAut (Fin d)) := by
  by_cases hd1 : d ≤ 1
  · exfalso
    have : Subsingleton (TreeAut (Fin d)) :=
      ⟨fun a b ↦ TreeAut.ext fun w ↦ List.ext_getElem (by simp [TreeAut.length_apply])
        fun k _ _ ↦ have : Subsingleton (Fin d) := Fin.subsingleton_iff_le_one.mpr hd1
          Subsingleton.elim _ _⟩
    exact hg_st (by rw [Subsingleton.elim g 1]; exact Subgroup.one_mem _)
  · have hd3 : 3 ≤ d := by omega
    refine le_antisymm
      (endomorphicClosure_le_of_isFullyInvariant (isFullyInvariant_commutator _) hg_comm) ?_
    let proj : TreeAut (Fin d) →* TreeAut (Fin d) := rootedPermHom.comp TreeAut.firstLevelHom
    let σ : Equiv.Perm (Fin d) := g.firstLevelPerm
    have hσ_mem : rootedPermHom σ ∈ endomorphicClosure g := map_mem_endomorphicClosure proj g
    have hσ_alt : σ ∈ alternatingGroup (Fin d) := by
      have hg_rec : wreathPair (fun y ↦ g.restrictLetter (g.firstLevelPerm.symm y)) σ = g :=
        wreathPair_firstLevelPerm_inv g
      exact (mem_commutator_wreathPair_iff.mp (hg_rec.symm ▸ hg_comm)).2
    have hσ_ne : σ ≠ 1 := fun h1 ↦
      hg_st ((TreeAut.mem_levelStabilizer_one_iff).mpr ⟨Subgroup.mem_top _, h1⟩)
    have halt_le := alternatingGroup_le_normalClosure_perm hd4 hσ_alt hσ_ne
    have hrooted_alt : ∀ π ∈ alternatingGroup (Fin d),
        rootedPermHom π ∈ endomorphicClosure g := by
      intro π hπ
      have hmap :
          (Subgroup.normalClosure ({σ} : Set (Equiv.Perm (Fin d)))).map rootedPermHom ≤
            Subgroup.normalClosure ({rootedPermHom σ} : Set (TreeAut (Fin d))) :=
        Subgroup.map_le_iff_le_comap.mpr <| Subgroup.normalClosure_le_normal fun _ hx ↦ by
          rcases hx with rfl; exact Subgroup.subset_normalClosure rfl
      exact (endomorphicClosure_le_of_mem hσ_mem)
        (normalClosure_singleton_le_endomorphicClosure (rootedPermHom σ)
          (hmap ⟨π, halt_le hπ, rfl⟩))
    let i₀ : Fin d := ⟨0, by omega⟩
    let i₁ : Fin d := ⟨1, by omega⟩
    let i₂ : Fin d := ⟨2, by omega⟩
    have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    have hi₁₂ : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
    have hi₀₂ : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
    let c : Equiv.Perm (Fin d) := Equiv.swap i₀ i₁ * Equiv.swap i₁ i₂
    have hc_alt : c ∈ alternatingGroup (Fin d) := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap hi₀₁,
        Equiv.Perm.sign_swap hi₁₂]
      rfl
    have hc_mem : rootedPermHom c ∈ endomorphicClosure g := hrooted_alt c hc_alt
    have hc_inv0 : c⁻¹ i₀ = i₂ := by
      rw [Equiv.Perm.inv_eq_iff_eq]; simp [c, Equiv.Perm.mul_apply]
    have hc_inv1 : c⁻¹ i₁ = i₀ := by
      rw [Equiv.Perm.inv_eq_iff_eq]
      simp [c, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi₀₁ hi₀₂]
    have hc_inv2 : c⁻¹ i₂ = i₁ := by
      rw [Equiv.Perm.inv_eq_iff_eq]
      simp [c, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi₀₂.symm hi₁₂.symm]
    have hpair : ∀ a : TreeAut (Fin d),
        wreathPair (fun i : Fin d ↦ if i.1 = 0 ∨ i.1 = 1 then a else 1) 1 ∈
          endomorphicClosure g := by
      intro a
      let x := wreathPair (fun i : Fin d ↦ if i.1 = 0 then a⁻¹ else 1) 1
      let h := rootedPermHom c
      have hprod : paperConj h x * h⁻¹ ∈ endomorphicClosure g :=
        Subgroup.mul_mem _ (paperConj_mem_endomorphicClosure hc_mem x) (Subgroup.inv_mem _ hc_mem)
      have hcalc : paperConj h x * h⁻¹ =
          wreathPair (fun i : Fin d ↦ if i.1 = 0 then a else if i.1 = 1 then a⁻¹ else 1) 1 := by
        have hh_def : h = wreathPair 1 c := rootedPermHom_apply c
        rw [hh_def, wreathPair_inv, wreathPair_conj, wreathPair_mul, wreathPair_eq_iff]
        refine ⟨funext fun i ↦ ?_, by simp⟩
        simp only [Pi.one_apply, Equiv.Perm.one_apply, inv_one, mul_one]
        by_cases h0 : i.1 = 0
        · have hi : i = i₀ := Fin.ext h0; rw [hi, hc_inv0]; simp [i₀]
        · by_cases h1 : i.1 = 1
          · have hi : i = i₁ := Fin.ext h1; rw [hi, hc_inv1]; simp [i₁, i₀]
          · by_cases h2 : i.1 = 2
            · have hi : i = i₂ := Fin.ext h2; rw [hi, hc_inv2]; simp [i₂, i₁]
            · have hni0 : i ≠ i₀ := fun e ↦ h0 (congrArg Fin.val e)
              have hni1 : i ≠ i₁ := fun e ↦ h1 (congrArg Fin.val e)
              have hni2 : i ≠ i₂ := fun e ↦ h2 (congrArg Fin.val e)
              have hcinv : c⁻¹ i = i := by
                rw [Equiv.Perm.inv_eq_iff_eq]
                simp [c, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hni1 hni2,
                  Equiv.swap_apply_of_ne_of_ne hni0 hni1]
              rw [hcinv]; simp [h0, h1]
      rw [hcalc] at hprod
      exact mem_endomorphicClosure_pair_of_inv_pair hprod
    have hst1 := commutator_inf_st1_le_endomorphicClosure_of_pair hpair
    intro z hz
    have hz' : z ∈ (commutator (TreeAut (Fin d)) : Set (TreeAut (Fin d))) := hz
    rw [commutator_eq_inter_st1_mul_alt] at hz'
    obtain ⟨v, hv, _, ⟨π, hπ, rfl⟩, rfl⟩ := Set.mem_mul.mp hz'
    exact Subgroup.mul_mem _ (hst1 hv) (hrooted_alt π hπ)

end SpecificElements

end Papers.arxiv_2402_08501
