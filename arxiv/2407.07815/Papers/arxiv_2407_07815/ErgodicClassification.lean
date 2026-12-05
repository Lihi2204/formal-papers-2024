module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balazs Szegedy, "A higher-order
   generalization of group theory", arXiv:2407.07815, https://arxiv.org/abs/2407.07815v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.EckmannHilton
public import Papers.arxiv_2407_07815.GluingAndComposition
public import Papers.arxiv_2407_07815.HigherDegreeAbelian

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Classification of $k$-Step, $k$-Ergodic Groupspaces

This module formalizes Section 13 (`\label{Class-k}`, *Classification of $k$-step, $k$-ergodic
groupspaces*, lines 807–934) of Balázs Szegedy, *A higher-order generalization of group theory*
(`arXiv:2407.07815v1`), together with the nilspace and $\mathcal{D}_k(A)$ isomorphism corollaries
used in Section 15, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_07815.pointCube`, `exists_mem_cubes_extend_compl_singleton`,
  `exists_rep_eq_compl_singleton`, `existsUnique_faceEquiv_pointCube`,
  `existsUnique_pointCube_mem_class`, `pointCubeEquiv`: point cubes $q_{w,x}$, completion away from
  any single vertex of $\{0,1\}^{k+1}$, punctured representative selection, and the canonical
  bijections $\psi_w : X \simeq C^k(X) / \thickapprox_i$ for $k$-step, $k$-ergodic groupspaces.
* `Papers.arxiv_2407_07815.exists_rep_areComposable`, `areClassComposable_all`,
  `faceQuotientOp`, `faceEquiv_const_of_comp_cubeReflect_eq`, `faceQuotientZero`,
  `faceQuotientReflect`, `faceQuotientAddGroup`: universal $j$-composability on
  $C^k(X) / \thickapprox_i$, reflection symmetry, the basepoint-independent identity class $E$, and
  the $j$-th group structure on $C^k(X) / \thickapprox_i$.
* `Papers.arxiv_2407_07815.faceQuotientOp_interchange`,
  `eckmann_hilton_eq_and_comm_and_assoc`, `faceQuotientOp_eq`, `faceQuotientOp_comm`,
  `faceQuotientAddCommGroup`, `addCommGroupOfKErgodic`, `pointCubeAddEquiv`: the interchange law,
  Eckmann–Hilton theorem, coincidence and commutativity of $\boxplus_j$ for $k \ge 2$, the
  basepoint-independent abelian group structure on $C^k(X) / \thickapprox_i$, and the induced
  abelian group structure on $X$.
* `Papers.arxiv_2407_07815.pointCubeEquiv_eq_zsmul`, `mk_eq_sum_pointCubeEquiv`,
  `pointCubeEquiv_symm_mk_eq_alternatingCubeSum`, `mk_eq_sub_of_eq_compl_cubeZero`,
  `mem_cubes_succ_iff_alternatingCubeSum_eq_zero`, `higherDegreeStruct_addCommGroupOfKErgodic_eq`,
  `exists_addCommGroup_iso_higherDegreeStruct`: parity sign law $\psi_w(x) = (-1)^{h(w)} \psi(x)$,
  alternating cube sum formula, characterization of $C^{k+1}(X)$, identification
  $C = \mathcal{D}_k(X)$, and classification of $k$-step, $k$-ergodic groupspaces ($k \ge 2$).
* `Papers.arxiv_2407_07815.IsGroupspace.isNilspace_of_isKStep_isKErgodic`,
  `faceQuotientHigherDegreeAddEquiv`, `GroupspaceIso.faceQuotientAddEquiv`,
  `addEquivOfGroupspaceIsoHigherDegree`, `nonempty_groupspaceIso_higherDegreeStruct_iff`:
  nilspace promotion for $k$-step, $k$-ergodic groupspaces ($k \ge 2$) and classification of
  isomorphisms $\mathcal{D}_k(A_1) \simeq \mathcal{D}_k(A_2)$ ($k \ge 1$) by $A_1 \simeq+ A_2$.

## Source correspondence

* Section 13, Definition 13.1 (line 809) & Theorem 13.2 (`\label{class-k-step-k-ergodic}`,
  lines 816–817 & 933): `IsKErgodic`, `higherDegreeStruct_addCommGroupOfKErgodic_eq`,
  `groupspaceIsoHigherDegreeFaceQuotient`, `exists_addCommGroup_iso_higherDegreeStruct`,
  `isGroupspace_and_isKStep_and_isKErgodic_iff_exists_addCommGroup_iso`.
* Section 13, Lemmas 13.3–13.5 & Corollary 13.6 (`\label{gencomp}`, lines 819–842): `pointCube`,
  `exists_mem_cubes_extend_compl_singleton`, `exists_rep_eq_compl_singleton`,
  `existsUnique_faceEquiv_pointCube`, `existsUnique_pointCube_mem_class`, `pointCubeEquiv`,
  `existsUnique_bijective_pointCube_mem_class`.
* Section 13, Lemmas 13.7, 13.9–13.11 & Corollary 13.8 (`\label{gencompose}`,
  lines 847–880): `exists_rep_areComposable`, `areClassComposable_all`, `faceQuotientOp`,
  `faceEquiv_const_of_comp_cubeReflect_eq`, `faceQuotientZero`, `faceQuotientOp_reflect_right`,
  `faceQuotientOp_zero_right`, `faceQuotientOp_zero_left`, `faceQuotientAddGroup`.
* Section 13, Lemma 13.12, Theorem 13.13 & Corollaries 13.14–13.15 (`\label{Eckmann-Hilton}`,
  lines 881–908): `faceQuotientOp_interchange`,
  `eckmann_hilton_eq_and_comm_and_assoc`, `faceQuotientOp_eq`, `faceQuotientOp_comm`,
  `faceQuotientAddCommGroup`, `addCommGroupOfKErgodic`, `pointCubeAddEquiv`.
* Section 13, Lemmas 13.16–13.18 (`\label{corvalues}`, lines 910–932) and
  Section 15 fiber shift identity (line 1054): `pointCubeEquiv_eq_zsmul`,
  `mk_eq_sum_pointCubeEquiv`, `pointCubeEquiv_symm_mk_eq_alternatingCubeSum`,
  `mk_eq_sub_of_eq_compl_cubeZero`, `mem_cubes_succ_iff_alternatingCubeSum_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

universe u

namespace Papers.arxiv_2407_07815

/-! ### Face-gluing characterization of $(n+1)$-cubes and single-vertex uniqueness -/

private lemma removeNth_faceEmbed_eq {m : ℕ} (p : Fin (m + 1)) (b : Fin 2) (x : Cube m) :
    p.removeNth (faceEmbed p b x) = x := funext fun k ↦ faceEmbed_apply_succAbove p b x k

private lemma insertNth_self_removeNth_eq {m : ℕ} (p : Fin (m + 1)) (v : Cube (m + 1)) :
    faceEmbed p (v p) (p.removeNth v) = v := by
  rw [faceEmbed_def]; exact p.insertNth_self_removeNth v

private lemma succAbove_ne_self {n : ℕ} (p : Fin (n + 1)) (k : Fin n) : p.succAbove k ≠ p :=
  Fin.succAbove_ne p k

/-- A map $c : \{0,1\}^{n+1} \to X$ belongs to $C^{n+1}(X)$ if and only if its lower and upper
$i$-th faces are $\thickapprox_i$-equivalent in `C`. -/
theorem mem_cubes_succ_iff_faceEquiv {X : Type*} (C : CubeStructure X) {n : ℕ} (i : Fin (n + 1))
    (c : Cube (n + 1) → X) :
    c ∈ C.cubes (n + 1) ↔ FaceEquiv C i (c ∘ faceEmbed i 0) (c ∘ faceEmbed i 1) := by
  rw [faceEquiv_def]
  refine ⟨fun hc ↦ ⟨c, hc, rfl, rfl⟩, fun ⟨d, hd, h0, h1⟩ ↦ ?_⟩
  have hcd : c = d := funext fun v ↦ by
    rw [← insertNth_self_removeNth_eq i v]
    rcases Fin.exists_fin_two.mp ⟨v i, rfl⟩ with hv0 | hv1
    · rw [hv0]; exact congrFun h0 (i.removeNth v)
    · rw [hv1]; exact congrFun h1 (i.removeNth v)
  rwa [hcd]

private lemma cubeReflectVec_bitFlip_self {n : ℕ} (w : Cube n) :
    cubeReflectVec (fun r ↦ bitFlip (w r)) w = cubeOne n :=
  funext fun r ↦ by rcases Fin.exists_fin_two.mp ⟨w r, rfl⟩ with hw | hw <;> simp [hw]

private lemma cubeReflectVec_bitFlip_cubeOne {n : ℕ} (w : Cube n) :
    cubeReflectVec (fun r ↦ bitFlip (w r)) (cubeOne n) = w := by
  have h := congrArg (cubeReflectVec (fun r ↦ bitFlip (w r))) (cubeReflectVec_bitFlip_self w)
  rw [cubeReflectVec_involutive _ w] at h; exact h.symm

/-- In a $k$-step groupspace, any two $(k+1)$-cubes in $C^{k+1}(X)$ that agree away from an
arbitrary single vertex $w \in \{0,1\}^{k+1}$ are equal everywhere. -/
theorem IsKStep.eq_of_eq_compl_singleton {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkS : IsKStep k C) (w : Cube (k + 1)) {c₁ c₂ : Cube (k + 1) → X}
    (hc₁ : c₁ ∈ C.cubes (k + 1)) (hc₂ : c₂ ∈ C.cubes (k + 1))
    (heq : ∀ v : Cube (k + 1), v ≠ w → c₁ v = c₂ v) : c₁ = c₂ := by
  let γ : Cube (k + 1) → Cube (k + 1) := cubeReflectVec (fun r ↦ bitFlip (w r))
  have hγ_inv : ∀ x, γ (γ x) = x := cubeReflectVec_involutive _
  have hγ : IsGroupspaceCubeMorphism γ := isGroupspaceCubeMorphism_cubeReflectVec _
  have hcomp : c₁ ∘ γ = c₂ ∘ γ := by
    refine hkS (hC.presheaf hγ hc₁) (hC.presheaf hγ hc₂) fun u ↦ heq (γ u.1) fun huw ↦ u.2 ?_
    have h1 := congrArg γ huw; rw [hγ_inv u.1] at h1
    exact h1.trans (cubeReflectVec_bitFlip_self w)
  exact funext fun v ↦ by simpa only [Function.comp_apply, hγ_inv v] using congrFun hcomp (γ v)

/-! ### Point cubes, punctured completions, and unique representatives -/

/-- The point cube $q_{w,x} : \{0,1\}^k \to X$ with basepoint $x_0$, taking value $x$ at $w$ and
$x_0$ at all vertices $v \ne w$. -/
def pointCube {X : Type*} (k : ℕ) (x₀ : X) (w : Cube k) (x : X) : Cube k → X :=
  Function.update (Function.const (Cube k) x₀) w x

/-- Unfolding formula for `pointCube`. -/
theorem pointCube_def {X : Type*} (k : ℕ) (x₀ : X) (w : Cube k) (x : X) :
    pointCube k x₀ w x = Function.update (Function.const (Cube k) x₀) w x := rfl

@[simp, grind =] theorem pointCube_apply_self {X : Type*} (k : ℕ) (x₀ : X) (w : Cube k) (x : X) :
    pointCube k x₀ w x w = x := by simp [pointCube_def]

@[simp, grind =] theorem pointCube_apply_of_ne {X : Type*} (k : ℕ) (x₀ : X) {w v : Cube k} (x : X)
    (hvw : v ≠ w) : pointCube k x₀ w x v = x₀ := by simp [pointCube_def, hvw]

/-- Conditional evaluation formula for `pointCube`. -/
theorem pointCube_apply {X : Type*} (k : ℕ) (x₀ : X) (w : Cube k) (x : X) (v : Cube k) :
    pointCube k x₀ w x v = if v = w then x else x₀ := by
  by_cases hvw : v = w
  · subst v; simp
  · simp [hvw]

@[simp, grind =] theorem pointCube_self_eq_const {X : Type*} (k : ℕ) (x₀ : X) (w : Cube k) :
    pointCube k x₀ w x₀ = Function.const (Cube k) x₀ :=
  funext fun v ↦ by by_cases hvw : v = w <;> simp [hvw]

/-- In a $k$-ergodic cube structure, every point cube $q_{w,x}$ belongs to $C^k(X)$. -/
theorem pointCube_mem_cubes {X : Type*} {C : CubeStructure X} {k : ℕ} (hkE : IsKErgodic k C)
    (x₀ : X) (w : Cube k) (x : X) : pointCube k x₀ w x ∈ C.cubes k :=
  (isKErgodic_iff_forall k C).mp hkE _

/-- Precomposing $q_{w,x}$ with coordinate reflection $r_j$ shifts its vertex to $r_j(w)$. -/
theorem pointCube_comp_cubeReflect {X : Type*} {k : ℕ} (x₀ : X) (w : Cube k) (x : X) (j : Fin k) :
    pointCube k x₀ w x ∘ cubeReflect j = pointCube k x₀ (cubeReflect j w) x := by
  funext v; simp only [Function.comp_apply]
  by_cases hvw : v = cubeReflect j w
  · subst v; simp
  · have hne : cubeReflect j v ≠ w := fun h ↦ hvw (by rw [← h, cubeReflect_cubeReflect])
    rw [pointCube_apply_of_ne k x₀ x hne, pointCube_apply_of_ne k x₀ x hvw]

/-- In a $k$-ergodic groupspace, every partial map $c : \{0,1\}^{k+1} \setminus \{w\} \to X$
defined away from an arbitrary vertex $w$ extends to a cube $c_2 \in C^{k+1}(X)$. -/
theorem exists_mem_cubes_extend_compl_singleton {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkE : IsKErgodic k C) (w : Cube (k + 1))
    (c : {v : Cube (k + 1) // v ≠ w} → X) :
    ∃ c₂ ∈ C.cubes (k + 1), ∀ v : {v : Cube (k + 1) // v ≠ w}, c₂ v.1 = c v := by
  let γ : Cube (k + 1) → Cube (k + 1) := cubeReflectVec (fun r ↦ bitFlip (w r))
  have hγ_inv : ∀ x, γ (γ x) = x := cubeReflectVec_involutive _
  have hγ_ne : ∀ u : CornerDomain (k + 1), γ u.1 ≠ w := fun u huw ↦ u.2 <| by
    have h1 := congrArg γ huw; rw [hγ_inv u.1] at h1
    exact h1.trans (cubeReflectVec_bitFlip_self w)
  let c' : CornerDomain (k + 1) → X := fun u ↦ c ⟨γ u.1, hγ_ne u⟩
  have hc' : IsCorner C (k + 1) c' :=
    (isCorner_succ C k c').mpr fun _ ↦ (isKErgodic_iff_forall k C).mp hkE _
  obtain ⟨d, hd, hd_ext⟩ := hC.completion (k + 1) c' hc'
  refine ⟨d ∘ γ, hC.presheaf (isGroupspaceCubeMorphism_cubeReflectVec _) hd, fun v ↦ ?_⟩
  have hv_ne : γ v.1 ≠ cubeOne (k + 1) := fun h1 ↦ v.2 <| by
    have hw := congrArg γ h1; rw [hγ_inv v.1] at hw
    exact hw.trans (cubeReflectVec_bitFlip_cubeOne w)
  exact (hd_ext ⟨γ v.1, hv_ne⟩).trans (congrArg c (Subtype.ext (hγ_inv v.1)))

/-- Total-function form of `exists_mem_cubes_extend_compl_singleton`. -/
theorem exists_mem_cubes_eq_compl_singleton {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkE : IsKErgodic k C) (w : Cube (k + 1)) (c : Cube (k + 1) → X) :
    ∃ c₂ ∈ C.cubes (k + 1), ∀ v : Cube (k + 1), v ≠ w → c₂ v = c v := by
  obtain ⟨c₂, hc₂, hext⟩ := exists_mem_cubes_extend_compl_singleton hC hkE w (fun v ↦ c v.1)
  exact ⟨c₂, hc₂, fun v hv ↦ hext ⟨v, hv⟩⟩

/-- In a $k$-ergodic groupspace, for any $c_1 : \{0,1\}^k \to X$, $w$, and $c : \{0,1\}^k \to X$,
there exists $c_2 \in C^k(X)$ with $c_1 \thickapprox_i c_2$ agreeing with $c$ away from $w$. -/
theorem exists_faceEquiv_eq_compl_singleton {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkE : IsKErgodic k C) (i : Fin (k + 1)) (c₁ : Cube k → X)
    (w : Cube k) (c : Cube k → X) :
    ∃ c₂ ∈ C.cubes k, FaceEquiv C i c₁ c₂ ∧ ∀ v : Cube k, v ≠ w → c₂ v = c v := by
  let w' : Cube (k + 1) := faceEmbed i 1 w
  let c₄ : Cube (k + 1) → X := fun v ↦ if v i = 0 then c₁ (i.removeNth v) else c (i.removeNth v)
  obtain ⟨c₅, hc₅, hc₅_eq⟩ := exists_mem_cubes_eq_compl_singleton hC hkE w' c₄
  have hf0 : c₁ = c₅ ∘ faceEmbed i 0 := funext fun u ↦ by
    have hne : faceEmbed i 0 u ≠ w' := fun h ↦ by have hi := congrFun h i; simp [w'] at hi
    symm; simpa [c₄, removeNth_faceEmbed_eq] using hc₅_eq (faceEmbed i 0 u) hne
  refine ⟨c₅ ∘ faceEmbed i 1, hC.presheaf (isGroupspaceCubeMorphism_faceEmbed i 1) hc₅,
    (faceEquiv_def C i _ _).mpr ⟨c₅, hc₅, hf0, rfl⟩, fun v hvw ↦ ?_⟩
  have hne : faceEmbed i 1 v ≠ w' := fun h ↦ hvw (injective_faceEmbed i 1 h)
  simpa [c₄, removeNth_faceEmbed_eq] using hc₅_eq (faceEmbed i 1 v) hne

/-- For every class $A \in C^k(X) / \thickapprox_i$, vertex $w$, and $c : \{0,1\}^k \to X$ in a
$k$-ergodic groupspace, some representative $c_2 \in A$ agrees with $c$ away from $w$. -/
theorem exists_rep_eq_compl_singleton {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkE : IsKErgodic k C) (i : Fin (k + 1)) (A : FaceQuotient hC k i)
    (w : Cube k) (c : Cube k → X) :
    ∃ c₂ : C.cubes k, (Quotient.mk (faceEquivSetoid hC k i) c₂ : FaceQuotient hC k i) = A ∧
      ∀ v : Cube k, v ≠ w → c₂.1 v = c v := by
  obtain ⟨c₃, rfl⟩ := Quotient.exists_rep A
  obtain ⟨c₂, hc₂, heqv, heq⟩ := exists_faceEquiv_eq_compl_singleton hC hkE i c₃.1 w c
  exact ⟨⟨c₂, hc₂⟩, (faceQuotient_mk_eq_iff hC i ⟨c₂, hc₂⟩ c₃).mpr (hC.faceEquiv_symm heqv), heq⟩

/-- In a $k$-step, $k$-ergodic groupspace, $q_{w, x_1} \thickapprox_i q_{w, x_2}$ iff $x_1 = x_2$.
-/
theorem pointCube_faceEquiv_iff {X : Type*} {C : CubeStructure X} {k : ℕ} (hC : IsGroupspace C)
    (hkS : IsKStep k C) (hkE : IsKErgodic k C) (i : Fin (k + 1)) (x₀ : X) (w : Cube k) (x₁ x₂ : X) :
    FaceEquiv C i (pointCube k x₀ w x₁) (pointCube k x₀ w x₂) ↔ x₁ = x₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hC.faceEquiv_refl i (pointCube_mem_cubes hkE x₀ w x₁)⟩
  obtain ⟨d₁, hd₁, hd₁0, hd₁1⟩ :=
    (faceEquiv_def C i _ _).mp (hC.faceEquiv_refl i (pointCube_mem_cubes hkE x₀ w x₁))
  obtain ⟨d₂, hd₂, hd₂0, hd₂1⟩ := (faceEquiv_def C i _ _).mp h
  have hd_eq : d₁ = d₂ := by
    refine hkS.eq_of_eq_compl_singleton hC (faceEmbed i 1 w) hd₁ hd₂ fun v hvw ↦ ?_
    rw [← insertNth_self_removeNth_eq i v]
    rcases Fin.exists_fin_two.mp ⟨v i, rfl⟩ with hv0 | hv1
    · rw [hv0]; exact (congrFun hd₁0 (i.removeNth v)).symm.trans (congrFun hd₂0 (i.removeNth v))
    · rw [hv1]
      have huw : i.removeNth v ≠ w := fun hu ↦ hvw <| by
        rw [← hu, ← hv1, insertNth_self_removeNth_eq]
      exact ((congrFun hd₁1 (i.removeNth v)).symm.trans (pointCube_apply_of_ne k x₀ x₁ huw)).trans
        ((congrFun hd₂1 (i.removeNth v)).symm.trans (pointCube_apply_of_ne k x₀ x₂ huw)).symm
  have hw := congrFun hd_eq (faceEmbed i 1 w)
  exact ((congrFun hd₁1 w).symm.trans (pointCube_apply_self k x₀ w x₁)).symm.trans
    (hw.trans ((congrFun hd₂1 w).symm.trans (pointCube_apply_self k x₀ w x₂)))

/-- In a $k$-step, $k$-ergodic groupspace, every map $c : \{0,1\}^k \to X$ is
$\thickapprox_i$-equivalent to $q_{w,x}$ for a unique element $x \in X$. -/
theorem existsUnique_faceEquiv_pointCube {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkS : IsKStep k C) (hkE : IsKErgodic k C) (i : Fin (k + 1)) (x₀ : X)
    (w : Cube k) (c : Cube k → X) : ∃! x : X, FaceEquiv C i (pointCube k x₀ w x) c := by
  obtain ⟨c₂, _, heqv, heq⟩ :=
    exists_faceEquiv_eq_compl_singleton hC hkE i c w (Function.const (Cube k) x₀)
  have hc₂_eq : c₂ = pointCube k x₀ w (c₂ w) := funext fun v ↦ by
    by_cases hvw : v = w
    · subst v; simp
    · rw [heq v hvw, pointCube_apply_of_ne k x₀ _ hvw]; rfl
  rw [hc₂_eq] at heqv
  exact ⟨c₂ w, hC.faceEquiv_symm heqv, fun y hy ↦
    (pointCube_faceEquiv_iff hC hkS hkE i x₀ w y (c₂ w)).mp (hC.faceEquiv_trans hy heqv)⟩

/-- In a $k$-step, $k$-ergodic groupspace, every class $A \in C^k(X) / \thickapprox_i$ contains a
unique point cube $q_{w,x}$. -/
theorem existsUnique_pointCube_mem_class {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkS : IsKStep k C) (hkE : IsKErgodic k C) (i : Fin (k + 1)) (x₀ : X)
    (w : Cube k) (A : FaceQuotient hC k i) :
    ∃! x : X, (Quotient.mk (faceEquivSetoid hC k i)
      ⟨pointCube k x₀ w x, pointCube_mem_cubes hkE x₀ w x⟩ : FaceQuotient hC k i) = A := by
  obtain ⟨c, rfl⟩ := Quotient.exists_rep A
  simpa only [faceQuotient_mk_eq_iff] using existsUnique_faceEquiv_pointCube hC hkS hkE i x₀ w c.1

/-- The bijection $\psi_w : X \simeq C^k(X) / \thickapprox_i$ sending $x \in X$ to the
$\thickapprox_i$-equivalence class of $q_{w,x}$ with basepoint $x_0$. -/
noncomputable def pointCubeEquiv {X : Type*} {C : CubeStructure X} {k : ℕ} (hC : IsGroupspace C)
    (hkS : IsKStep k C) (hkE : IsKErgodic k C) (i : Fin (k + 1)) (x₀ : X) (w : Cube k) :
    X ≃ FaceQuotient hC k i :=
  Equiv.ofBijective
    (fun x ↦ Quotient.mk (faceEquivSetoid hC k i)
      ⟨pointCube k x₀ w x, pointCube_mem_cubes hkE x₀ w x⟩)
    ⟨fun x₁ x₂ h ↦ (pointCube_faceEquiv_iff hC hkS hkE i x₀ w x₁ x₂).mp
        ((faceQuotient_mk_eq_iff hC i _ _).mp h),
      fun A ↦ let ⟨x, hx, _⟩ := existsUnique_pointCube_mem_class hC hkS hkE i x₀ w A; ⟨x, hx⟩⟩

@[simp, grind =] theorem pointCubeEquiv_apply {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkS : IsKStep k C) (hkE : IsKErgodic k C) (i : Fin (k + 1)) (x₀ : X)
    (w : Cube k) (x : X) : pointCubeEquiv hC hkS hkE i x₀ w x =
      Quotient.mk (faceEquivSetoid hC k i)
        ⟨pointCube k x₀ w x, pointCube_mem_cubes hkE x₀ w x⟩ := rfl

/-- Evaluating `pointCubeEquiv` at $x_0$ gives the class of the constant $x_0$ cube. -/
theorem pointCubeEquiv_self {X : Type*} {C : CubeStructure X} {k : ℕ} (hC : IsGroupspace C)
    (hkS : IsKStep k C) (hkE : IsKErgodic k C) (i : Fin (k + 1)) (x₀ : X) (w : Cube k) :
    pointCubeEquiv hC hkS hkE i x₀ w x₀ =
      Quotient.mk (faceEquivSetoid hC k i) ⟨Function.const (Cube k) x₀, hC.const_mem_cubes k x₀⟩ :=
  congrArg (Quotient.mk (faceEquivSetoid hC k i)) (Subtype.ext (pointCube_self_eq_const k x₀ w))

/-- Characterization of the inverse bijection $\psi_w^{-1} : C^k(X) / \thickapprox_i \to X$. -/
theorem pointCubeEquiv_symm_eq_iff {X : Type*} {C : CubeStructure X} {k : ℕ} (hC : IsGroupspace C)
    (hkS : IsKStep k C) (hkE : IsKErgodic k C) (i : Fin (k + 1)) (x₀ : X) (w : Cube k)
    (A : FaceQuotient hC k i) (x : X) : (pointCubeEquiv hC hkS hkE i x₀ w).symm A = x ↔
      (Quotient.mk (faceEquivSetoid hC k i)
        ⟨pointCube k x₀ w x, pointCube_mem_cubes hkE x₀ w x⟩ : FaceQuotient hC k i) = A := by
  rw [Equiv.symm_apply_eq, pointCubeEquiv_apply]; exact eq_comm

/-- For every vertex $w \in \{0,1\}^k$, there is a unique bijection $\psi_w : X \to C^k(X) /
\thickapprox_i$ sending each $x \in X$ to the class containing $q_{w,x}$. -/
theorem existsUnique_bijective_pointCube_mem_class {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkS : IsKStep k C) (hkE : IsKErgodic k C) (i : Fin (k + 1)) (x₀ : X)
    (w : Cube k) : ∃! ψ : X → FaceQuotient hC k i, Function.Bijective ψ ∧ ∀ x : X,
      (Quotient.mk (faceEquivSetoid hC k i)
        ⟨pointCube k x₀ w x, pointCube_mem_cubes hkE x₀ w x⟩ : FaceQuotient hC k i) = ψ x :=
  ⟨pointCubeEquiv hC hkS hkE i x₀ w, ⟨(pointCubeEquiv hC hkS hkE i x₀ w).bijective, fun _ ↦ rfl⟩,
    fun _ ⟨_, hψ⟩ ↦ funext fun x ↦ (hψ x).symm⟩

/-! ### Total composability, reflection symmetry, and group structure on `FaceQuotient` -/

/-- In a $k$-ergodic groupspace, for every cube $c : \{0,1\}^k \to X$, coordinate $j \in [k]$, and
class $B \in C^k(X) / \thickapprox_i$, some representative $c_2 \in B$ is $j$-composable with $c$.
-/
theorem exists_rep_areComposable {X : Type*} {C : CubeStructure X} {k : ℕ} (hC : IsGroupspace C)
    (hkE : IsKErgodic k C) (i : Fin (k + 1)) (j : Fin k) (c : Cube k → X)
    (B : FaceQuotient hC k i) : ∃ c₂ : C.cubes k,
      (Quotient.mk (faceEquivSetoid hC k i) c₂ : FaceQuotient hC k i) = B ∧
        AreComposable j c c₂.1 := by
  obtain ⟨c₂, hB, heq⟩ :=
    exists_rep_eq_compl_singleton hC hkE i B (cubeOne k) (c ∘ cubeReflect j)
  refine ⟨c₂, hB, (areComposable_def j c c₂.1).mpr fun v ↦ ?_⟩
  have hne : Function.update v j 0 ≠ cubeOne k := fun h ↦ by have hj := congrFun h j; simp at hj
  rw [heq (Function.update v j 0) hne]
  exact (areComposable_def j c (c ∘ cubeReflect j)).mp (areComposable_cubeReflect j c) v

/-- In a $k$-ergodic groupspace, every pair of classes $A, B \in C^k(X) / \thickapprox_i$ is
$j$-composable for every coordinate $j \in [k]$. -/
theorem areClassComposable_all {X : Type*} {C : CubeStructure X} {k : ℕ} (hC : IsGroupspace C)
    (hkE : IsKErgodic k C) (i : Fin (k + 1)) (j : Fin k) (A B : FaceQuotient hC k i) :
    AreClassComposable hC i j A B := by
  obtain ⟨c₁, rfl⟩ := Quotient.exists_rep A
  obtain ⟨c₂, hB, hcomp⟩ := exists_rep_areComposable hC hkE i j c₁.1 B
  exact (areClassComposable_def hC i j _ B).mpr ⟨c₁, c₂, rfl, hB, hcomp⟩

/-- Totalized $j$-composition $A \boxplus_j B$ on $C^k(X) / \thickapprox_i$ for a $k$-ergodic
groupspace. -/
noncomputable def faceQuotientOp {X : Type*} {C : CubeStructure X} {k : ℕ} (hC : IsGroupspace C)
    (hkE : IsKErgodic k C) (i : Fin (k + 1)) (j : Fin k) (A B : FaceQuotient hC k i) :
    FaceQuotient hC k i :=
  classCompose hC j A B (areClassComposable_all hC hkE i j A B)

/-- Unfolding formula for `faceQuotientOp`. -/
theorem faceQuotientOp_def {X : Type*} {C : CubeStructure X} {k : ℕ} (hC : IsGroupspace C)
    (hkE : IsKErgodic k C) (i : Fin (k + 1)) (j : Fin k) (A B : FaceQuotient hC k i) :
    faceQuotientOp hC hkE i j A B =
      classCompose hC j A B (areClassComposable_all hC hkE i j A B) := rfl

/-- Evaluation of `faceQuotientOp` on any $j$-composable representatives $c_1 \in A$, $c_2 \in B$.
-/
theorem faceQuotientOp_eq_of_rep {X : Type*} {C : CubeStructure X} {k : ℕ} (hC : IsGroupspace C)
    (hkE : IsKErgodic k C) {i : Fin (k + 1)} (j : Fin k) {A B : FaceQuotient hC k i}
    {c₁ c₂ : C.cubes k} (hA : (Quotient.mk (faceEquivSetoid hC k i) c₁ : FaceQuotient hC k i) = A)
    (hB : (Quotient.mk (faceEquivSetoid hC k i) c₂ : FaceQuotient hC k i) = B)
    (hc₁₂ : AreComposable j c₁.1 c₂.1) : faceQuotientOp hC hkE i j A B =
      Quotient.mk (faceEquivSetoid hC k i)
        ⟨cubeCompose j c₁.1 c₂.1, hC.cubeCompose_mem_cubes j c₁.2 c₂.2 hc₁₂⟩ :=
  classCompose_eq_of_rep hC j (areClassComposable_all hC hkE i j A B) hA hB hc₁₂

/-- Evaluation of `faceQuotientOp` on quotient classes of $j$-composable cubes. -/
theorem faceQuotientOp_mk_eq {X : Type*} {C : CubeStructure X} {k : ℕ} (hC : IsGroupspace C)
    (hkE : IsKErgodic k C) (i : Fin (k + 1)) (j : Fin k) (c₁ c₂ : C.cubes k)
    (hc₁₂ : AreComposable j c₁.1 c₂.1) :
    faceQuotientOp hC hkE i j
        (Quotient.mk (faceEquivSetoid hC k i) c₁) (Quotient.mk (faceEquivSetoid hC k i) c₂) =
      Quotient.mk (faceEquivSetoid hC k i)
        ⟨cubeCompose j c₁.1 c₂.1, hC.cubeCompose_mem_cubes j c₁.2 c₂.2 hc₁₂⟩ :=
  faceQuotientOp_eq_of_rep hC hkE j rfl rfl hc₁₂

/-- Reflection symmetry lemma: in a $k$-ergodic groupspace, any cube $c : \{0,1\}^k \to X$
satisfying $c \circ r_j = c$ is $\thickapprox_i$-equivalent to the constant $x_0$ cube. -/
theorem faceEquiv_const_of_comp_cubeReflect_eq {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkE : IsKErgodic k C) (i : Fin (k + 1)) (j : Fin k)
    {c : Cube k → X} (hrefl : c ∘ cubeReflect j = c) (x₀ : X) :
    FaceEquiv C i c (Function.const (Cube k) x₀) := by
  let j' : Fin (k + 1) := i.succAbove j
  let c₂ : Cube (k + 1) → X := fun v ↦ if v i = 0 then x₀ else c (i.removeNth v)
  let c₃ : Cube k → X := c₂ ∘ faceEmbed j' 0
  have hc₃ : c₃ ∈ C.cubes k := (isKErgodic_iff_forall k C).mp hkE c₃
  have hcomp : c₃ ∘ Fin.removeNth j' = c₂ := funext fun v ↦ by
    let v' : Cube (k + 1) := faceEmbed j' 0 (j'.removeNth v)
    change c₂ v' = c₂ v
    have hv'_ne : ∀ r : Fin (k + 1), r ≠ j' → v' r = v r := fun r hr ↦ by
      obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hr
      exact faceEmbed_apply_succAbove j' 0 (j'.removeNth v) s
    have hvi : v' i = v i := hv'_ne i (succAbove_ne_self i j).symm
    by_cases h0 : v i = 0
    · simp [c₂, hvi, h0]
    · simp only [c₂, hvi, h0, ↓reduceIte]
      have hv'j' : v' j' = 0 := faceEmbed_apply_self j' 0 (j'.removeNth v)
      rcases Fin.exists_fin_two.mp ⟨i.removeNth v j, rfl⟩ with hgj0 | hgj1
      · congr 1; funext s
        by_cases hsj : s = j
        · subst s; exact hv'j'.trans hgj0.symm
        · exact hv'_ne (i.succAbove s) fun h ↦ hsj (Fin.succAbove_right_injective h)
      · have href : i.removeNth v' = cubeReflect j (i.removeNth v) := funext fun s ↦ by
          by_cases hsj : s = j
          · subst s; rw [cubeReflect_apply_self, hgj1, bitFlip_one]; exact hv'j'
          · rw [cubeReflect_apply_of_ne j _ hsj]
            exact hv'_ne (i.succAbove s) fun h ↦ hsj (Fin.succAbove_right_injective h)
        rw [href]; exact congrFun hrefl (i.removeNth v)
  have hc₂ : c₂ ∈ C.cubes (k + 1) :=
    hcomp ▸ hC.presheaf (isGroupspaceCubeMorphism_removeNth j') hc₃
  exact hC.faceEquiv_symm <| (faceEquiv_def C i _ _).mpr ⟨c₂, hc₂,
    funext fun u ↦ by simp [c₂], funext fun u ↦ by simp [c₂, removeNth_faceEmbed_eq]⟩

/-- For $k \ge 1$ in a $k$-ergodic groupspace, all constant $k$-cubes are mutually
$\thickapprox_i$-equivalent independently of their constant value. -/
theorem faceEquiv_const_const {X : Type*} {C : CubeStructure X} {k : ℕ} (hC : IsGroupspace C)
    (hkE : IsKErgodic k C) (hk : 1 ≤ k) (i : Fin (k + 1)) (x₁ x₂ : X) :
    FaceEquiv C i (Function.const (Cube k) x₁) (Function.const (Cube k) x₂) :=
  faceEquiv_const_of_comp_cubeReflect_eq hC hkE i ⟨0, hk⟩ rfl x₂

/-- The canonical identity class $E \in C^k(X) / \thickapprox_i$ of constant $k$-cubes. -/
noncomputable def faceQuotientZero {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    (k : ℕ) (i : Fin (k + 1)) : FaceQuotient hC k i :=
  Quotient.mk (faceEquivSetoid hC k i)
    ⟨Function.const (Cube k) (Classical.choice hC.nonempty), hC.const_mem_cubes k _⟩

/-- For $k \ge 1$ in a $k$-ergodic groupspace, any constant cube represents `faceQuotientZero`. -/
theorem faceQuotientZero_eq_const {X : Type*} {C : CubeStructure X} {k : ℕ} (hC : IsGroupspace C)
    (hkE : IsKErgodic k C) (hk : 1 ≤ k) (i : Fin (k + 1)) (x₀ : X) :
    faceQuotientZero hC k i =
      Quotient.mk (faceEquivSetoid hC k i) ⟨Function.const (Cube k) x₀, hC.const_mem_cubes k x₀⟩ :=
  (faceQuotient_mk_eq_iff hC i _ _).mpr (faceEquiv_const_const hC hkE hk i _ x₀)

private lemma faceQuotientZero_eq_const_of_fin {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkE : IsKErgodic k C) (i : Fin (k + 1)) (j : Fin k) (x₀ : X) :
    faceQuotientZero hC k i =
      Quotient.mk (faceEquivSetoid hC k i) ⟨Function.const (Cube k) x₀, hC.const_mem_cubes k x₀⟩ :=
  faceQuotientZero_eq_const hC hkE (Nat.succ_le_of_lt (Nat.zero_le j.val |>.trans_lt j.isLt)) i x₀

/-- For $k \ge 1$, `pointCubeEquiv` maps the basepoint $x_0$ to `faceQuotientZero hC k i`. -/
theorem pointCubeEquiv_apply_self_eq_zero {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkS : IsKStep k C) (hkE : IsKErgodic k C) (hk : 1 ≤ k)
    (i : Fin (k + 1)) (x₀ : X) (w : Cube k) :
    pointCubeEquiv hC hkS hkE i x₀ w x₀ = faceQuotientZero hC k i :=
  (pointCubeEquiv_self hC hkS hkE i x₀ w).trans (faceQuotientZero_eq_const hC hkE hk i x₀).symm

/-- For $k \ge 1$, `(pointCubeEquiv ...).symm` maps `faceQuotientZero hC k i` to $x_0$. -/
@[simp] theorem pointCubeEquiv_symm_zero {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkS : IsKStep k C) (hkE : IsKErgodic k C) (hk : 1 ≤ k)
    (i : Fin (k + 1)) (x₀ : X) (w : Cube k) :
    (pointCubeEquiv hC hkS hkE i x₀ w).symm (faceQuotientZero hC k i) = x₀ := by
  rw [← pointCubeEquiv_apply_self_eq_zero hC hkS hkE hk i x₀ w, Equiv.symm_apply_apply]

/-- Face equivalence $\thickapprox_i$ is preserved under precomposition with $r_j$. -/
theorem FaceEquiv.comp_cubeReflect {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {n : ℕ} {i : Fin (n + 1)} (j : Fin n) {c₁ c₂ : Cube n → X} (h : FaceEquiv C i c₁ c₂) :
    FaceEquiv C i (c₁ ∘ cubeReflect j) (c₂ ∘ cubeReflect j) := by
  obtain ⟨d, hd, hc₁, hc₂⟩ := (faceEquiv_def C i c₁ c₂).mp h
  let j' : Fin (n + 1) := i.succAbove j
  have hcomm : ∀ (b : Fin 2) (x : Cube n),
      cubeReflect j' (faceEmbed i b x) = faceEmbed i b (cubeReflect j x) := fun b x ↦ by
    funext r
    by_cases hri : r = i
    · subst r
      rw [cubeReflect_apply_of_ne j' _ (succAbove_ne_self i j).symm, faceEmbed_apply_self,
        faceEmbed_apply_self]
    · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hri
      by_cases hsj : s = j
      · subst s; simp [j']
      · have hne : i.succAbove s ≠ j' := fun h ↦ hsj (Fin.succAbove_right_injective h)
        rw [cubeReflect_apply_of_ne j' _ hne, faceEmbed_apply_succAbove, faceEmbed_apply_succAbove,
          cubeReflect_apply_of_ne j _ hsj]
  exact (faceEquiv_def C i _ _).mpr
    ⟨d ∘ cubeReflect j', hC.presheaf (isGroupspaceCubeMorphism_cubeReflect j') hd,
      funext fun x ↦ (congrFun hc₁ (cubeReflect j x)).trans (congrArg d (hcomm 0 x).symm),
      funext fun x ↦ (congrFun hc₂ (cubeReflect j x)).trans (congrArg d (hcomm 1 x).symm)⟩

/-- The reflection involution $\llbracket c \rrbracket \mapsto \llbracket c \circ r_j \rrbracket$
on $C^k(X) / \thickapprox_i$. -/
def faceQuotientReflect {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C) {k : ℕ}
    (i : Fin (k + 1)) (j : Fin k) : FaceQuotient hC k i → FaceQuotient hC k i :=
  Quotient.map
    (fun c : C.cubes k ↦ ⟨c.1 ∘ cubeReflect j,
      hC.presheaf (isGroupspaceCubeMorphism_cubeReflect j) c.2⟩)
    fun _ _ h ↦ h.comp_cubeReflect hC j

@[simp, grind =] theorem faceQuotientReflect_mk {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (i : Fin (k + 1)) (j : Fin k) (c : C.cubes k) :
    faceQuotientReflect hC i j (Quotient.mk (faceEquivSetoid hC k i) c) =
      Quotient.mk (faceEquivSetoid hC k i)
        ⟨c.1 ∘ cubeReflect j, hC.presheaf (isGroupspaceCubeMorphism_cubeReflect j) c.2⟩ := rfl

@[simp] theorem faceQuotientReflect_faceQuotientReflect {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (i : Fin (k + 1)) (j : Fin k) (A : FaceQuotient hC k i) :
    faceQuotientReflect hC i j (faceQuotientReflect hC i j A) = A := by
  obtain ⟨c, rfl⟩ := Quotient.exists_rep A
  exact congrArg (Quotient.mk (faceEquivSetoid hC k i)) (Subtype.ext (funext fun _ ↦ by simp))

/-- For every $c : \{0,1\}^k \to X$ and $j \in [k]$ in a $k$-ergodic groupspace,
$c \boxplus_j (c \circ r_j)$ is $\thickapprox_i$-equivalent to the constant $x_0$ cube. -/
theorem faceEquiv_cubeCompose_cubeReflect_const {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkE : IsKErgodic k C) (i : Fin (k + 1)) (j : Fin k)
    (c : Cube k → X) (x₀ : X) :
    FaceEquiv C i (cubeCompose j c (c ∘ cubeReflect j)) (Function.const (Cube k) x₀) :=
  faceEquiv_const_of_comp_cubeReflect_eq hC hkE i j
    (cubeCompose_cubeReflect_comp_cubeReflect j c) x₀

/-- Right inverse law $A \boxplus_j (-_j A) = E$ on $C^k(X) / \thickapprox_i$. -/
@[simp] theorem faceQuotientOp_reflect_right {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkE : IsKErgodic k C) (i : Fin (k + 1)) (j : Fin k)
    (A : FaceQuotient hC k i) :
    faceQuotientOp hC hkE i j A (faceQuotientReflect hC i j A) = faceQuotientZero hC k i := by
  obtain ⟨c, rfl⟩ := Quotient.exists_rep A
  let x₀ : X := Classical.choice hC.nonempty
  rw [faceQuotientReflect_mk, faceQuotientOp_mk_eq hC hkE i j c _ (areComposable_cubeReflect j c.1),
    faceQuotientZero_eq_const_of_fin hC hkE i j x₀]
  exact (faceQuotient_mk_eq_iff hC i _ _).mpr
    (faceEquiv_cubeCompose_cubeReflect_const hC hkE i j c.1 x₀)

/-- Left inverse law $(-_j A) \boxplus_j A = E$ on $C^k(X) / \thickapprox_i$. -/
@[simp] theorem faceQuotientOp_reflect_left {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkE : IsKErgodic k C) (i : Fin (k + 1)) (j : Fin k)
    (A : FaceQuotient hC k i) :
    faceQuotientOp hC hkE i j (faceQuotientReflect hC i j A) A = faceQuotientZero hC k i := by
  have h := faceQuotientOp_reflect_right hC hkE i j (faceQuotientReflect hC i j A)
  rwa [faceQuotientReflect_faceQuotientReflect] at h

/-- Right identity law $A \boxplus_j E = A$ on $C^k(X) / \thickapprox_i$. -/
@[simp] theorem faceQuotientOp_zero_right {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkE : IsKErgodic k C) (i : Fin (k + 1)) (j : Fin k)
    (A : FaceQuotient hC k i) :
    faceQuotientOp hC hkE i j A (faceQuotientZero hC k i) = A := by
  obtain ⟨c, rfl⟩ := Quotient.exists_rep A
  let x₀ : X := Classical.choice hC.nonempty
  let c₂ : Cube k → X := fun v ↦ c.1 (Function.update v j 1)
  have hc₂ : c₂ ∈ C.cubes k := (isKErgodic_iff_forall k C).mp hkE c₂
  have hrefl : c₂ ∘ cubeReflect j = c₂ := funext fun v ↦ congrArg c.1 <| funext fun s ↦ by
    by_cases hsj : s = j <;> simp [hsj]
  have hzero : (Quotient.mk (faceEquivSetoid hC k i) ⟨c₂, hc₂⟩ : FaceQuotient hC k i) =
      faceQuotientZero hC k i :=
    ((faceQuotient_mk_eq_iff hC i ⟨c₂, hc₂⟩ _).mpr
      (faceEquiv_const_of_comp_cubeReflect_eq hC hkE i j hrefl x₀)).trans
      (faceQuotientZero_eq_const_of_fin hC hkE i j x₀).symm
  have hcomp : AreComposable j c.1 c₂ := (areComposable_def j c.1 c₂).mpr fun v ↦ by simp [c₂]
  have hcompose : cubeCompose j c.1 c₂ = c.1 := funext fun v ↦ by
    rcases Fin.exists_fin_two.mp ⟨v j, rfl⟩ with hv0 | hv1
    · simp [hv0]
    · have hupd : Function.update v j 1 = v := funext fun s ↦ by
        by_cases hsj : s = j
        · subst s; simp [hv1]
        · simp [hsj]
      simp [hv1, c₂, hupd]
  rw [faceQuotientOp_eq_of_rep hC hkE j rfl hzero hcomp]
  exact congrArg (Quotient.mk (faceEquivSetoid hC k i)) (Subtype.ext hcompose)

/-- Left identity law $E \boxplus_j A = A$ on $C^k(X) / \thickapprox_i$. -/
@[simp] theorem faceQuotientOp_zero_left {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkE : IsKErgodic k C) (i : Fin (k + 1)) (j : Fin k)
    (A : FaceQuotient hC k i) :
    faceQuotientOp hC hkE i j (faceQuotientZero hC k i) A = A := by
  obtain ⟨c, rfl⟩ := Quotient.exists_rep A
  let x₀ : X := Classical.choice hC.nonempty
  let c₁ : Cube k → X := fun v ↦ c.1 (Function.update v j 0)
  have hc₁ : c₁ ∈ C.cubes k := (isKErgodic_iff_forall k C).mp hkE c₁
  have hrefl : c₁ ∘ cubeReflect j = c₁ := funext fun v ↦ congrArg c.1 <| funext fun s ↦ by
    by_cases hsj : s = j <;> simp [hsj]
  have hzero : (Quotient.mk (faceEquivSetoid hC k i) ⟨c₁, hc₁⟩ : FaceQuotient hC k i) =
      faceQuotientZero hC k i :=
    ((faceQuotient_mk_eq_iff hC i ⟨c₁, hc₁⟩ _).mpr
      (faceEquiv_const_of_comp_cubeReflect_eq hC hkE i j hrefl x₀)).trans
      (faceQuotientZero_eq_const_of_fin hC hkE i j x₀).symm
  have hcomp : AreComposable j c₁ c.1 := (areComposable_def j c₁ c.1).mpr fun v ↦ by simp [c₁]
  have hcompose : cubeCompose j c₁ c.1 = c.1 := funext fun v ↦ by
    rcases Fin.exists_fin_two.mp ⟨v j, rfl⟩ with hv0 | hv1
    · have hupd : Function.update v j 0 = v := funext fun s ↦ by
        by_cases hsj : s = j
        · subst s; simp [hv0]
        · simp [hsj]
      simp [hv0, c₁, hupd]
    · simp [hv1]
  rw [faceQuotientOp_eq_of_rep hC hkE j hzero rfl hcomp]
  exact congrArg (Quotient.mk (faceEquivSetoid hC k i)) (Subtype.ext hcompose)

/-- Associativity of $A \boxplus_j B$ on $C^k(X) / \thickapprox_i$ in a $k$-ergodic groupspace. -/
theorem faceQuotientOp_assoc {X : Type*} {C : CubeStructure X} {k : ℕ} (hC : IsGroupspace C)
    (hkE : IsKErgodic k C) (i : Fin (k + 1)) (j : Fin k) (A B D : FaceQuotient hC k i) :
    faceQuotientOp hC hkE i j (faceQuotientOp hC hkE i j A B) D =
      faceQuotientOp hC hkE i j A (faceQuotientOp hC hkE i j B D) := by
  obtain ⟨c₁, hA⟩ := Quotient.exists_rep A
  obtain ⟨c₂, hB, h₁₂⟩ := exists_rep_areComposable hC hkE i j c₁.1 B
  obtain ⟨c₃, hD, h₂₃⟩ := exists_rep_areComposable hC hkE i j c₂.1 D
  exact classCompose_assoc_of_rep hC j hA hB hD h₁₂ h₂₃
    (areClassComposable_all hC hkE i j A B) (areClassComposable_all hC hkE i j B D)
    (areClassComposable_all hC hkE i j (faceQuotientOp hC hkE i j A B) D)
    (areClassComposable_all hC hkE i j A (faceQuotientOp hC hkE i j B D))

/-- For each coordinate $j \in [k]$ in a $k$-ergodic groupspace, $(C^k(X) / \thickapprox_i,
\boxplus_j)$ is a group (written additively) with identity `faceQuotientZero hC k i` and inverse
`faceQuotientReflect hC i j`. -/
@[instance_reducible]
noncomputable def faceQuotientAddGroup {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkE : IsKErgodic k C) (i : Fin (k + 1)) (j : Fin k) :
    AddGroup (FaceQuotient hC k i) :=
  let _instAdd : Add (FaceQuotient hC k i) := ⟨faceQuotientOp hC hkE i j⟩
  let _instZero : Zero (FaceQuotient hC k i) := ⟨faceQuotientZero hC k i⟩
  let _instNeg : Neg (FaceQuotient hC k i) := ⟨faceQuotientReflect hC i j⟩
  { add := faceQuotientOp hC hkE i j
    zero := faceQuotientZero hC k i
    neg := faceQuotientReflect hC i j
    nsmul := nsmulRec
    zsmul := zsmulRec
    add_assoc := by exact faceQuotientOp_assoc hC hkE i j
    zero_add := by exact faceQuotientOp_zero_left hC hkE i j
    add_zero := by exact faceQuotientOp_zero_right hC hkE i j
    neg_add_cancel := by exact faceQuotientOp_reflect_left hC hkE i j }

/-! ### Interchange law, Eckmann–Hilton, and canonical abelian group structures -/

/-- Pointwise interchange identity for `cubeCompose` along any two coordinates $j, l \in [n]$. -/
theorem cubeCompose_interchange {X : Type*} {n : ℕ} (j l : Fin n)
    (c₀₀ c₁₀ c₀₁ c₁₁ : Cube n → X) :
    cubeCompose l (cubeCompose j c₀₀ c₁₀) (cubeCompose j c₀₁ c₁₁) =
      cubeCompose j (cubeCompose l c₀₀ c₀₁) (cubeCompose l c₁₀ c₁₁) :=
  funext fun u ↦ by by_cases hj : u j = 0 <;> by_cases hl : u l = 0 <;> simp [hj, hl]

/-- Two-dimensional interchange law on $C^k(X) / \thickapprox_i$ in a $k$-step, $k$-ergodic
groupspace: for distinct coordinates $j \ne l$ in $[k]$,
$(A_{0,0} \boxplus_j A_{1,0}) \boxplus_l (A_{0,1} \boxplus_j A_{1,1}) =
(A_{0,0} \boxplus_l A_{0,1}) \boxplus_j (A_{1,0} \boxplus_l A_{1,1})$. -/
theorem faceQuotientOp_interchange {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkS : IsKStep k C) (hkE : IsKErgodic k C) (i : Fin (k + 1))
    {j l : Fin k} (hjl : j ≠ l) (A₀₀ A₁₀ A₀₁ A₁₁ : FaceQuotient hC k i) :
    faceQuotientOp hC hkE i l
      (faceQuotientOp hC hkE i j A₀₀ A₁₀) (faceQuotientOp hC hkE i j A₀₁ A₁₁) =
    faceQuotientOp hC hkE i j
      (faceQuotientOp hC hkE i l A₀₀ A₀₁) (faceQuotientOp hC hkE i l A₁₀ A₁₁) := by
  obtain ⟨x₀⟩ := hC.nonempty
  let vtx : Fin 2 → Fin 2 → Cube k :=
    fun a b ↦ Function.update (Function.update (cubeZero k) l b) j a
  have hvtx_j : ∀ a b : Fin 2, vtx a b j = a := fun a b ↦ by simp [vtx]
  have hvtx_l : ∀ a b : Fin 2, vtx a b l = b := fun a b ↦ by simp [vtx, hjl.symm]
  let rep : Fin 2 → Fin 2 → FaceQuotient hC k i → C.cubes k := fun a b A ↦
    ⟨pointCube k x₀ (vtx a b) ((pointCubeEquiv hC hkS hkE i x₀ (vtx a b)).symm A),
      pointCube_mem_cubes hkE x₀ (vtx a b) _⟩
  have hrep_mk : ∀ a b : Fin 2, ∀ A : FaceQuotient hC k i,
      (Quotient.mk (faceEquivSetoid hC k i) (rep a b A) : FaceQuotient hC k i) = A :=
    fun a b A ↦ (pointCubeEquiv hC hkS hkE i x₀ (vtx a b)).apply_symm_apply A
  have hrep_j : ∀ (a b d : Fin 2) (A : FaceQuotient hC k i) (u : Cube k),
      a ≠ d → (rep a b A).1 (Function.update u j d) = x₀ := fun a b d A u had ↦
    pointCube_apply_of_ne k x₀ _ fun h ↦ had (by simpa [hvtx_j] using (congrFun h j).symm)
  have hrep_l : ∀ (a b d : Fin 2) (A : FaceQuotient hC k i) (u : Cube k),
      b ≠ d → (rep a b A).1 (Function.update u l d) = x₀ := fun a b d A u hbd ↦
    pointCube_apply_of_ne k x₀ _ fun h ↦ hbd (by simpa [hvtx_l] using (congrFun h l).symm)
  have hcj0 : AreComposable j (rep 0 0 A₀₀).1 (rep 1 0 A₁₀).1 := (areComposable_def j _ _).mpr
    fun u ↦ (hrep_j 0 0 1 A₀₀ u (by decide)).trans (hrep_j 1 0 0 A₁₀ u (by decide)).symm
  have hcj1 : AreComposable j (rep 0 1 A₀₁).1 (rep 1 1 A₁₁).1 := (areComposable_def j _ _).mpr
    fun u ↦ (hrep_j 0 1 1 A₀₁ u (by decide)).trans (hrep_j 1 1 0 A₁₁ u (by decide)).symm
  have hcl0 : AreComposable l (rep 0 0 A₀₀).1 (rep 0 1 A₀₁).1 := (areComposable_def l _ _).mpr
    fun u ↦ (hrep_l 0 0 1 A₀₀ u (by decide)).trans (hrep_l 0 1 0 A₀₁ u (by decide)).symm
  have hcl1 : AreComposable l (rep 1 0 A₁₀).1 (rep 1 1 A₁₁).1 := (areComposable_def l _ _).mpr
    fun u ↦ (hrep_l 1 0 1 A₁₀ u (by decide)).trans (hrep_l 1 1 0 A₁₁ u (by decide)).symm
  have hclj : AreComposable l (cubeCompose j (rep 0 0 A₀₀).1 (rep 1 0 A₁₀).1)
      (cubeCompose j (rep 0 1 A₀₁).1 (rep 1 1 A₁₁).1) := (areComposable_def l _ _).mpr fun u ↦ by
    have hlhs : cubeCompose j (rep 0 0 A₀₀).1 (rep 1 0 A₁₀).1 (Function.update u l 1) = x₀ := by
      simp only [cubeCompose_apply]
      split_ifs <;> [exact hrep_l 0 0 1 A₀₀ u (by decide); exact hrep_l 1 0 1 A₁₀ u (by decide)]
    have hrhs : cubeCompose j (rep 0 1 A₀₁).1 (rep 1 1 A₁₁).1 (Function.update u l 0) = x₀ := by
      simp only [cubeCompose_apply]
      split_ifs <;> [exact hrep_l 0 1 0 A₀₁ u (by decide); exact hrep_l 1 1 0 A₁₁ u (by decide)]
    exact hlhs.trans hrhs.symm
  have hcjl : AreComposable j (cubeCompose l (rep 0 0 A₀₀).1 (rep 0 1 A₀₁).1)
      (cubeCompose l (rep 1 0 A₁₀).1 (rep 1 1 A₁₁).1) := (areComposable_def j _ _).mpr fun u ↦ by
    have hlhs : cubeCompose l (rep 0 0 A₀₀).1 (rep 0 1 A₀₁).1 (Function.update u j 1) = x₀ := by
      simp only [cubeCompose_apply]
      split_ifs <;> [exact hrep_j 0 0 1 A₀₀ u (by decide); exact hrep_j 0 1 1 A₀₁ u (by decide)]
    have hrhs : cubeCompose l (rep 1 0 A₁₀).1 (rep 1 1 A₁₁).1 (Function.update u j 0) = x₀ := by
      simp only [cubeCompose_apply]
      split_ifs <;> [exact hrep_j 1 0 0 A₁₀ u (by decide); exact hrep_j 1 1 0 A₁₁ u (by decide)]
    exact hlhs.trans hrhs.symm
  have hj0 := faceQuotientOp_eq_of_rep hC hkE j (hrep_mk 0 0 A₀₀) (hrep_mk 1 0 A₁₀) hcj0
  have hj1 := faceQuotientOp_eq_of_rep hC hkE j (hrep_mk 0 1 A₀₁) (hrep_mk 1 1 A₁₁) hcj1
  have hl0 := faceQuotientOp_eq_of_rep hC hkE l (hrep_mk 0 0 A₀₀) (hrep_mk 0 1 A₀₁) hcl0
  have hl1 := faceQuotientOp_eq_of_rep hC hkE l (hrep_mk 1 0 A₁₀) (hrep_mk 1 1 A₁₁) hcl1
  rw [faceQuotientOp_eq_of_rep hC hkE l hj0.symm hj1.symm hclj,
    faceQuotientOp_eq_of_rep hC hkE j hl0.symm hl1.symm hcjl]
  exact congrArg (Quotient.mk (faceEquivSetoid hC k i))
    (Subtype.ext (cubeCompose_interchange j l _ _ _ _))

/-- Eckmann–Hilton theorem: if two unital binary operations $\mathrm{op}_1, \mathrm{op}_2$ on `Y`
satisfy $(a \,\mathrm{op}_1\, b) \,\mathrm{op}_2\, (c \,\mathrm{op}_1\, d) =
(a \,\mathrm{op}_2\, c) \,\mathrm{op}_1\, (b \,\mathrm{op}_2\, d)$, then their units coincide,
$\mathrm{op}_1 = \mathrm{op}_2$, and the common operation is commutative and associative. -/
theorem eckmann_hilton_eq_and_comm_and_assoc {Y : Type*} {op₁ op₂ : Y → Y → Y} {e₁ e₂ : Y}
    (h₁ : EckmannHilton.IsUnital op₁ e₁) (h₂ : EckmannHilton.IsUnital op₂ e₂)
    (hinterchange : ∀ a b c d : Y, op₂ (op₁ a b) (op₁ c d) = op₁ (op₂ a c) (op₂ b d)) :
    e₁ = e₂ ∧ op₁ = op₂ ∧ (∀ a b : Y, op₁ a b = op₁ b a) ∧
      (∀ a b c : Y, op₁ (op₁ a b) c = op₁ a (op₁ b c)) :=
  ⟨(EckmannHilton.one h₂ h₁ hinterchange).symm, (EckmannHilton.mul h₂ h₁ hinterchange).symm,
    (EckmannHilton.mul_comm h₂ h₁ hinterchange).comm,
    (EckmannHilton.mul_assoc h₂ h₁ hinterchange).assoc⟩

private lemma isUnital_faceQuotientOp {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkE : IsKErgodic k C) (i : Fin (k + 1)) (j : Fin k) :
    EckmannHilton.IsUnital (faceQuotientOp hC hkE i j) (faceQuotientZero hC k i) :=
  ⟨{ left_id := faceQuotientOp_zero_left hC hkE i j
     right_id := faceQuotientOp_zero_right hC hkE i j }⟩

/-- In a $k$-step, $k$-ergodic groupspace, all operations $\boxplus_j$ on $C^k(X) / \thickapprox_i$
coincide. -/
theorem faceQuotientOp_eq {X : Type*} {C : CubeStructure X} {k : ℕ} (hC : IsGroupspace C)
    (hkS : IsKStep k C) (hkE : IsKErgodic k C) (i : Fin (k + 1)) (j l : Fin k) :
    faceQuotientOp hC hkE i j = faceQuotientOp hC hkE i l := by
  by_cases hjl : j = l
  · subst hjl; rfl
  · exact (eckmann_hilton_eq_and_comm_and_assoc
      (isUnital_faceQuotientOp hC hkE i j) (isUnital_faceQuotientOp hC hkE i l)
      (faceQuotientOp_interchange hC hkS hkE i hjl)).2.1

/-- In a $k$-step, $k$-ergodic groupspace, the reflection maps on $C^k(X) / \thickapprox_i$
coincide for all $j \in [k]$. -/
theorem faceQuotientReflect_eq {X : Type*} {C : CubeStructure X} {k : ℕ} (hC : IsGroupspace C)
    (hkS : IsKStep k C) (hkE : IsKErgodic k C) (i : Fin (k + 1)) (j l : Fin k) :
    faceQuotientReflect hC i j = faceQuotientReflect hC i l := by
  funext A
  let _instJ := faceQuotientAddGroup hC hkE i j
  have hcancel : faceQuotientReflect hC i l A + A = 0 := by
    change faceQuotientOp hC hkE i j (faceQuotientReflect hC i l A) A = faceQuotientZero hC k i
    rw [faceQuotientOp_eq hC hkS hkE i j l]; exact faceQuotientOp_reflect_left hC hkE i l A
  exact (eq_neg_of_add_eq_zero_left hcancel).symm

/-- For $k \ge 2$ in a $k$-step, $k$-ergodic groupspace, every $\boxplus_j$ is commutative. -/
theorem faceQuotientOp_comm {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkS : IsKStep k C) (hkE : IsKErgodic k C) (hk : 2 ≤ k)
    (i : Fin (k + 1)) (j : Fin k) (A B : FaceQuotient hC k i) :
    faceQuotientOp hC hkE i j A B = faceQuotientOp hC hkE i j B A := by
  by_cases hj0 : j.val = 0
  · have hjl : j ≠ (⟨1, by omega⟩ : Fin k) := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; omega
    exact (eckmann_hilton_eq_and_comm_and_assoc
      (isUnital_faceQuotientOp hC hkE i j) (isUnital_faceQuotientOp hC hkE i ⟨1, by omega⟩)
      (faceQuotientOp_interchange hC hkS hkE i hjl)).2.2.1 A B
  · have hjl : j ≠ (⟨0, by omega⟩ : Fin k) := fun h ↦ hj0 (congrArg Fin.val h)
    exact (eckmann_hilton_eq_and_comm_and_assoc
      (isUnital_faceQuotientOp hC hkE i j) (isUnital_faceQuotientOp hC hkE i ⟨0, by omega⟩)
      (faceQuotientOp_interchange hC hkS hkE i hjl)).2.2.1 A B

/-- Canonical basepoint-independent additive commutative group structure on
$C^k(X) / \thickapprox_i$ for a $k$-step, $k$-ergodic groupspace with $k \ge 2$. -/
@[instance_reducible]
noncomputable def faceQuotientAddCommGroup {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkS : IsKStep k C) (hkE : IsKErgodic k C) (hk : 2 ≤ k)
    (i : Fin (k + 1)) : AddCommGroup (FaceQuotient hC k i) :=
  { faceQuotientAddGroup hC hkE i ⟨0, by omega⟩ with
    add_comm := by exact faceQuotientOp_comm hC hkS hkE hk i ⟨0, by omega⟩ }

/-- In `faceQuotientAddCommGroup`, addition equals `faceQuotientOp hC hkE i j` for every $j$. -/
theorem faceQuotientAddCommGroup_add_eq {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkS : IsKStep k C) (hkE : IsKErgodic k C) (hk : 2 ≤ k)
    (i : Fin (k + 1)) (j : Fin k) (A B : FaceQuotient hC k i) :
    (faceQuotientAddCommGroup hC hkS hkE hk i).add A B = faceQuotientOp hC hkE i j A B := by
  change faceQuotientOp hC hkE i ⟨0, by omega⟩ A B = faceQuotientOp hC hkE i j A B
  rw [faceQuotientOp_eq hC hkS hkE i ⟨0, by omega⟩ j]

/-- In `faceQuotientAddCommGroup`, zero is `faceQuotientZero hC k i`. -/
theorem faceQuotientAddCommGroup_zero_eq {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkS : IsKStep k C) (hkE : IsKErgodic k C) (hk : 2 ≤ k)
    (i : Fin (k + 1)) :
    (faceQuotientAddCommGroup hC hkS hkE hk i).zero = faceQuotientZero hC k i := rfl

/-- In `faceQuotientAddCommGroup`, zero is represented by `Function.const (Cube k) x₀`. -/
theorem faceQuotientAddCommGroup_zero_eq_const {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkS : IsKStep k C) (hkE : IsKErgodic k C) (hk : 2 ≤ k)
    (i : Fin (k + 1)) (x₀ : X) : (faceQuotientAddCommGroup hC hkS hkE hk i).zero =
      Quotient.mk (faceEquivSetoid hC k i) ⟨Function.const (Cube k) x₀, hC.const_mem_cubes k x₀⟩ :=
  faceQuotientZero_eq_const hC hkE (by omega) i x₀

/-- In `faceQuotientAddCommGroup`, negation equals `faceQuotientReflect hC i j` for every $j$. -/
theorem faceQuotientAddCommGroup_neg_eq {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkS : IsKStep k C) (hkE : IsKErgodic k C) (hk : 2 ≤ k)
    (i : Fin (k + 1)) (j : Fin k) (A : FaceQuotient hC k i) :
    (faceQuotientAddCommGroup hC hkS hkE hk i).neg A = faceQuotientReflect hC i j A := by
  change faceQuotientReflect hC i ⟨0, by omega⟩ A = faceQuotientReflect hC i j A
  rw [faceQuotientReflect_eq hC hkS hkE i ⟨0, by omega⟩ j]

/-- The additive commutative group structure on $X$ induced from `faceQuotientAddCommGroup` along
$\psi_{0^k} : X \simeq C^k(X) / \thickapprox_i$ with zero element $x_0 \in X$. -/
@[instance_reducible]
noncomputable def addCommGroupOfKErgodic {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkS : IsKStep k C) (hkE : IsKErgodic k C) (hk : 2 ≤ k)
    (i : Fin (k + 1)) (x₀ : X) : AddCommGroup X :=
  let _instY := faceQuotientAddCommGroup hC hkS hkE hk i
  let ψ := pointCubeEquiv hC hkS hkE i x₀ (cubeZero k)
  let _instAdd : Add X := ⟨fun x₁ x₂ ↦ ψ.symm (ψ x₁ + ψ x₂)⟩
  let _instZero : Zero X := ⟨x₀⟩
  let _instNeg : Neg X := ⟨fun x ↦ ψ.symm (-ψ x)⟩
  { add := fun x₁ x₂ ↦ ψ.symm (ψ x₁ + ψ x₂)
    zero := x₀
    neg := fun x ↦ ψ.symm (-ψ x)
    nsmul := nsmulRec
    zsmul := zsmulRec
    add_assoc := by
      intro a b c
      change ψ.symm (ψ (ψ.symm (ψ a + ψ b)) + ψ c) = ψ.symm (ψ a + ψ (ψ.symm (ψ b + ψ c)))
      rw [ψ.apply_symm_apply, ψ.apply_symm_apply, add_assoc]
    zero_add := by
      intro a; change ψ.symm (ψ x₀ + ψ a) = a
      have h0 : ψ x₀ = 0 :=
        pointCubeEquiv_apply_self_eq_zero hC hkS hkE (by omega) i x₀ (cubeZero k)
      rw [h0, zero_add, ψ.symm_apply_apply]
    add_zero := by
      intro a; change ψ.symm (ψ a + ψ x₀) = a
      have h0 : ψ x₀ = 0 :=
        pointCubeEquiv_apply_self_eq_zero hC hkS hkE (by omega) i x₀ (cubeZero k)
      rw [h0, add_zero, ψ.symm_apply_apply]
    neg_add_cancel := by
      intro a; change ψ.symm (ψ (ψ.symm (-ψ a)) + ψ a) = x₀
      rw [ψ.apply_symm_apply, neg_add_cancel]
      exact pointCubeEquiv_symm_zero hC hkS hkE (by omega) i x₀ (cubeZero k)
    add_comm := by intro a b; change ψ.symm (ψ a + ψ b) = ψ.symm (ψ b + ψ a); rw [add_comm] }

/-- The additive group isomorphism $\psi_{0^k} : (X, +) \simeq+ (C^k(X) / \thickapprox_i, \boxplus)$
upgrading `pointCubeEquiv hC hkS hkE i x₀ (cubeZero k)`. -/
noncomputable def pointCubeAddEquiv {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkS : IsKStep k C) (hkE : IsKErgodic k C) (hk : 2 ≤ k)
    (i : Fin (k + 1)) (x₀ : X) :
    let _instX := addCommGroupOfKErgodic hC hkS hkE hk i x₀
    let _instY := faceQuotientAddCommGroup hC hkS hkE hk i
    X ≃+ FaceQuotient hC k i :=
  let _instX := addCommGroupOfKErgodic hC hkS hkE hk i x₀
  let _instY := faceQuotientAddCommGroup hC hkS hkE hk i
  { toEquiv := pointCubeEquiv hC hkS hkE i x₀ (cubeZero k)
    map_add' := by
      intro x₁ x₂; exact (pointCubeEquiv hC hkS hkE i x₀ (cubeZero k)).apply_symm_apply _ }

@[simp] theorem pointCubeAddEquiv_apply {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkS : IsKStep k C) (hkE : IsKErgodic k C) (hk : 2 ≤ k)
    (i : Fin (k + 1)) (x₀ x : X) :
    pointCubeAddEquiv hC hkS hkE hk i x₀ x = pointCubeEquiv hC hkS hkE i x₀ (cubeZero k) x := rfl

theorem pointCubeAddEquiv_symm_apply {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkS : IsKStep k C) (hkE : IsKErgodic k C) (hk : 2 ≤ k)
    (i : Fin (k + 1)) (x₀ : X) (A : FaceQuotient hC k i) :
    let _instX := addCommGroupOfKErgodic hC hkS hkE hk i x₀
    let _instY := faceQuotientAddCommGroup hC hkS hkE hk i
    (pointCubeAddEquiv hC hkS hkE hk i x₀).symm A =
      (pointCubeEquiv hC hkS hkE i x₀ (cubeZero k)).symm A := rfl

/-! ### Vertex sign law, alternating cube sum formula, and main classification theorem -/

/-- Reflecting $w$ along any coordinate $j \in [k]$ negates $\psi_w(x)$ in
$C^k(X) / \thickapprox_i$. -/
theorem pointCubeEquiv_cubeReflect {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkS : IsKStep k C) (hkE : IsKErgodic k C) (hk : 2 ≤ k)
    (i : Fin (k + 1)) (x₀ : X) (w : Cube k) (j : Fin k) (x : X) :
    let _instY := faceQuotientAddCommGroup hC hkS hkE hk i
    pointCubeEquiv hC hkS hkE i x₀ (cubeReflect j w) x = -pointCubeEquiv hC hkS hkE i x₀ w x := by
  let instY := faceQuotientAddCommGroup hC hkS hkE hk i
  change Quotient.mk (faceEquivSetoid hC k i) ⟨pointCube k x₀ (cubeReflect j w) x, _⟩ =
    instY.neg (pointCubeEquiv hC hkS hkE i x₀ w x)
  rw [faceQuotientAddCommGroup_neg_eq hC hkS hkE hk i j, pointCubeEquiv_apply,
    faceQuotientReflect_mk]
  exact congrArg (Quotient.mk (faceEquivSetoid hC k i))
    (Subtype.ext (pointCube_comp_cubeReflect x₀ w x j).symm)

private lemma cubeSupport_cubeReflect_of_mem {k : ℕ} {w : Cube k} {j : Fin k}
    (hj : j ∈ cubeSupport w) : cubeSupport (cubeReflect j w) = (cubeSupport w).erase j := by
  ext s; simp only [mem_cubeSupport, Finset.mem_erase]
  by_cases hsj : s = j
  · subst s; simp [mem_cubeSupport.mp hj]
  · simp [hsj]

/-- Parity sign formula $\psi_w(x) = (-1)^{h(w)} \psi_{0^k}(x)$ in $C^k(X) / \thickapprox_i$. -/
theorem pointCubeEquiv_eq_zsmul {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkS : IsKStep k C) (hkE : IsKErgodic k C) (hk : 2 ≤ k)
    (i : Fin (k + 1)) (x₀ : X) (w : Cube k) (x : X) :
    let _instY := faceQuotientAddCommGroup hC hkS hkE hk i
    pointCubeEquiv hC hkS hkE i x₀ w x =
      (-1 : ℤ) ^ cubeHeight w • pointCubeEquiv hC hkS hkE i x₀ (cubeZero k) x := by
  let _instY := faceQuotientAddCommGroup hC hkS hkE hk i
  have h_ind : ∀ (m : ℕ) (u : Cube k), cubeHeight u = m →
      pointCubeEquiv hC hkS hkE i x₀ u x =
        (-1 : ℤ) ^ m • pointCubeEquiv hC hkS hkE i x₀ (cubeZero k) x := by
    intro m; induction m with
    | zero => intro u hu; rw [cubeHeight_eq_zero.mp hu, pow_zero, one_smul]
    | succ m ih =>
      intro u hu
      have hcard : #(cubeSupport u) = m + 1 := (cubeHeight_eq_card_cubeSupport u).symm.trans hu
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < #(cubeSupport u))
      let u' : Cube k := cubeReflect j u
      have hu'_ht : cubeHeight u' = m := by
        rw [cubeHeight_eq_card_cubeSupport, cubeSupport_cubeReflect_of_mem hj,
          Finset.card_erase_of_mem hj, hcard]; rfl
      have hu_eq : u = cubeReflect j u' := (cubeReflect_cubeReflect j u).symm
      rw [hu_eq, pointCubeEquiv_cubeReflect hC hkS hkE hk i x₀ u' j x, ih u' hu'_ht,
        pow_succ, mul_neg, mul_one, neg_zsmul]
  exact h_ind (cubeHeight w) w rfl

/-- Equivalent form of `pointCubeEquiv_eq_zsmul` in $(X, +)$:
$\psi_{0^k}^{-1}(\psi_w(x)) = (-1)^{h(w)} x$. -/
theorem pointCubeEquiv_symm_pointCubeEquiv {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkS : IsKStep k C) (hkE : IsKErgodic k C) (hk : 2 ≤ k)
    (i : Fin (k + 1)) (x₀ : X) (w : Cube k) (x : X) :
    let _instX := addCommGroupOfKErgodic hC hkS hkE hk i x₀
    (pointCubeEquiv hC hkS hkE i x₀ (cubeZero k)).symm (pointCubeEquiv hC hkS hkE i x₀ w x) =
      (-1 : ℤ) ^ cubeHeight w • x := by
  let _instX := addCommGroupOfKErgodic hC hkS hkE hk i x₀
  let _instY := faceQuotientAddCommGroup hC hkS hkE hk i
  let e := pointCubeAddEquiv hC hkS hkE hk i x₀
  change e.symm (pointCubeEquiv hC hkS hkE i x₀ w x) = (-1 : ℤ) ^ cubeHeight w • x
  rw [pointCubeEquiv_eq_zsmul hC hkS hkE hk i x₀ w x]
  change e.symm ((-1 : ℤ) ^ cubeHeight w • e x) = (-1 : ℤ) ^ cubeHeight w • x
  rw [map_zsmul, e.symm_apply_apply]

private def sliceCube {X : Type*} {k : ℕ} (c : Cube k → X) (x₀ : X) {r : ℕ} (hr : r ≤ k)
    (u : Cube r) (w : Cube k) : X := if prefixProj hr w = u then c w else x₀

private lemma sliceCube_zero {X : Type*} {k : ℕ} (c : Cube k → X) (x₀ : X) (u : Cube 0) :
    sliceCube c x₀ (Nat.zero_le k) u = c :=
  funext fun w ↦ by simp [sliceCube, Subsingleton.elim (prefixProj (Nat.zero_le k) w) u]

private lemma sliceCube_self {X : Type*} {k : ℕ} (c : Cube k → X) (x₀ : X) (u : Cube k) :
    sliceCube c x₀ le_rfl u = pointCube k x₀ u (c u) :=
  funext fun w ↦ by
    have hpref : prefixProj (le_rfl : k ≤ k) w = w := rfl
    by_cases hwu : w = u
    · subst w; simp [sliceCube, hpref]
    · simp [sliceCube, hpref, hwu]

private lemma prefixProj_succ_eq_faceEmbed_last_iff {k r : ℕ} (hr : r + 1 ≤ k) (w : Cube k)
    (u : Cube r) (b : Fin 2) : prefixProj hr w = faceEmbed (Fin.last r) b u ↔
      prefixProj (Nat.le_of_succ_le hr) w = u ∧ w ⟨r, hr⟩ = b := by
  constructor
  · intro h; refine ⟨funext fun s ↦ ?_, ?_⟩
    · have hs := congrFun h ((Fin.last r).succAbove s)
      rw [faceEmbed_apply_succAbove] at hs; simpa [Fin.succAbove_last] using hs
    · have hl := congrFun h (Fin.last r); rw [faceEmbed_apply_self] at hl; exact hl
  · rintro ⟨hu, hb⟩; funext p
    by_cases hp : p = Fin.last r
    · subst p; rw [faceEmbed_apply_self]; exact hb
    · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hp
      rw [faceEmbed_apply_succAbove]; simpa [Fin.succAbove_last] using congrFun hu s

private lemma areComposable_sliceCube_step {X : Type*} {k r : ℕ} (c : Cube k → X) (x₀ : X)
    (hr : r + 1 ≤ k) (u : Cube r) :
    AreComposable ⟨r, hr⟩ (sliceCube c x₀ hr (faceEmbed (Fin.last r) 0 u))
      (sliceCube c x₀ hr (faceEmbed (Fin.last r) 1 u)) :=
  (areComposable_def ⟨r, hr⟩ _ _).mpr fun w ↦ by
    have h0 : prefixProj hr (Function.update w ⟨r, hr⟩ 1) ≠ faceEmbed (Fin.last r) 0 u := by
      intro h; have h' := (prefixProj_succ_eq_faceEmbed_last_iff hr _ u 0).mp h; simp at h'
    have h1 : prefixProj hr (Function.update w ⟨r, hr⟩ 0) ≠ faceEmbed (Fin.last r) 1 u := by
      intro h; have h' := (prefixProj_succ_eq_faceEmbed_last_iff hr _ u 1).mp h; simp at h'
    simp [sliceCube, h0, h1]

private lemma cubeCompose_sliceCube_step {X : Type*} {k r : ℕ} (c : Cube k → X) (x₀ : X)
    (hr : r + 1 ≤ k) (u : Cube r) :
    cubeCompose ⟨r, hr⟩ (sliceCube c x₀ hr (faceEmbed (Fin.last r) 0 u))
        (sliceCube c x₀ hr (faceEmbed (Fin.last r) 1 u)) =
      sliceCube c x₀ (Nat.le_of_succ_le hr) u :=
  funext fun w ↦ by
    rcases Fin.exists_fin_two.mp ⟨w ⟨r, hr⟩, rfl⟩ with hw0 | hw1
    · simp only [cubeCompose_apply, hw0, ↓reduceIte, sliceCube,
        prefixProj_succ_eq_faceEmbed_last_iff, and_true]
    · have h10 : ((1 : Fin 2) = 0) = False := by decide
      simp only [cubeCompose_apply, hw1, h10, ↓reduceIte, sliceCube,
        prefixProj_succ_eq_faceEmbed_last_iff, and_true]

private def cubeLastSplitEquiv (r : ℕ) : Fin 2 × Cube r ≃ Cube (r + 1) where
  toFun p := faceEmbed (Fin.last r) p.1 p.2
  invFun v := (v (Fin.last r), (Fin.last r).removeNth v)
  left_inv := fun ⟨b, u⟩ ↦ Prod.ext (faceEmbed_apply_self _ b u) (removeNth_faceEmbed_eq _ b u)
  right_inv v := insertNth_self_removeNth_eq (Fin.last r) v

/-- Point-cube decomposition $\llbracket c \rrbracket = \sum_{v \in \{0,1\}^k} \psi_v(c(v))$ in
$C^k(X) / \thickapprox_i$ for $k \ge 2$. -/
theorem mk_eq_sum_pointCubeEquiv_vertex {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkS : IsKStep k C) (hkE : IsKErgodic k C) (hk : 2 ≤ k)
    (i : Fin (k + 1)) (x₀ : X) (c : C.cubes k) :
    let _instY := faceQuotientAddCommGroup hC hkS hkE hk i
    (Quotient.mk (faceEquivSetoid hC k i) c : FaceQuotient hC k i) =
      ∑ v : Cube k, pointCubeEquiv hC hkS hkE i x₀ v (c.1 v) := by
  let instY := faceQuotientAddCommGroup hC hkS hkE hk i
  let mkSub : (Cube k → X) → FaceQuotient hC k i :=
    fun g ↦ Quotient.mk (faceEquivSetoid hC k i) ⟨g, (isKErgodic_iff_forall k C).mp hkE g⟩
  let q₀ : FaceQuotient hC k i := Quotient.mk (faceEquivSetoid hC k i) c
  have h_rec : ∀ (r : ℕ) (hr : r ≤ k), q₀ = ∑ u : Cube r, mkSub (sliceCube c.1 x₀ hr u) := by
    intro r; induction r with
    | zero =>
      intro hr
      rw [Fintype.sum_eq_single (cubeZero 0) fun u hu ↦
        absurd (Subsingleton.elim u (cubeZero 0)) hu]
      exact congrArg (Quotient.mk (faceEquivSetoid hC k i))
        (Subtype.ext (sliceCube_zero c.1 x₀ (cubeZero 0)).symm)
    | succ r ih =>
      intro hr
      rw [ih (Nat.le_of_succ_le hr), ← Equiv.sum_comp (cubeLastSplitEquiv r),
        Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
      refine Finset.sum_congr (M := FaceQuotient hC k i) rfl fun u _ ↦ ?_
      change mkSub (sliceCube c.1 x₀ (Nat.le_of_succ_le hr) u) =
        instY.add (mkSub (sliceCube c.1 x₀ hr (faceEmbed (Fin.last r) 0 u)))
          (mkSub (sliceCube c.1 x₀ hr (faceEmbed (Fin.last r) 1 u)))
      rw [faceQuotientAddCommGroup_add_eq hC hkS hkE hk i ⟨r, hr⟩,
        faceQuotientOp_mk_eq hC hkE i ⟨r, hr⟩ _ _ (areComposable_sliceCube_step c.1 x₀ hr u)]
      exact congrArg (Quotient.mk (faceEquivSetoid hC k i))
        (Subtype.ext (cubeCompose_sliceCube_step c.1 x₀ hr u).symm)
  change q₀ = _; rw [h_rec k le_rfl]
  refine Finset.sum_congr (M := FaceQuotient hC k i) rfl fun v _ ↦ ?_
  rw [pointCubeEquiv_apply]
  exact congrArg (Quotient.mk (faceEquivSetoid hC k i)) (Subtype.ext (sliceCube_self c.1 x₀ v))

/-- Alternating-sum decomposition $\llbracket c \rrbracket = \sum_{v \in \{0,1\}^k} (-1)^{h(v)}
\psi_{0^k}(c(v))$ in $C^k(X) / \thickapprox_i$ for $k \ge 2$. -/
theorem mk_eq_sum_pointCubeEquiv {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkS : IsKStep k C) (hkE : IsKErgodic k C) (hk : 2 ≤ k)
    (i : Fin (k + 1)) (x₀ : X) (c : C.cubes k) :
    let _instY := faceQuotientAddCommGroup hC hkS hkE hk i
    (Quotient.mk (faceEquivSetoid hC k i) c : FaceQuotient hC k i) =
      ∑ v : Cube k,
        (-1 : ℤ) ^ cubeHeight v • pointCubeEquiv hC hkS hkE i x₀ (cubeZero k) (c.1 v) := by
  let _instY := faceQuotientAddCommGroup hC hkS hkE hk i
  let q₀ : FaceQuotient hC k i := Quotient.mk (faceEquivSetoid hC k i) c
  have h1 : q₀ = ∑ v : Cube k, pointCubeEquiv hC hkS hkE i x₀ v (c.1 v) :=
    mk_eq_sum_pointCubeEquiv_vertex hC hkS hkE hk i x₀ c
  exact h1.trans (Finset.sum_congr (M := FaceQuotient hC k i) rfl fun v _ ↦
    pointCubeEquiv_eq_zsmul hC hkS hkE hk i x₀ v (c.1 v))

/-- Alternating cube sum formula $\psi_{0^k}^{-1}(\llbracket c \rrbracket) =
\sum_{v \in \{0,1\}^k} (-1)^{h(v)} c(v)$ in $(X, +)$. -/
theorem pointCubeEquiv_symm_mk_eq_alternatingCubeSum {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkS : IsKStep k C) (hkE : IsKErgodic k C) (hk : 2 ≤ k)
    (i : Fin (k + 1)) (x₀ : X) (c : C.cubes k) :
    (pointCubeEquiv hC hkS hkE i x₀ (cubeZero k)).symm
        (Quotient.mk (faceEquivSetoid hC k i) c : FaceQuotient hC k i) =
      @alternatingCubeSum k X (addCommGroupOfKErgodic hC hkS hkE hk i x₀) c.1 := by
  let _instX := addCommGroupOfKErgodic hC hkS hkE hk i x₀
  let _instY := faceQuotientAddCommGroup hC hkS hkE hk i
  let e := pointCubeAddEquiv hC hkS hkE hk i x₀
  let q₀ : FaceQuotient hC k i := Quotient.mk (faceEquivSetoid hC k i) c
  have hsum : q₀ = ∑ v : Cube k, (-1 : ℤ) ^ cubeHeight v • e (c.1 v) :=
    mk_eq_sum_pointCubeEquiv hC hkS hkE hk i x₀ c
  change e.symm q₀ = alternatingCubeSum c.1
  rw [hsum, map_sum, alternatingCubeSum_def]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [map_zsmul, e.symm_apply_apply]

/-- Forward form $\llbracket c \rrbracket = \psi_{0^k}(w(c))$ in $C^k(X) / \thickapprox_i$. -/
theorem mk_eq_pointCubeEquiv_alternatingCubeSum {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkS : IsKStep k C) (hkE : IsKErgodic k C) (hk : 2 ≤ k)
    (i : Fin (k + 1)) (x₀ : X) (c : C.cubes k) :
    (Quotient.mk (faceEquivSetoid hC k i) c : FaceQuotient hC k i) =
      pointCubeEquiv hC hkS hkE i x₀ (cubeZero k)
        (@alternatingCubeSum k X (addCommGroupOfKErgodic hC hkS hkE hk i x₀) c.1) := by
  rw [← pointCubeEquiv_symm_mk_eq_alternatingCubeSum hC hkS hkE hk i x₀ c,
    Equiv.apply_symm_apply (pointCubeEquiv hC hkS hkE i x₀ (cubeZero k))
      (Quotient.mk (faceEquivSetoid hC k i) c : FaceQuotient hC k i)]

/-- Basepoint-free shift identity: if $c \in C^k(X)$ takes value $y$ at $0^k$ and $x$ at every
$v \ne 0^k$ ($k \ge 2$), then $\llbracket c \rrbracket = \psi_{0^k}(y) - \psi_{0^k}(x)$. -/
theorem mk_eq_sub_of_eq_compl_cubeZero {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkS : IsKStep k C) (hkE : IsKErgodic k C) (hk : 2 ≤ k)
    (i : Fin (k + 1)) (x₀ : X) {c : Cube k → X} (hc : c ∈ C.cubes k) {x y : X}
    (h_zero : c (cubeZero k) = y) (h_ne : ∀ v : Cube k, v ≠ cubeZero k → c v = x) :
    let _instY := faceQuotientAddCommGroup hC hkS hkE hk i
    let ψ := pointCubeEquiv hC hkS hkE i x₀ (cubeZero k)
    (Quotient.mk (faceEquivSetoid hC k i) ⟨c, hc⟩ : FaceQuotient hC k i) = ψ y - ψ x := by
  let _instX := addCommGroupOfKErgodic hC hkS hkE hk i x₀
  let _instY := faceQuotientAddCommGroup hC hkS hkE hk i
  let e := pointCubeAddEquiv hC hkS hkE hk i x₀
  have hdiff := alternatingCubeSum_sub_eq_of_eq_of_ne (f := c) (g := Function.const (Cube k) x)
    (cubeZero k) h_ne
  rw [alternatingCubeSum_const (by omega) x, sub_zero, cubeHeight_cubeZero, pow_zero,
    one_smul, h_zero] at hdiff
  change (Quotient.mk (faceEquivSetoid hC k i) ⟨c, hc⟩ : FaceQuotient hC k i) = e y - e x
  rw [mk_eq_pointCubeEquiv_alternatingCubeSum hC hkS hkE hk i x₀ ⟨c, hc⟩, hdiff]
  exact map_sub e y x

/-- Solved shift form: if $c \in C^k(X)$ equals $x$ away from $0^k$ and represents $a$, then
$c(0^k) = x + \psi_{0^k}^{-1}(a)$ in $(X, +)$. -/
theorem apply_cubeZero_eq_add_symm_of_eq_compl_cubeZero {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkS : IsKStep k C) (hkE : IsKErgodic k C) (hk : 2 ≤ k)
    (i : Fin (k + 1)) (x₀ : X) {c : Cube k → X} (hc : c ∈ C.cubes k) {x : X}
    (h_ne : ∀ v : Cube k, v ≠ cubeZero k → c v = x) {a : FaceQuotient hC k i}
    (ha : (Quotient.mk (faceEquivSetoid hC k i) ⟨c, hc⟩ : FaceQuotient hC k i) = a) :
    let _instX := addCommGroupOfKErgodic hC hkS hkE hk i x₀
    c (cubeZero k) = x + (pointCubeEquiv hC hkS hkE i x₀ (cubeZero k)).symm a := by
  let _instX := addCommGroupOfKErgodic hC hkS hkE hk i x₀
  let _instY := faceQuotientAddCommGroup hC hkS hkE hk i
  let e := pointCubeAddEquiv hC hkS hkE hk i x₀
  have hsub : a = e (c (cubeZero k)) - e x :=
    ha.symm.trans (mk_eq_sub_of_eq_compl_cubeZero hC hkS hkE hk i x₀ hc rfl h_ne)
  have hsymm : e.symm a = c (cubeZero k) - x := by
    rw [hsub, map_sub, e.symm_apply_apply, e.symm_apply_apply]
  change c (cubeZero k) = x + e.symm a; rw [hsymm]; abel

/-- Characterization of $(k+1)$-cubes in a $k$-step, $k$-ergodic groupspace ($k \ge 2$):
$c \in C^{k+1}(X)$ iff its alternating cube sum vanishes in `(X, addCommGroupOfKErgodic ...)`. -/
theorem mem_cubes_succ_iff_alternatingCubeSum_eq_zero {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkS : IsKStep k C) (hkE : IsKErgodic k C) (hk : 2 ≤ k)
    (i : Fin (k + 1)) (x₀ : X) (c : Cube (k + 1) → X) :
    let _instX := addCommGroupOfKErgodic hC hkS hkE hk i x₀
    c ∈ C.cubes (k + 1) ↔ alternatingCubeSum c = 0 := by
  let _instX := addCommGroupOfKErgodic hC hkS hkE hk i x₀
  let c₀ : C.cubes k := ⟨c ∘ faceEmbed i 0, (isKErgodic_iff_forall k C).mp hkE _⟩
  let c₁ : C.cubes k := ⟨c ∘ faceEmbed i 1, (isKErgodic_iff_forall k C).mp hkE _⟩
  let ψ := pointCubeEquiv hC hkS hkE i x₀ (cubeZero k)
  have hmk : FaceEquiv C i c₀.1 c₁.1 ↔
      ψ.symm (Quotient.mk (faceEquivSetoid hC k i) c₀ : FaceQuotient hC k i) =
        ψ.symm (Quotient.mk (faceEquivSetoid hC k i) c₁ : FaceQuotient hC k i) :=
    (faceQuotient_mk_eq_iff hC i c₀ c₁).symm.trans ψ.symm.injective.eq_iff.symm
  rw [mem_cubes_succ_iff_faceEquiv C i c, hmk,
    pointCubeEquiv_symm_mk_eq_alternatingCubeSum hC hkS hkE hk i x₀ c₀,
    pointCubeEquiv_symm_mk_eq_alternatingCubeSum hC hkS hkE hk i x₀ c₁,
    ← alternatingCubeSum_eq_zero_iff_faceEmbed i c]

/-- Every $k$-step, $k$-ergodic groupspace structure `C` on $X$ ($k \ge 2$) coincides on the nose
with $\mathcal{D}_k(X)$ for `addCommGroupOfKErgodic hC hkS hkE hk i x₀`. -/
theorem higherDegreeStruct_addCommGroupOfKErgodic_eq {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkS : IsKStep k C) (hkE : IsKErgodic k C) (hk : 2 ≤ k)
    (i : Fin (k + 1)) (x₀ : X) :
    @higherDegreeStruct X (addCommGroupOfKErgodic hC hkS hkE hk i x₀) k = C :=
  let _instX := addCommGroupOfKErgodic hC hkS hkE hk i x₀
  (eq_higherDegreeStruct_of_isGroupspace_isKStep hC hkS (by omega)
    (mem_cubes_succ_iff_alternatingCubeSum_eq_zero hC hkS hkE hk i x₀)).symm

/-- Symmetric orientation of `higherDegreeStruct_addCommGroupOfKErgodic_eq`. -/
theorem eq_higherDegreeStruct_addCommGroupOfKErgodic {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkS : IsKStep k C) (hkE : IsKErgodic k C) (hk : 2 ≤ k)
    (i : Fin (k + 1)) (x₀ : X) :
    C = @higherDegreeStruct X (addCommGroupOfKErgodic hC hkS hkE hk i x₀) k :=
  (higherDegreeStruct_addCommGroupOfKErgodic_eq hC hkS hkE hk i x₀).symm

/-- Explicit groupspace isomorphism $C \simeq \mathcal{D}_k(C^k(X) / \thickapprox_i)$ induced by a
choice of basepoint $x_0 \in X$. -/
noncomputable def groupspaceIsoHigherDegreeFaceQuotient {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkS : IsKStep k C) (hkE : IsKErgodic k C) (hk : 2 ≤ k)
    (i : Fin (k + 1)) (x₀ : X) :
    GroupspaceIso C
      (@higherDegreeStruct (FaceQuotient hC k i) (faceQuotientAddCommGroup hC hkS hkE hk i) k) :=
  let _instX := addCommGroupOfKErgodic hC hkS hkE hk i x₀
  let _instY := faceQuotientAddCommGroup hC hkS hkE hk i
  { toEquiv := pointCubeEquiv hC hkS hkE i x₀ (cubeZero k)
    map_cubes := by
      intro n c
      have hmem : c ∈ (higherDegreeStruct X k).cubes n ↔ c ∈ C.cubes n := by
        rw [higherDegreeStruct_addCommGroupOfKErgodic_eq hC hkS hkE hk i x₀]
      exact ((groupspaceIsoHigherDegreeOfAddEquiv (pointCubeAddEquiv hC hkS hkE hk i x₀)
        k).map_cubes n c).trans hmem }

/-- Classification of $k$-step, $k$-ergodic groupspaces: for every $k \ge 2$, every $k$-step,
$k$-ergodic groupspace $(X, C)$ is isomorphic to $\mathcal{D}_k(A)$ for some abelian group $A$. -/
theorem exists_addCommGroup_iso_higherDegreeStruct {X : Type u} (C : CubeStructure X) {k : ℕ}
    (hk : 2 ≤ k) (hC : IsGroupspace C) (hkS : IsKStep k C) (hkE : IsKErgodic k C) :
    ∃ (A : Type u) (_ : AddCommGroup A), Nonempty (GroupspaceIso C (higherDegreeStruct A k)) := by
  obtain ⟨x₀⟩ := hC.nonempty
  refine ⟨X, addCommGroupOfKErgodic hC hkS hkE hk 0 x₀, ?_⟩
  rw [higherDegreeStruct_addCommGroupOfKErgodic_eq hC hkS hkE hk 0 x₀]
  exact ⟨GroupspaceIso.refl C⟩

/-- Bidirectional classification equivalence for $k \ge 2$: `C` is a $k$-step, $k$-ergodic
groupspace iff `C` is isomorphic to $\mathcal{D}_k(A)$ for some abelian group $A$. -/
theorem isGroupspace_and_isKStep_and_isKErgodic_iff_exists_addCommGroup_iso {X : Type u}
    (C : CubeStructure X) {k : ℕ} (hk : 2 ≤ k) :
    (IsGroupspace C ∧ IsKStep k C ∧ IsKErgodic k C) ↔
      ∃ (A : Type u) (_ : AddCommGroup A), Nonempty (GroupspaceIso C (higherDegreeStruct A k)) :=
  ⟨fun ⟨hC, hkS, hkE⟩ ↦ exists_addCommGroup_iso_higherDegreeStruct C hk hC hkS hkE,
    fun ⟨A, instA, ⟨iso⟩⟩ ↦
      ⟨iso.symm.isGroupspace (@isGroupspace_higherDegreeStruct A instA k (by omega)),
        iso.symm.isKStep (@isKStep_higherDegreeStruct A instA k),
        iso.symm.isKErgodic (@isKErgodic_higherDegreeStruct A instA k)⟩⟩

/-! ### Nilspace promotion and isomorphism classification of $\mathcal{D}_k(A)$ -/

/-- Every $k$-step, $k$-ergodic groupspace with $k \ge 2$ is automatically a nilspace. -/
theorem IsGroupspace.isNilspace_of_isKStep_isKErgodic {X : Type*} {C : CubeStructure X} {k : ℕ}
    (hC : IsGroupspace C) (hkS : IsKStep k C) (hkE : IsKErgodic k C) (hk : 2 ≤ k) :
    IsNilspace C := by
  obtain ⟨A, instA, ⟨iso⟩⟩ := exists_addCommGroup_iso_higherDegreeStruct C hk hC hkS hkE
  exact iso.symm.isNilspace (@isNilspace_higherDegreeStruct A instA k (by omega))

/-- For $j$-composable cubes into an abelian group $A$, $w(c_1 \boxplus_j c_2) = w(c_1) + w(c_2)$.
-/
theorem alternatingCubeSum_cubeCompose {m : ℕ} {A : Type*} [AddCommGroup A] (j : Fin (m + 1))
    {c₁ c₂ : Cube (m + 1) → A} (hcomp : AreComposable j c₁ c₂) :
    alternatingCubeSum (cubeCompose j c₁ c₂) = alternatingCubeSum c₁ + alternatingCubeSum c₂ := by
  have hface : c₁ ∘ faceEmbed j 1 = c₂ ∘ faceEmbed j 0 :=
    (areComposable_succ_iff_faceEmbed j c₁ c₂).mp hcomp
  rw [alternatingCubeSum_faceEmbed j (cubeCompose j c₁ c₂), cubeCompose_comp_faceEmbed_zero,
    cubeCompose_comp_faceEmbed_one, alternatingCubeSum_faceEmbed j c₁,
    alternatingCubeSum_faceEmbed j c₂, hface]
  abel

/-- In $\mathcal{D}_k(A)$, $c_1 \thickapprox_i c_2$ holds iff $w(c_1) = w(c_2)$. -/
theorem faceEquiv_higherDegreeStruct_iff {A : Type*} [AddCommGroup A] {k : ℕ} (i : Fin (k + 1))
    (c₁ c₂ : Cube k → A) : FaceEquiv (higherDegreeStruct A k) i c₁ c₂ ↔
      alternatingCubeSum c₁ = alternatingCubeSum c₂ := by
  let d : Cube (k + 1) → A := fun v ↦ if v i = 0 then c₁ (i.removeNth v) else c₂ (i.removeNth v)
  have hd0 : d ∘ faceEmbed i 0 = c₁ := funext fun x ↦ by simp [d, removeNth_faceEmbed_eq]
  have hd1 : d ∘ faceEmbed i 1 = c₂ := funext fun x ↦ by simp [d, removeNth_faceEmbed_eq]
  have hmem := mem_cubes_succ_iff_faceEquiv (higherDegreeStruct A k) i d
  rw [hd0, hd1, mem_higherDegreeStruct_cubes_succ_iff, alternatingCubeSum_eq_zero_iff_faceEmbed i d,
    hd0, hd1] at hmem
  exact hmem.symm

/-- Canonical bijection $C^k(\mathcal{D}_k(A)) / \thickapprox_i \simeq A$ ($k \ge 1$) via
`alternatingCubeSum`. -/
noncomputable def faceQuotientHigherDegreeEquiv (A : Type*) [AddCommGroup A] {k : ℕ} (hk : 1 ≤ k)
    (i : Fin (k + 1)) : FaceQuotient (isGroupspace_higherDegreeStruct A hk) k i ≃ A where
  toFun := Quotient.lift (fun c : (higherDegreeStruct A k).cubes k ↦ alternatingCubeSum c.1)
    fun c₁ c₂ h ↦ (faceEquiv_higherDegreeStruct_iff i c₁.1 c₂.1).mp h
  invFun a := Quotient.mk (faceEquivSetoid (isGroupspace_higherDegreeStruct A hk) k i)
    ⟨pointCube k (0 : A) (cubeZero k) a,
      pointCube_mem_cubes (isKErgodic_higherDegreeStruct A k) 0 (cubeZero k) a⟩
  left_inv := by
    intro q; obtain ⟨c, rfl⟩ := Quotient.exists_rep q
    have hsum : alternatingCubeSum (pointCube k (0 : A) (cubeZero k) (alternatingCubeSum c.1)) =
        alternatingCubeSum c.1 := by
      rw [pointCube_def]
      have h0 : Function.const (Cube k) (0 : A) = 0 := rfl
      rw [h0, alternatingCubeSum_update]; simp
    exact (faceQuotient_mk_eq_iff (isGroupspace_higherDegreeStruct A hk) i _ c).mpr
      ((faceEquiv_higherDegreeStruct_iff i _ c.1).mpr hsum)
  right_inv := by
    intro a; change alternatingCubeSum (pointCube k (0 : A) (cubeZero k) a) = a
    rw [pointCube_def]
    have h0 : Function.const (Cube k) (0 : A) = 0 := rfl
    rw [h0, alternatingCubeSum_update]; simp

@[simp, grind =] theorem faceQuotientHigherDegreeEquiv_mk {A : Type*} [AddCommGroup A] {k : ℕ}
    (hk : 1 ≤ k) (i : Fin (k + 1)) (c : (higherDegreeStruct A k).cubes k) :
    faceQuotientHigherDegreeEquiv A hk i
        (Quotient.mk (faceEquivSetoid (isGroupspace_higherDegreeStruct A hk) k i) c) =
      alternatingCubeSum c.1 := rfl

@[simp, grind =] theorem faceQuotientHigherDegreeEquiv_symm_apply {A : Type*} [AddCommGroup A]
    {k : ℕ} (hk : 1 ≤ k) (i : Fin (k + 1)) (a : A) : (faceQuotientHigherDegreeEquiv A hk i).symm a =
      Quotient.mk (faceEquivSetoid (isGroupspace_higherDegreeStruct A hk) k i)
        ⟨pointCube k (0 : A) (cubeZero k) a,
          pointCube_mem_cubes (isKErgodic_higherDegreeStruct A k) 0 (cubeZero k) a⟩ := rfl

/-- `faceQuotientHigherDegreeEquiv` transports every operation $\boxplus_j$ ($j \in [k]$, $k \ge 1$)
on $C^k(\mathcal{D}_k(A)) / \thickapprox_i$ to addition in $A$. -/
theorem faceQuotientHigherDegreeEquiv_faceQuotientOp {A : Type*} [AddCommGroup A] {k : ℕ}
    (hk : 1 ≤ k) (i : Fin (k + 1)) (j : Fin k)
    (q₁ q₂ : FaceQuotient (isGroupspace_higherDegreeStruct A hk) k i) :
    faceQuotientHigherDegreeEquiv A hk i
        (faceQuotientOp (isGroupspace_higherDegreeStruct A hk)
          (isKErgodic_higherDegreeStruct A k) i j q₁ q₂) =
      faceQuotientHigherDegreeEquiv A hk i q₁ + faceQuotientHigherDegreeEquiv A hk i q₂ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨c₁, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨c₂, hq₂, hcomp⟩ := exists_rep_areComposable (isGroupspace_higherDegreeStruct A hk)
    (isKErgodic_higherDegreeStruct A (m + 1)) i j c₁.1 q₂
  subst hq₂
  rw [faceQuotientOp_mk_eq _ _ i j c₁ c₂ hcomp, faceQuotientHigherDegreeEquiv_mk,
    faceQuotientHigherDegreeEquiv_mk, faceQuotientHigherDegreeEquiv_mk]
  exact alternatingCubeSum_cubeCompose j hcomp

/-- Canonical additive group isomorphism $C^k(\mathcal{D}_k(A)) / \thickapprox_i \simeq+ A$ for
$k \ge 2$, upgrading `faceQuotientHigherDegreeEquiv`. -/
noncomputable def faceQuotientHigherDegreeAddEquiv (A : Type*) [AddCommGroup A] {k : ℕ}
    (hk : 2 ≤ k) (i : Fin (k + 1)) :
    let _instQ := faceQuotientAddCommGroup (isGroupspace_higherDegreeStruct (k := k) A (by omega))
      (isKStep_higherDegreeStruct A k) (isKErgodic_higherDegreeStruct A k) hk i
    FaceQuotient (isGroupspace_higherDegreeStruct (k := k) A (by omega)) k i ≃+ A :=
  let _instQ := faceQuotientAddCommGroup (isGroupspace_higherDegreeStruct (k := k) A (by omega))
    (isKStep_higherDegreeStruct A k) (isKErgodic_higherDegreeStruct A k) hk i
  { toEquiv := faceQuotientHigherDegreeEquiv (k := k) A (by omega) i
    map_add' := by
      exact faceQuotientHigherDegreeEquiv_faceQuotientOp (k := k) (by omega) i ⟨0, by omega⟩ }

/-- Map on $\thickapprox_i$ equivalence classes induced by postcomposition with $e : C_1 \simeq
C_2$. -/
def GroupspaceIso.faceQuotientMap {X Y : Type*} {C₁ : CubeStructure X} {C₂ : CubeStructure Y}
    (e : GroupspaceIso C₁ C₂) (hC₁ : IsGroupspace C₁) (hC₂ : IsGroupspace C₂) (n : ℕ)
    (i : Fin (n + 1)) : FaceQuotient hC₁ n i → FaceQuotient hC₂ n i :=
  Quotient.map (fun c : C₁.cubes n ↦ ⟨e.toEquiv ∘ c.1, (e.map_cubes n c.1).mpr c.2⟩) (by
    intro c₁ c₂ h; obtain ⟨d, hd, h0, h1⟩ := (faceEquiv_def C₁ i c₁.1 c₂.1).mp h
    exact (faceEquiv_def C₂ i _ _).mpr ⟨e.toEquiv ∘ d, (e.map_cubes (n + 1) d).mpr hd,
      funext fun x ↦ congrArg e.toEquiv (congrFun h0 x),
      funext fun x ↦ congrArg e.toEquiv (congrFun h1 x)⟩)

/-- Bijection $C_1^n(X) / \thickapprox_i \simeq C_2^n(Y) / \thickapprox_i$ induced by
$e : C_1 \simeq C_2$. -/
def GroupspaceIso.faceQuotientEquiv {X Y : Type*} {C₁ : CubeStructure X} {C₂ : CubeStructure Y}
    (e : GroupspaceIso C₁ C₂) (hC₁ : IsGroupspace C₁) (hC₂ : IsGroupspace C₂) (n : ℕ)
    (i : Fin (n + 1)) : FaceQuotient hC₁ n i ≃ FaceQuotient hC₂ n i where
  toFun := e.faceQuotientMap hC₁ hC₂ n i
  invFun := e.symm.faceQuotientMap hC₂ hC₁ n i
  left_inv := by
    intro q; obtain ⟨c, rfl⟩ := Quotient.exists_rep q
    exact congrArg (Quotient.mk (faceEquivSetoid hC₁ n i))
      (Subtype.ext (funext fun v ↦ e.toEquiv.symm_apply_apply (c.1 v)))
  right_inv := by
    intro q; obtain ⟨c, rfl⟩ := Quotient.exists_rep q
    exact congrArg (Quotient.mk (faceEquivSetoid hC₂ n i))
      (Subtype.ext (funext fun v ↦ e.toEquiv.apply_symm_apply (c.1 v)))

@[simp, grind =] theorem GroupspaceIso.faceQuotientEquiv_mk {X Y : Type*} {C₁ : CubeStructure X}
    {C₂ : CubeStructure Y} (e : GroupspaceIso C₁ C₂) (hC₁ : IsGroupspace C₁)
    (hC₂ : IsGroupspace C₂) {n : ℕ} (i : Fin (n + 1)) (c : C₁.cubes n) :
    e.faceQuotientEquiv hC₁ hC₂ n i (Quotient.mk (faceEquivSetoid hC₁ n i) c) =
      Quotient.mk (faceEquivSetoid hC₂ n i) ⟨e.toEquiv ∘ c.1, (e.map_cubes n c.1).mpr c.2⟩ := rfl

/-- `GroupspaceIso.faceQuotientEquiv` intertwines `faceQuotientOp` along every $j \in [k]$. -/
theorem GroupspaceIso.faceQuotientEquiv_faceQuotientOp {X Y : Type*} {C₁ : CubeStructure X}
    {C₂ : CubeStructure Y} (e : GroupspaceIso C₁ C₂) (hC₁ : IsGroupspace C₁)
    (hC₂ : IsGroupspace C₂) {k : ℕ} (hkE₁ : IsKErgodic k C₁) (hkE₂ : IsKErgodic k C₂)
    (i : Fin (k + 1)) (j : Fin k) (A B : FaceQuotient hC₁ k i) :
    e.faceQuotientEquiv hC₁ hC₂ k i (faceQuotientOp hC₁ hkE₁ i j A B) =
      faceQuotientOp hC₂ hkE₂ i j
        (e.faceQuotientEquiv hC₁ hC₂ k i A) (e.faceQuotientEquiv hC₁ hC₂ k i B) := by
  obtain ⟨c₁, rfl⟩ := Quotient.exists_rep A
  obtain ⟨c₂, hB, hcomp⟩ := exists_rep_areComposable hC₁ hkE₁ i j c₁.1 B
  subst hB
  have hcomp₂ : AreComposable j (e.toEquiv ∘ c₁.1) (e.toEquiv ∘ c₂.1) :=
    (areComposable_def j _ _).mpr fun v ↦
      congrArg e.toEquiv ((areComposable_def j c₁.1 c₂.1).mp hcomp v)
  rw [faceQuotientOp_mk_eq hC₁ hkE₁ i j c₁ c₂ hcomp, GroupspaceIso.faceQuotientEquiv_mk,
    GroupspaceIso.faceQuotientEquiv_mk, GroupspaceIso.faceQuotientEquiv_mk,
    faceQuotientOp_mk_eq hC₂ hkE₂ i j _ _ hcomp₂]
  refine congrArg (Quotient.mk (faceEquivSetoid hC₂ k i)) (Subtype.ext (funext fun v ↦ ?_))
  by_cases hv : v j = 0 <;> simp [hv]

/-- Additive group isomorphism between `faceQuotientAddCommGroup`s induced by $e : C_1 \simeq C_2$
for $k \ge 2$. -/
noncomputable def GroupspaceIso.faceQuotientAddEquiv {X Y : Type*} {C₁ : CubeStructure X}
    {C₂ : CubeStructure Y} {k : ℕ} (e : GroupspaceIso C₁ C₂)
    (hC₁ : IsGroupspace C₁) (hkS₁ : IsKStep k C₁) (hkE₁ : IsKErgodic k C₁)
    (hC₂ : IsGroupspace C₂) (hkS₂ : IsKStep k C₂) (hkE₂ : IsKErgodic k C₂)
    (hk : 2 ≤ k) (i : Fin (k + 1)) :
    let _inst₁ := faceQuotientAddCommGroup hC₁ hkS₁ hkE₁ hk i
    let _inst₂ := faceQuotientAddCommGroup hC₂ hkS₂ hkE₂ hk i
    FaceQuotient hC₁ k i ≃+ FaceQuotient hC₂ k i :=
  let _inst₁ := faceQuotientAddCommGroup hC₁ hkS₁ hkE₁ hk i
  let _inst₂ := faceQuotientAddCommGroup hC₂ hkS₂ hkE₂ hk i
  { toEquiv := e.faceQuotientEquiv hC₁ hC₂ k i
    map_add' := by exact e.faceQuotientEquiv_faceQuotientOp hC₁ hC₂ hkE₁ hkE₂ i ⟨0, by omega⟩ }

/-- Extraction of an additive group isomorphism $A_1 \simeq+ A_2$ from any groupspace isomorphism
$e : \mathcal{D}_k(A_1) \simeq \mathcal{D}_k(A_2)$ for $k \ge 1$. -/
noncomputable def addEquivOfGroupspaceIsoHigherDegree {A₁ A₂ : Type*} [AddCommGroup A₁]
    [AddCommGroup A₂] {k : ℕ} (hk : 1 ≤ k)
    (e : GroupspaceIso (higherDegreeStruct A₁ k) (higherDegreeStruct A₂ k)) : A₁ ≃+ A₂ :=
  let hG₁ := isGroupspace_higherDegreeStruct A₁ hk
  let hG₂ := isGroupspace_higherDegreeStruct A₂ hk
  let hkE₁ := isKErgodic_higherDegreeStruct A₁ k
  let hkE₂ := isKErgodic_higherDegreeStruct A₂ k
  let α₁ := faceQuotientHigherDegreeEquiv A₁ hk 0
  let α₂ := faceQuotientHigherDegreeEquiv A₂ hk 0
  let Φ := e.faceQuotientEquiv hG₁ hG₂ k 0
  { toEquiv := α₁.symm.trans (Φ.trans α₂)
    map_add' := by
      intro a b; let j₀ : Fin k := ⟨0, by omega⟩
      have hα₁_op : α₁.symm (a + b) = faceQuotientOp hG₁ hkE₁ 0 j₀ (α₁.symm a) (α₁.symm b) := by
        apply α₁.injective
        rw [α₁.apply_symm_apply, faceQuotientHigherDegreeEquiv_faceQuotientOp hk 0 j₀,
          α₁.apply_symm_apply, α₁.apply_symm_apply]
      change α₂ (Φ (α₁.symm (a + b))) = α₂ (Φ (α₁.symm a)) + α₂ (Φ (α₁.symm b))
      rw [hα₁_op, e.faceQuotientEquiv_faceQuotientOp hG₁ hG₂ hkE₁ hkE₂ 0 j₀,
        faceQuotientHigherDegreeEquiv_faceQuotientOp hk 0 j₀] }

@[simp, grind =] theorem addEquivOfGroupspaceIsoHigherDegree_apply {A₁ A₂ : Type*}
    [AddCommGroup A₁] [AddCommGroup A₂] {k : ℕ} (hk : 1 ≤ k)
    (e : GroupspaceIso (higherDegreeStruct A₁ k) (higherDegreeStruct A₂ k)) (a : A₁) :
    addEquivOfGroupspaceIsoHigherDegree hk e a =
      alternatingCubeSum (e.toEquiv ∘ pointCube k (0 : A₁) (cubeZero k) a) := rfl

/-- For every $k \ge 1$ and abelian groups $A_1, A_2$, $\mathcal{D}_k(A_1)$ and $\mathcal{D}_k(A_2)$
are isomorphic as groupspaces if and only if $A_1$ and $A_2$ are isomorphic as abelian groups. -/
theorem nonempty_groupspaceIso_higherDegreeStruct_iff {A₁ A₂ : Type*} [AddCommGroup A₁]
    [AddCommGroup A₂] {k : ℕ} (hk : 1 ≤ k) :
    Nonempty (GroupspaceIso (higherDegreeStruct A₁ k) (higherDegreeStruct A₂ k)) ↔
      Nonempty (A₁ ≃+ A₂) :=
  ⟨fun ⟨e⟩ ↦ ⟨addEquivOfGroupspaceIsoHigherDegree hk e⟩,
    fun ⟨e⟩ ↦ ⟨groupspaceIsoHigherDegreeOfAddEquiv e k⟩⟩

end Papers.arxiv_2407_07815
