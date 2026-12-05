module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Albano, Marzia Mazzotta, Paola
   Stefanelli, "Reflections to set-theoretic solutions of the Yang-Baxter equation",
   arXiv:2405.19105, https://arxiv.org/abs/2405.19105, DOI:
   https://doi.org/10.1016/j.jalgebra.2025.03.034. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19105.BasicExamples

/-!
# Reflections for Right Non-Degenerate Solutions

This module formalizes Section 3 of Andrea Albano, Marzia Mazzotta, and Paola Stefanelli,
*Reflections to set-theoretic solutions of the Yang-Baxter equation* (`arXiv:2405.19105`):
$\rho$-invariant reflections for right non-degenerate solutions, composition, reduction to the
right derived solution, `RMlt` centralizer characterizations, right dihedral quandles (finite and
infinite), right multiplication reflections and `RightCyclicRack`, and uniqueness for idempotent
right non-degenerate solutions, proved under standard Lean axioms.

## Main declarations

- `reflQ_iff_comm_rightDerivedOp`, `isReflection_rnd_forward`,
  `isReflection_iff_of_isRightNondegenerate_isRhoInvariant`,
  `isReflection_of_involutive_rightNondegenerate_via_derived`: `(Q)` equivalence, forward
  inclusion, sharp characterization, and involutive specialization (`\label{prop:refl-rnd}`).
- `isRhoInvariant_and_comm_comp_of_isReflection`,
  `isReflection_comp_of_surjective_rightDerivedOp`, `isReflection_comp_of_bijective`:
  composition of $\rho$-invariant reflections (general `(Q)` and surjective/bijective closure).
- `isReflection_iff_isReflection_rightDerivedSol`: unconditional equivalence with reflections of
  $r_\triangleleft$ (`\label{cor:right-der}`).
- `mem_centralizer_rmlt_end_of_mem_reflectionSet`, `mem_reflectionSet_iff_centralizer_rmlt_end`,
  `mem_centralizer_rmlt_perm_of_mem_bijReflectionSet`,
  `mem_bijReflectionSet_perm_iff_centralizer_rmlt`: `RMlt` centralizer inclusions and sharp
  characterizations (`\label{cor_right-bij}`).
- `mem_reflectionSet_rightShelfSol_rightDihedral_iff`, `rightDihedralRefl`: reflection
  classification for `RightDihedral n` (`\label{id_right_dihed}`).
- `isReflection_rightShelfSol_rightMul_iff_comm`, `isReflection_rightShelfSol_rightMul_iff_self`,
  `mem_reflectionSet_rightShelfSol_of_mem_center_rmlt`,
  `rightMul_mem_reflectionSet_rightCyclicRack`: right multiplication reflections
  (`\label{moltipld_rifl_shelf}`), `Z(RMlt(R))`, and `RightCyclicRack n`.
- `isReflection_iff_eq_id_of_idempotent_rightNondegenerate`: uniqueness of $\rho$-invariant
  reflections for idempotent right non-degenerate solutions.

## Source notes

The source characterization `\label{prop:refl-rnd}` and `\label{cor_right-bij}` omit the derived
`(T)` condition $R_{\kappa(v \triangleleft_r u)}(\kappa u) = R_{v \triangleleft_r u}(\kappa u)$
(equivalently $R_{\kappa y}(\kappa x) = R_y(\kappa x)$ when $r$ is bijective); similarly, the
composition corollary requires surjectivity of every $R_u$ (e.g. bijective $r$) or explicit `(T)`
compatibility. The second claim of the closing idempotent remark (uniqueness of bijective
$\lambda$-centralizing reflections) fails on four elements. Counterexamples are isolated separately.
-/

@[expose] public section

namespace Papers.arxiv_2405_19105

open YangBaxter
open scoped Papers.arxiv_2405_19105

/-! ### Reflection Characterization for Right Non-Degenerate Solutions -/

section PropReflRnd
variable {X : Type*}

/-- Under $\rho$-invariance of $\kappa$, $q(x, y) = y \triangleleft_r \rho_y(x)$. -/
theorem reflQ_eq_rightDerivedOp {r : X × X → X × X} (hr : IsRightNondegenerate r)
    {κ : X → X} (hrho : IsRhoInvariant r κ) (x y : X) :
    reflQ r κ x y = rightDerivedOp hr y (ybeRight r y x) := by
  rw [reflQ_apply, (isRhoInvariant_iff r κ).mp hrho (ybeRight r y x) (ybeLeft r x y),
    ybeLeft_eq_rightDerivedOp hr x y, ybeRight_ybeRightEquiv_symm]

/-- Under $\rho$-invariance of $\kappa$, $q(x, \kappa(y)) = \kappa(y) \triangleleft_r \rho_y(x)$. -/
theorem reflQ_apply_kappa_eq_rightDerivedOp {r : X × X → X × X} (hr : IsRightNondegenerate r)
    {κ : X → X} (hrho : IsRhoInvariant r κ) (x y : X) :
    reflQ r κ x (κ y) = rightDerivedOp hr (κ y) (ybeRight r y x) := by
  rw [reflQ_eq_rightDerivedOp hr hrho x (κ y), (isRhoInvariant_iff r κ).mp hrho y x]

/-- Under $\rho$-invariance of $\kappa$, condition `(Q)` holds for all $x, y$ iff $\kappa$
commutes with every right multiplication $y \mapsto y \triangleleft_r x$. -/
theorem reflQ_iff_comm_rightDerivedOp {r : X × X → X × X}
    (hsol : IsRightNondegenerateYBESolution r) {κ : X → X} (hrho : IsRhoInvariant r κ) :
    (∀ x y : X, reflQ r κ x (κ y) = κ (reflQ r κ x y)) ↔
      (∀ x y : X, κ (rightDerivedOp hsol.2 y x) = rightDerivedOp hsol.2 (κ y) x) := by
  refine ⟨fun hQ x y ↦ ?_, fun hcomm x y ↦ ?_⟩
  · obtain ⟨w, hw⟩ := (hsol.2 y).2 x; rw [← hw]
    have hxy := hQ w y
    rw [reflQ_apply_kappa_eq_rightDerivedOp hsol.2 hrho,
      reflQ_eq_rightDerivedOp hsol.2 hrho] at hxy
    exact hxy.symm
  · rw [reflQ_apply_kappa_eq_rightDerivedOp hsol.2 hrho, reflQ_eq_rightDerivedOp hsol.2 hrho,
      hcomm]

/-- Expresses $t(x, y)$ via $\rho_{q(x, y)}^{-1}(\kappa(\rho_y(x)) \triangleleft_r q(x, y))$. -/
theorem reflT_eq_of_isRightNondegenerate {r : X × X → X × X} (hr : IsRightNondegenerate r)
    (κ : X → X) (x y : X) :
    reflT r κ x y =
      (ybeRightEquiv hr (reflQ r κ x y)).symm
        (rightDerivedOp hr (κ (ybeRight r y x)) (reflQ r κ x y)) := by
  rw [reflT_apply, ybeLeft_eq_rightDerivedOp hr (ybeLeft r x y) (κ (ybeRight r y x)), ← reflQ_apply]

private lemma ybeRightEquiv_eq_of_isRhoInvariant {r : X × X → X × X}
    (hr : IsRightNondegenerate r) {κ : X → X} (hrho : IsRhoInvariant r κ) (z : X) :
    ybeRightEquiv hr (κ z) = ybeRightEquiv hr z :=
  Equiv.ext fun w ↦ (isRhoInvariant_iff r κ).mp hrho z w

/-- Under $\rho$-invariance of $\kappa$ and `(Q)`, `(T)` is equivalent to
$(\kappa u) \triangleleft_r \kappa(v \triangleleft_r u) =
(\kappa u) \triangleleft_r (v \triangleleft_r u)$ for all $u, v \in X$. -/
theorem reflT_iff_of_reflQ_isRhoInvariant {r : X × X → X × X}
    (hsol : IsRightNondegenerateYBESolution r) {κ : X → X} (hrho : IsRhoInvariant r κ)
    (hQ : ∀ x y : X, reflQ r κ x (κ y) = κ (reflQ r κ x y)) :
    (∀ x y : X, reflT r κ x (κ y) = reflT r κ x y) ↔
      (∀ u v : X,
        rightDerivedOp hsol.2 (κ u) (κ (rightDerivedOp hsol.2 v u)) =
          rightDerivedOp hsol.2 (κ u) (rightDerivedOp hsol.2 v u)) := by
  have hstep : ∀ x y : X,
      (reflT r κ x (κ y) = reflT r κ x y) ↔
        rightDerivedOp hsol.2 (κ (ybeRight r y x))
            (κ (rightDerivedOp hsol.2 y (ybeRight r y x))) =
          rightDerivedOp hsol.2 (κ (ybeRight r y x))
            (rightDerivedOp hsol.2 y (ybeRight r y x)) := fun x y ↦ by
    rw [reflT_eq_of_isRightNondegenerate hsol.2 κ x (κ y),
      reflT_eq_of_isRightNondegenerate hsol.2 κ x y,
      (isRhoInvariant_iff r κ).mp hrho y x, hQ x y,
      ybeRightEquiv_eq_of_isRhoInvariant hsol.2 hrho (reflQ r κ x y),
      (ybeRightEquiv hsol.2 (reflQ r κ x y)).symm.injective.eq_iff,
      reflQ_eq_rightDerivedOp hsol.2 hrho x y]
  refine ⟨fun hT u v ↦ ?_, fun h u v ↦ (hstep u v).mpr (h (ybeRight r v u) v)⟩
  obtain ⟨x, hx⟩ := (hsol.2 v).2 u; rw [← hx]; exact (hstep x v).mp (hT x v)

/-- Sharp characterization of $\rho$-invariant reflections for right non-degenerate solutions:
commutation with every right derived multiplication together with the derived `(T)` compatibility
$R_{\kappa(v \triangleleft_r u)}(\kappa u) = R_{v \triangleleft_r u}(\kappa u)$. -/
theorem isReflection_iff_of_isRightNondegenerate_isRhoInvariant {r : X × X → X × X}
    (hsol : IsRightNondegenerateYBESolution r) {κ : X → X} (hrho : IsRhoInvariant r κ) :
    IsReflection r κ ↔
      (∀ x y : X, κ (rightDerivedOp hsol.2 y x) = rightDerivedOp hsol.2 (κ y) x) ∧
      (∀ u v : X,
        rightDerivedOp hsol.2 (κ u) (κ (rightDerivedOp hsol.2 v u)) =
          rightDerivedOp hsol.2 (κ u) (rightDerivedOp hsol.2 v u)) := by
  rw [isReflection_iff_reflT_reflQ]
  refine ⟨fun ⟨hT, hQ⟩ ↦ ⟨(reflQ_iff_comm_rightDerivedOp hsol hrho).mp hQ,
    (reflT_iff_of_reflQ_isRhoInvariant hsol hrho hQ).mp hT⟩, fun ⟨hcomm, hT'⟩ ↦ ?_⟩
  have hQ := (reflQ_iff_comm_rightDerivedOp hsol hrho).mpr hcomm
  exact ⟨(reflT_iff_of_reflQ_isRhoInvariant hsol hrho hQ).mpr hT', hQ⟩

/-- Unconditional forward inclusion: any $\rho$-invariant reflection of a right non-degenerate
solution commutes with all right derived multiplications and satisfies derived `(T)`. -/
theorem isReflection_rnd_forward {r : X × X → X × X}
    (hsol : IsRightNondegenerateYBESolution r) {κ : X → X} (hrho : IsRhoInvariant r κ)
    (hκ : IsReflection r κ) :
    (∀ x y : X, κ (rightDerivedOp hsol.2 y x) = rightDerivedOp hsol.2 (κ y) x) ∧
      (∀ u v : X,
        rightDerivedOp hsol.2 (κ u) (κ (rightDerivedOp hsol.2 v u)) =
          rightDerivedOp hsol.2 (κ u) (rightDerivedOp hsol.2 v u)) :=
  (isReflection_iff_of_isRightNondegenerate_isRhoInvariant hsol hrho).mp hκ

/-- For an involutive right non-degenerate solution, the derived shelf is trivial, so both `(Q)`
and the derived `(T)` condition hold automatically for any $\rho$-invariant map $\kappa$. -/
theorem isReflection_of_involutive_rightNondegenerate_via_derived {r : X × X → X × X}
    (hinv : IsInvolutiveYBESolution r) (hr : IsRightNondegenerate r) {κ : X → X}
    (hrho : IsRhoInvariant r κ) : IsReflection r κ := by
  refine (isReflection_iff_of_isRightNondegenerate_isRhoInvariant ⟨hinv.1, hr⟩ hrho).mpr ?_
  refine ⟨fun x y ↦ ?_, fun u v ↦ ?_⟩ <;> simp only [rightDerivedOp_eq_of_involutive hinv hr]

end PropReflRnd

/-! ### Composition of $\rho$-Invariant Reflections -/

section Composition
variable {X : Type*}

/-- The composition of two $\rho$-invariant maps is $\rho$-invariant. -/
theorem isRhoInvariant_comp {r : X × X → X × X} {κ ω : X → X}
    (hκ : IsRhoInvariant r κ) (hω : IsRhoInvariant r ω) : IsRhoInvariant r (κ ∘ ω) := fun y x ↦ by
  simp only [Function.comp_apply, (isRhoInvariant_iff r κ).mp hκ (ω y) x,
    (isRhoInvariant_iff r ω).mp hω y x]

/-- For an arbitrary right non-degenerate solution, the composition of two $\rho$-invariant
reflections is $\rho$-invariant and commutes with all right derived multiplications. -/
theorem isRhoInvariant_and_comm_comp_of_isReflection {r : X × X → X × X}
    (hsol : IsRightNondegenerateYBESolution r) {κ ω : X → X}
    (hκr : IsReflection r κ) (hκρ : IsRhoInvariant r κ)
    (hωr : IsReflection r ω) (hωρ : IsRhoInvariant r ω) :
    IsRhoInvariant r (κ ∘ ω) ∧
      ∀ x y : X, (κ ∘ ω) (rightDerivedOp hsol.2 y x) = rightDerivedOp hsol.2 ((κ ∘ ω) y) x := by
  refine ⟨isRhoInvariant_comp hκρ hωρ, fun x y ↦ ?_⟩
  simp only [Function.comp_apply, (isReflection_rnd_forward hsol hωρ hωr).1 x y,
    (isReflection_rnd_forward hsol hκρ hκr).1 x (ω y)]

/-- For a right non-degenerate solution, the composition $\kappa \circ \omega$ of two
$\rho$-invariant reflections is a $\rho$-invariant reflection if it satisfies derived `(T)`. -/
theorem isReflection_comp_of_isRhoInvariant_of_reflT {r : X × X → X × X}
    (hsol : IsRightNondegenerateYBESolution r) {κ ω : X → X}
    (hκr : IsReflection r κ) (hκρ : IsRhoInvariant r κ)
    (hωr : IsReflection r ω) (hωρ : IsRhoInvariant r ω)
    (hT : ∀ u v : X,
      rightDerivedOp hsol.2 (κ (ω u)) (κ (ω (rightDerivedOp hsol.2 v u))) =
        rightDerivedOp hsol.2 (κ (ω u)) (rightDerivedOp hsol.2 v u)) :
    IsReflection r (κ ∘ ω) ∧ IsRhoInvariant r (κ ∘ ω) := by
  obtain ⟨hρ, hQ⟩ := isRhoInvariant_and_comm_comp_of_isReflection hsol hκr hκρ hωr hωρ
  exact ⟨(isReflection_iff_of_isRightNondegenerate_isRhoInvariant hsol hρ).mpr ⟨hQ, hT⟩, hρ⟩

/-- If every right multiplication $R_u(v) = v \triangleleft_r u$ of a right non-degenerate
solution is surjective, then $\rho$-invariant reflections are closed under composition. -/
theorem isReflection_comp_of_surjective_rightDerivedOp {r : X × X → X × X}
    (hsol : IsRightNondegenerateYBESolution r)
    (hsurj : ∀ u : X, Function.Surjective (fun v ↦ rightDerivedOp hsol.2 v u))
    {κ ω : X → X} (hκr : IsReflection r κ) (hκρ : IsRhoInvariant r κ)
    (hωr : IsReflection r ω) (hωρ : IsRhoInvariant r ω) :
    IsReflection r (κ ∘ ω) ∧ IsRhoInvariant r (κ ∘ ω) := by
  refine isReflection_comp_of_isRhoInvariant_of_reflT hsol hκr hκρ hωr hωρ fun u v ↦ ?_
  have ⟨hκq, hκt⟩ := isReflection_rnd_forward hsol hκρ hκr
  have hωt := (isReflection_rnd_forward hsol hωρ hωr).2
  obtain ⟨b, hb⟩ := hsurj (ω u) (ω (rightDerivedOp hsol.2 v u))
  dsimp only at hb
  calc rightDerivedOp hsol.2 (κ (ω u)) (κ (ω (rightDerivedOp hsol.2 v u)))
      = rightDerivedOp hsol.2 (κ (ω u)) (κ (rightDerivedOp hsol.2 b (ω u))) := by rw [hb]
    _ = rightDerivedOp hsol.2 (κ (ω u)) (rightDerivedOp hsol.2 b (ω u)) := hκt (ω u) b
    _ = rightDerivedOp hsol.2 (κ (ω u)) (ω (rightDerivedOp hsol.2 v u)) := by rw [hb]
    _ = κ (rightDerivedOp hsol.2 (ω u) (ω (rightDerivedOp hsol.2 v u))) := (hκq _ (ω u)).symm
    _ = κ (rightDerivedOp hsol.2 (ω u) (rightDerivedOp hsol.2 v u)) := congr_arg κ (hωt u v)
    _ = rightDerivedOp hsol.2 (κ (ω u)) (rightDerivedOp hsol.2 v u) := hκq _ (ω u)

/-- For a bijective right non-degenerate solution, $\rho$-invariant reflections are closed under
composition. -/
theorem isReflection_comp_of_bijective {r : X × X → X × X}
    (hsol : IsRightNondegenerateYBESolution r) (hbij : Function.Bijective r)
    {κ ω : X → X} (hκr : IsReflection r κ) (hκρ : IsRhoInvariant r κ)
    (hωr : IsReflection r ω) (hωρ : IsRhoInvariant r ω) :
    IsReflection r (κ ∘ ω) ∧ IsRhoInvariant r (κ ∘ ω) :=
  isReflection_comp_of_surjective_rightDerivedOp hsol
    (fun u ↦ (bijective_rightDerivedOp hsol.2 hbij u).surjective) hκr hκρ hωr hωρ

end Composition

/-! ### Equivalence with the Right Derived Solution -/

section RightDerivedEquivalence
variable {X : Type*}

/-- Every map $\kappa : X \to X$ is $\rho$-invariant for `rightDerivedSol hr`. -/
theorem isRhoInvariant_rightDerivedSol {r : X × X → X × X} (hr : IsRightNondegenerate r)
    (κ : X → X) : IsRhoInvariant (rightDerivedSol hr) κ := fun _ _ ↦ rfl

/-- The right derived solution `rightDerivedSol hr` is right non-degenerate. -/
theorem isRightNondegenerate_rightDerivedSol {r : X × X → X × X} (hr : IsRightNondegenerate r) :
    IsRightNondegenerate (rightDerivedSol hr) := fun _ ↦ Function.bijective_id

/-- Taking the right derived operation of `rightDerivedSol hr` recovers `rightDerivedOp hr`. -/
theorem rightDerivedOp_rightDerivedSol {r : X × X → X × X} (hr : IsRightNondegenerate r)
    (hr' : IsRightNondegenerate (rightDerivedSol hr)) (x y : X) :
    rightDerivedOp hr' x y = rightDerivedOp hr x y := by
  have hy : (ybeRightEquiv hr' x).symm y = y := (ybeRightEquiv hr' x).symm_apply_eq.mpr rfl
  rw [rightDerivedOp_def, hy]; rfl

/-- For a right non-degenerate solution $r$ and a $\rho$-invariant map $\kappa$, $\kappa$ is a
reflection for $r$ iff $\kappa$ is a reflection for $r_\triangleleft$. -/
theorem isReflection_iff_isReflection_rightDerivedSol {r : X × X → X × X}
    (hsol : IsRightNondegenerateYBESolution r) {κ : X → X} (hrho : IsRhoInvariant r κ) :
    IsReflection r κ ↔ IsReflection (rightDerivedSol hsol.2) κ := by
  have hder := isRightNondegenerateYBESolution_rightDerivedSol hsol
  rw [isReflection_iff_of_isRightNondegenerate_isRhoInvariant hsol hrho,
    isReflection_iff_of_isRightNondegenerate_isRhoInvariant hder
      (isRhoInvariant_rightDerivedSol hsol.2 κ)]
  simp only [rightDerivedOp_rightDerivedSol hsol.2 hder.2]

/-- Every map $\kappa : S \to S$ is $\rho$-invariant for `rightShelfSol S`. -/
theorem isRhoInvariant_rightShelfSol {S : Type*} [RightShelf S] (κ : S → S) :
    IsRhoInvariant (rightShelfSol S) κ := fun _ _ ↦ rfl

/-- The right derived operation of `rightShelfSol S` is the original shelf operation `◁`. -/
theorem rightDerivedOp_rightShelfSol {S : Type*} [RightShelf S] (x y : S) :
    rightDerivedOp (isRightNondegenerateYBESolution_rightShelfSol S).2 x y = x ◁ y := by
  have hy : (ybeRightEquiv (isRightNondegenerateYBESolution_rightShelfSol S).2 x).symm y = y :=
    (ybeRightEquiv _ x).symm_apply_eq.mpr rfl
  rw [rightDerivedOp_def, hy]; rfl

/-- Characterization of reflections for `rightShelfSol S` on any right shelf `S`. -/
theorem isReflection_rightShelfSol_iff {S : Type*} [RightShelf S] (κ : S → S) :
    IsReflection (rightShelfSol S) κ ↔
      (∀ x y : S, κ (y ◁ x) = κ y ◁ x) ∧ (∀ u v : S, κ u ◁ κ (v ◁ u) = κ u ◁ (v ◁ u)) := by
  have hsol := isRightNondegenerateYBESolution_rightShelfSol S
  rw [isReflection_iff_of_isRightNondegenerate_isRhoInvariant hsol (isRhoInvariant_rightShelfSol κ)]
  simp only [rightDerivedOp_rightShelfSol]

end RightDerivedEquivalence

/-! ### Bijective Solutions and `RMlt` Centralizers -/

section BijectiveAndCentralizers
variable {X : Type*}

private lemma reflT_rightDerivedOp_iff_of_surjective {r : X × X → X × X}
    (hr : IsRightNondegenerate r)
    (hsurj : ∀ u : X, Function.Surjective (fun v ↦ rightDerivedOp hr v u)) (κ : X → X) :
    (∀ u v : X,
        rightDerivedOp hr (κ u) (κ (rightDerivedOp hr v u)) =
          rightDerivedOp hr (κ u) (rightDerivedOp hr v u)) ↔
      (∀ x y : X, rightDerivedOp hr (κ x) (κ y) = rightDerivedOp hr (κ x) y) := by
  refine ⟨fun h x y ↦ ?_, fun h u v ↦ h u (rightDerivedOp hr v u)⟩
  obtain ⟨v, hv⟩ := hsurj x y; rw [← hv]; exact h x v

/-- Sharp characterization of $\rho$-invariant reflections for a bijective right non-degenerate
solution in function-commutation form. -/
theorem isReflection_iff_comm_and_rightDerivedOp_of_bijective {r : X × X → X × X}
    (hsol : IsRightNondegenerateYBESolution r) (hbij : Function.Bijective r)
    {κ : X → X} (hrho : IsRhoInvariant r κ) :
    IsReflection r κ ↔
      (∀ x : X, κ ∘ (fun y ↦ rightDerivedOp hsol.2 y x) =
        (fun y ↦ rightDerivedOp hsol.2 y x) ∘ κ) ∧
      (∀ x y : X, rightDerivedOp hsol.2 (κ x) (κ y) = rightDerivedOp hsol.2 (κ x) y) := by
  rw [isReflection_iff_of_isRightNondegenerate_isRhoInvariant hsol hrho,
    reflT_rightDerivedOp_iff_of_surjective hsol.2
      (fun u ↦ (bijective_rightDerivedOp hsol.2 hbij u).surjective)]
  exact and_congr ⟨fun h x ↦ funext fun y ↦ h x y, fun h x y ↦ congrFun (h x) y⟩ Iff.rfl

private lemma comp_equiv_centralizer_rmlt_end_iff {r : X × X → X × X}
    (hsol : IsRightNondegenerateYBESolution r) (hbij : Function.Bijective r) (κ : X → X) :
    ((RightDerivedRack.equiv hsol hbij).symm ∘ κ ∘ RightDerivedRack.equiv hsol hbij :
        Function.End (RightDerivedRack hsol hbij)) ∈
      Set.centralizer (Set.range fun g : RightRack.rmltSubgroup (RightDerivedRack hsol hbij) ↦
        RightShelfEquiv.toEndHom (RightDerivedRack hsol hbij) g.1) ↔
      ∀ x : X, κ ∘ (fun y ↦ rightDerivedOp hsol.2 y x) =
        (fun y ↦ rightDerivedOp hsol.2 y x) ∘ κ := by
  let κ' : Function.End (RightDerivedRack hsol hbij) :=
    (RightDerivedRack.equiv hsol hbij).symm ∘ κ ∘ RightDerivedRack.equiv hsol hbij
  change κ' ∈ _ ↔ _
  rw [RightRack.mem_centralizer_rmlt_end_iff]
  refine ⟨fun h x ↦ funext fun y ↦ congr_arg RightDerivedRack.val
    (congrFun (h (RightDerivedRack.ofVal x)) (RightDerivedRack.ofVal y)),
    fun h x ↦ funext fun y ↦ RightDerivedRack.ext (congrFun (h x.val) y.val)⟩

private lemma permCongr_centralizer_rmlt_perm_iff {r : X × X → X × X}
    (hsol : IsRightNondegenerateYBESolution r) (hbij : Function.Bijective r)
    {κ : X → X} (hκ : Function.Bijective κ) :
    Equiv.permCongr (RightDerivedRack.equiv hsol hbij).symm (Equiv.ofBijective κ hκ) ∈
      Set.centralizer (Set.range fun g : RightRack.rmltSubgroup (RightDerivedRack hsol hbij) ↦
        RightShelfEquiv.toPermHom (RightDerivedRack hsol hbij) g.1) ↔
      ∀ x : X, κ ∘ (fun y ↦ rightDerivedOp hsol.2 y x) =
        (fun y ↦ rightDerivedOp hsol.2 y x) ∘ κ := by
  rw [RightRack.mem_centralizer_rmlt_perm_iff]
  refine ⟨fun h x ↦ funext fun y ↦ congr_arg RightDerivedRack.val
    (congrFun (h (RightDerivedRack.ofVal x)) (RightDerivedRack.ofVal y)),
    fun h x ↦ funext fun y ↦ RightDerivedRack.ext (congrFun (h x.val) y.val)⟩

/-- Every $\rho$-invariant reflection of a bijective right non-degenerate solution centralizes
`RMlt(X, ◁_r)` in the endomorphism monoid. -/
theorem mem_centralizer_rmlt_end_of_mem_reflectionSet {r : X × X → X × X}
    (hsol : IsRightNondegenerateYBESolution r) (hbij : Function.Bijective r)
    {κ : X → X} (hrho : IsRhoInvariant r κ) (hκ : κ ∈ reflectionSet r) :
    ((RightDerivedRack.equiv hsol hbij).symm ∘ κ ∘ RightDerivedRack.equiv hsol hbij :
        Function.End (RightDerivedRack hsol hbij)) ∈
      Set.centralizer (Set.range fun g : RightRack.rmltSubgroup (RightDerivedRack hsol hbij) ↦
        RightShelfEquiv.toEndHom (RightDerivedRack hsol hbij) g.1) :=
  (comp_equiv_centralizer_rmlt_end_iff hsol hbij κ).mpr
    ((isReflection_iff_comm_and_rightDerivedOp_of_bijective hsol hbij hrho).mp hκ).1

/-- Sharp characterization of $\rho$-invariant reflections via `RMlt` centralizer in `End` on
`RightDerivedRack`. -/
theorem mem_reflectionSet_iff_centralizer_rmlt_end {r : X × X → X × X}
    (hsol : IsRightNondegenerateYBESolution r) (hbij : Function.Bijective r)
    {κ : X → X} (hrho : IsRhoInvariant r κ) :
    κ ∈ reflectionSet r ↔
      ((RightDerivedRack.equiv hsol hbij).symm ∘ κ ∘ RightDerivedRack.equiv hsol hbij :
          Function.End (RightDerivedRack hsol hbij)) ∈
        Set.centralizer (Set.range fun g : RightRack.rmltSubgroup (RightDerivedRack hsol hbij) ↦
          RightShelfEquiv.toEndHom (RightDerivedRack hsol hbij) g.1) ∧
      (∀ x y : X, rightDerivedOp hsol.2 (κ x) (κ y) = rightDerivedOp hsol.2 (κ x) y) := by
  rw [mem_reflectionSet_iff, isReflection_iff_comm_and_rightDerivedOp_of_bijective hsol hbij hrho,
    comp_equiv_centralizer_rmlt_end_iff hsol hbij κ]

/-- Every $\rho$-invariant bijective reflection of a bijective right non-degenerate solution
centralizes `RMlt(X, ◁_r)` in the symmetric group. -/
theorem mem_centralizer_rmlt_perm_of_mem_bijReflectionSet {r : X × X → X × X}
    (hsol : IsRightNondegenerateYBESolution r) (hbij : Function.Bijective r)
    {κ : X → X} (hrho : IsRhoInvariant r κ) (hκ : κ ∈ bijReflectionSet r) :
    Equiv.permCongr (RightDerivedRack.equiv hsol hbij).symm (Equiv.ofBijective κ hκ.2) ∈
      Set.centralizer (Set.range fun g : RightRack.rmltSubgroup (RightDerivedRack hsol hbij) ↦
        RightShelfEquiv.toPermHom (RightDerivedRack hsol hbij) g.1) :=
  (permCongr_centralizer_rmlt_perm_iff hsol hbij hκ.2).mpr
    ((isReflection_iff_comm_and_rightDerivedOp_of_bijective hsol hbij hrho).mp hκ.1).1

/-- Sharp characterization of bijective $\rho$-invariant reflections via `RMlt` centralizer in
`Equiv.Perm (RightDerivedRack hsol hbij)`. -/
theorem mem_bijReflectionSet_iff_centralizer_rmlt_perm_of_bijective {r : X × X → X × X}
    (hsol : IsRightNondegenerateYBESolution r) (hbij : Function.Bijective r)
    {κ : X → X} (hrho : IsRhoInvariant r κ) (hκbij : Function.Bijective κ) :
    κ ∈ bijReflectionSet r ↔
      Equiv.permCongr (RightDerivedRack.equiv hsol hbij).symm (Equiv.ofBijective κ hκbij) ∈
        Set.centralizer (Set.range fun g : RightRack.rmltSubgroup (RightDerivedRack hsol hbij) ↦
          RightShelfEquiv.toPermHom (RightDerivedRack hsol hbij) g.1) ∧
      (∀ x y : X, rightDerivedOp hsol.2 (κ x) (κ y) = rightDerivedOp hsol.2 (κ x) y) := by
  rw [mem_bijReflectionSet_iff, and_iff_left hκbij,
    isReflection_iff_comm_and_rightDerivedOp_of_bijective hsol hbij hrho,
    permCongr_centralizer_rmlt_perm_iff hsol hbij hκbij]

/-- Sharp characterization of bijective $\rho$-invariant reflections for `κ : Equiv.Perm X`,
phrased using the right rack operation `◁` on `RightDerivedRack hsol hbij`. -/
theorem mem_bijReflectionSet_perm_iff_centralizer_rmlt {r : X × X → X × X}
    (hsol : IsRightNondegenerateYBESolution r) (hbij : Function.Bijective r)
    (κ : Equiv.Perm X) (hrho : IsRhoInvariant r κ) :
    (κ : X → X) ∈ bijReflectionSet r ↔
      Equiv.permCongr (RightDerivedRack.equiv hsol hbij).symm κ ∈
        Set.centralizer (Set.range fun g : RightRack.rmltSubgroup (RightDerivedRack hsol hbij) ↦
          RightShelfEquiv.toPermHom (RightDerivedRack hsol hbij) g.1) ∧
      ∀ x y : RightDerivedRack hsol hbij,
        Equiv.permCongr (RightDerivedRack.equiv hsol hbij).symm κ x ◁
          Equiv.permCongr (RightDerivedRack.equiv hsol hbij).symm κ y =
        Equiv.permCongr (RightDerivedRack.equiv hsol hbij).symm κ x ◁ y := by
  have hσ : Equiv.permCongr (RightDerivedRack.equiv hsol hbij).symm
      (Equiv.ofBijective κ κ.bijective) =
      Equiv.permCongr (RightDerivedRack.equiv hsol hbij).symm κ := Equiv.ext fun _ ↦ rfl
  rw [mem_bijReflectionSet_iff_centralizer_rmlt_perm_of_bijective hsol hbij hrho κ.bijective, hσ]
  exact and_congr Iff.rfl ⟨fun h x y ↦ RightDerivedRack.ext (h x.val y.val),
    fun h x y ↦ congr_arg RightDerivedRack.val
      (h (RightDerivedRack.ofVal x) (RightDerivedRack.ofVal y))⟩

/-- For any right rack `R`, $\kappa \in \mathcal{K}(R, r_\triangleleft)$ iff $\kappa$ commutes
with every $R_x$ and satisfies $\kappa x \triangleleft \kappa y = \kappa x \triangleleft y$. -/
theorem mem_reflectionSet_rightShelfSol_iff_of_rightRack {R : Type*} [RightRack R]
    (κ : R → R) :
    κ ∈ reflectionSet (rightShelfSol R) ↔
      (∀ x y : R, κ (y ◁ x) = κ y ◁ x) ∧ (∀ x y : R, κ x ◁ κ y = κ x ◁ y) := by
  rw [mem_reflectionSet_iff, isReflection_rightShelfSol_iff]
  refine and_congr Iff.rfl ⟨fun h x y ↦ ?_, fun h u v ↦ h u (v ◁ u)⟩
  obtain ⟨v, hv⟩ := (RightRack.actR' x).surjective y; rw [← hv]; exact h x v

/-- Centralizer characterization of reflections for `rightShelfSol R` on any right rack `R`. -/
theorem mem_reflectionSet_rightShelfSol_iff_centralizer_rmlt {R : Type*} [RightRack R]
    (κ : R → R) :
    κ ∈ reflectionSet (rightShelfSol R) ↔
      (κ : Function.End R) ∈
        Set.centralizer (Set.range fun g : RightRack.rmltSubgroup R ↦
          RightShelfEquiv.toEndHom R g.1) ∧
      (∀ x y : R, κ x ◁ κ y = κ x ◁ y) := by
  rw [mem_reflectionSet_rightShelfSol_iff_of_rightRack]
  let κ' : Function.End R := κ
  exact and_congr ((RightRack.mem_centralizer_rmlt_end_iff κ').trans
    ⟨fun h x y ↦ congrFun (h x) y, fun h x ↦ funext fun y ↦ h x y⟩).symm Iff.rfl

/-- Centralizer characterization of bijective reflections for `rightShelfSol R` on any right
rack `R`. -/
theorem mem_bijReflectionSet_rightShelfSol_iff_centralizer_rmlt {R : Type*} [RightRack R]
    (κ : Equiv.Perm R) :
    (κ : R → R) ∈ bijReflectionSet (rightShelfSol R) ↔
      κ ∈ Set.centralizer (Set.range fun g : RightRack.rmltSubgroup R ↦
          RightShelfEquiv.toPermHom R g.1) ∧
      (∀ x y : R, κ x ◁ κ y = κ x ◁ y) := by
  rw [mem_bijReflectionSet_iff, and_iff_left κ.bijective, ← mem_reflectionSet_iff,
    mem_reflectionSet_rightShelfSol_iff_of_rightRack, RightRack.mem_centralizer_rmlt_perm_iff]
  exact and_congr ⟨fun h x ↦ funext fun y ↦ h x y, fun h x y ↦ congrFun (h x) y⟩ Iff.rfl

end BijectiveAndCentralizers

/-! ### Example: Right Dihedral Quandle (Finite and Infinite) -/

section RightDihedralExample

/-- Characterization of reflections for `rightShelfSol (RightDihedral n)` for every
$n \in \mathbb{N}$ (including $n = 0$ for the infinite right dihedral quandle). -/
theorem mem_reflectionSet_rightShelfSol_rightDihedral_iff (n : ℕ)
    (κ : RightDihedral n → RightDihedral n) :
    κ ∈ reflectionSet (rightShelfSol (RightDihedral n)) ↔
      ∀ x y : ZMod n,
        (RightDihedral.toZMod ∘ κ ∘ RightDihedral.ofZMod) x +
          (RightDihedral.toZMod ∘ κ ∘ RightDihedral.ofZMod) (2 * y - x) = 2 * y := by
  rw [mem_reflectionSet_rightShelfSol_iff_of_rightRack]
  constructor
  · rintro ⟨hQ, _⟩ x y
    have hxy := congr_arg RightDihedral.toZMod
      (hQ (RightDihedral.ofZMod y) (RightDihedral.ofZMod x))
    simp only [RightDihedral.ofZMod_actR] at hxy
    change (RightDihedral.toZMod ∘ κ ∘ RightDihedral.ofZMod) (2 * y - x) =
      2 * y - (RightDihedral.toZMod ∘ κ ∘ RightDihedral.ofZMod) x at hxy
    rw [hxy, add_sub_cancel]
  · intro h
    refine ⟨fun x y ↦ RightDihedral.ext ?_, fun x y ↦ RightDihedral.ext ?_⟩
    · have hact : y ◁ x = RightDihedral.ofZMod (2 * x.toZMod - y.toZMod) :=
        RightDihedral.ext (RightDihedral.toZMod_actR y x)
      rw [RightDihedral.toZMod_actR, hact]
      exact eq_sub_of_add_eq' (by simpa [Function.comp_apply] using h y.toZMod x.toZMod)
    · have hyy := h y.toZMod y.toZMod
      simp only [Function.comp_apply, RightDihedral.ofZMod_toZMod] at hyy
      rw [show 2 * y.toZMod - y.toZMod = y.toZMod by ring] at hyy
      simp only [RightDihedral.toZMod_actR]
      rw [show 2 * (κ y).toZMod = (κ y).toZMod + (κ y).toZMod from two_mul _, hyy]

/-- For odd $n$, the identity map is the unique reflection for `rightShelfSol (RightDihedral n)`. -/
theorem mem_reflectionSet_rightShelfSol_rightDihedral_iff_of_odd {n : ℕ} (hn : Odd n)
    (κ : RightDihedral n → RightDihedral n) :
    κ ∈ reflectionSet (rightShelfSol (RightDihedral n)) ↔ κ = id := by
  refine ⟨fun hκ ↦ funext fun x ↦ ?_, fun h ↦ h ▸ isReflection_id _⟩
  have h := (mem_reflectionSet_rightShelfSol_rightDihedral_iff n κ).mp hκ x.toZMod x.toZMod
  simp only [Function.comp_apply, RightDihedral.ofZMod_toZMod] at h
  rw [show 2 * x.toZMod - x.toZMod = x.toZMod by ring, ← two_mul] at h
  exact RightDihedral.ext
    ((by simpa using (ZMod.unitOfCoprime 2 hn.coprime_two_left).isUnit :
      IsUnit (2 : ZMod n)).mul_left_cancel h)

/-- For the infinite right dihedral quandle (`RightDihedral 0`), the identity map is the unique
reflection. -/
theorem mem_reflectionSet_rightShelfSol_rightDihedral_zero_iff
    (κ : RightDihedral 0 → RightDihedral 0) :
    κ ∈ reflectionSet (rightShelfSol (RightDihedral 0)) ↔ κ = id := by
  refine ⟨fun hκ ↦ funext fun x ↦ ?_, fun h ↦ h ▸ isReflection_id _⟩
  have h := (mem_reflectionSet_rightShelfSol_rightDihedral_iff 0 κ).mp hκ x.toZMod x.toZMod
  simp only [Function.comp_apply, RightDihedral.ofZMod_toZMod] at h
  rw [show 2 * x.toZMod - x.toZMod = x.toZMod by ring, ← two_mul] at h
  exact RightDihedral.ext (mul_left_cancel₀ (by decide : (2 : ZMod 0) ≠ 0) h)

private lemma zmod_eq_two_mul_or_sub_one (n : ℕ) (x : ZMod n) :
    (∃ a : ZMod n, x = 2 * a) ∨ (∃ a : ZMod n, x = 2 * a - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let z : ℤ := x
    rcases Int.even_or_odd z with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact Or.inl ⟨a, show z = 2 * a by omega⟩
    · let a' : ℤ := a + 1; exact Or.inr ⟨a', show z = 2 * a' - 1 by omega⟩
  · have : NeZero n := ⟨hn.ne'⟩
    rcases Nat.even_or_odd x.val with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact Or.inl ⟨(a : ZMod n), by rw [← ZMod.natCast_zmod_val x, ha]; push_cast; ring⟩
    · exact Or.inr
        ⟨((a + 1 : ℕ) : ZMod n), by rw [← ZMod.natCast_zmod_val x, ha]; push_cast; ring⟩

/-- Characterization of reflections for `RightDihedral n` when $n$ is even, via the values at
$0$ and $1$ and the even/odd coset formulas. -/
theorem mem_reflectionSet_rightShelfSol_rightDihedral_iff_of_even {n : ℕ} (_hn : Even n)
    (κ : RightDihedral n → RightDihedral n) :
    κ ∈ reflectionSet (rightShelfSol (RightDihedral n)) ↔
      2 * (RightDihedral.toZMod ∘ κ ∘ RightDihedral.ofZMod) 0 = 0 ∧
      2 * ((RightDihedral.toZMod ∘ κ ∘ RightDihedral.ofZMod) 1 - 1) = 0 ∧
      ∀ y : ZMod n,
        (RightDihedral.toZMod ∘ κ ∘ RightDihedral.ofZMod) (2 * y) =
          2 * y - (RightDihedral.toZMod ∘ κ ∘ RightDihedral.ofZMod) 0 ∧
        (RightDihedral.toZMod ∘ κ ∘ RightDihedral.ofZMod) (2 * y - 1) =
          2 * y - (RightDihedral.toZMod ∘ κ ∘ RightDihedral.ofZMod) 1 := by
  let κ' : ZMod n → ZMod n := RightDihedral.toZMod ∘ κ ∘ RightDihedral.ofZMod
  change κ ∈ reflectionSet (rightShelfSol (RightDihedral n)) ↔
    2 * κ' 0 = 0 ∧ 2 * (κ' 1 - 1) = 0 ∧ ∀ y : ZMod n, κ' (2 * y) = 2 * y - κ' 0 ∧
      κ' (2 * y - 1) = 2 * y - κ' 1
  rw [mem_reflectionSet_rightShelfSol_rightDihedral_iff]
  change (∀ x y : ZMod n, κ' x + κ' (2 * y - x) = 2 * y) ↔ _
  constructor
  · intro h
    refine ⟨by simpa only [mul_zero, sub_zero, ← two_mul] using h 0 0, ?_,
      fun y ↦ ⟨eq_sub_of_add_eq' (by simpa only [sub_zero] using h 0 y),
        eq_sub_of_add_eq' (h 1 y)⟩⟩
    have h11 := h 1 1; rw [show (2 : ZMod n) * 1 - 1 = 1 by ring] at h11
    calc 2 * (κ' 1 - 1) = (κ' 1 + κ' 1) - 2 := by ring
      _ = 0 := by rw [h11]; ring
  · rintro ⟨h0, h1, hcos⟩ x y
    rcases zmod_eq_two_mul_or_sub_one n x with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [show 2 * y - 2 * a = 2 * (y - a) by ring, (hcos a).1, (hcos (y - a)).1]
      calc (2 * a - κ' 0) + (2 * (y - a) - κ' 0) = 2 * y - 2 * κ' 0 := by ring
        _ = 2 * y := by rw [h0, sub_zero]
    · rw [show 2 * y - (2 * a - 1) = 2 * (y - a + 1) - 1 by ring, (hcos a).2,
        (hcos (y - a + 1)).2]
      calc (2 * a - κ' 1) + (2 * (y - a + 1) - κ' 1) = 2 * y - 2 * (κ' 1 - 1) := by ring
        _ = 2 * y := by rw [h1, sub_zero]

/-- Explicit reflection on `RightDihedral n` parameterized by values at `0` and `1`:
maps `2y` to `2y - a₀` and `2y - 1` to `2y - a₁`. -/
def rightDihedralRefl (n : ℕ) (a₀ a₁ : ZMod n) (x : RightDihedral n) : RightDihedral n :=
  RightDihedral.ofZMod (if Even x.toZMod.val then x.toZMod - a₀ else x.toZMod + 1 - a₁)

lemma rightDihedralRefl_def (n : ℕ) (a₀ a₁ : ZMod n) (x : RightDihedral n) :
    rightDihedralRefl n a₀ a₁ x =
      RightDihedral.ofZMod (if Even x.toZMod.val then x.toZMod - a₀ else x.toZMod + 1 - a₁) := rfl

@[simp, grind =] lemma rightDihedralRefl_apply (n : ℕ) (a₀ a₁ : ZMod n) (x : RightDihedral n) :
    rightDihedralRefl n a₀ a₁ x =
      RightDihedral.ofZMod (if Even x.toZMod.val then x.toZMod - a₀ else x.toZMod + 1 - a₁) := rfl

@[simp, grind =] lemma toZMod_rightDihedralRefl (n : ℕ) (a₀ a₁ : ZMod n) (x : RightDihedral n) :
    (rightDihedralRefl n a₀ a₁ x).toZMod =
      if Even x.toZMod.val then x.toZMod - a₀ else x.toZMod + 1 - a₁ := rfl

private lemma even_val_two_mul_of_even_pos {n : ℕ} (hn : Even n) (hn0 : 0 < n) (y : ZMod n) :
    Even (2 * y).val := by
  have : NeZero n := ⟨hn0.ne'⟩
  have hy : (2 * y).val = (2 * y.val) % n := by
    rw [show (2 * y : ZMod n) = ((2 * y.val : ℕ) : ZMod n) by
      push_cast; rw [ZMod.natCast_zmod_val]]
    exact ZMod.val_natCast n (2 * y.val)
  obtain ⟨m, rfl⟩ := hn
  rw [hy, Nat.even_iff, Nat.mod_mod_of_dvd _ ⟨m, by omega⟩]; omega

private lemma not_even_val_two_mul_sub_one_of_even_pos {n : ℕ} (hn : Even n) (hn0 : 0 < n)
    (y : ZMod n) : ¬ Even (2 * y - 1).val := by
  have : NeZero n := ⟨hn0.ne'⟩
  have h1lt : 1 < n := by obtain ⟨m, rfl⟩ := hn; omega
  have hval : ((2 * y - 1).val + 1) % n = (2 * y).val := by
    have h := congr_arg ZMod.val (sub_add_cancel (2 * y) 1)
    rwa [ZMod.val_add, ZMod.val_one'' (by omega)] at h
  have hdvd : 2 ∣ n := by obtain ⟨m, rfl⟩ := hn; exact ⟨m, by omega⟩
  have hev := Nat.even_iff.mp (even_val_two_mul_of_even_pos hn hn0 y)
  rw [← hval, Nat.mod_mod_of_dvd _ hdvd] at hev
  intro hodd; have := Nat.even_iff.mp hodd; omega

/-- For even $n > 0$, `2 * c = 0` in `ZMod n` iff $c = 0$ or $c = n / 2$. -/
theorem two_mul_eq_zero_iff_of_even_pos {n : ℕ} (hn : Even n) (hn0 : 0 < n) (c : ZMod n) :
    2 * c = 0 ↔ c = 0 ∨ c = ((n / 2 : ℕ) : ZMod n) := by
  have : NeZero n := ⟨hn0.ne'⟩
  obtain ⟨m, rfl⟩ := hn
  have hm0 : 0 < m := by omega
  rw [show (m + m) / 2 = m by omega]
  constructor
  · intro hc
    have hnat : ((2 * c.val : ℕ) : ZMod (m + m)) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val, hc]
    obtain ⟨k, hk⟩ := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
      (by simpa only [two_mul] using (ZMod.natCast_eq_zero_iff (2 * c.val) (m + m)).mp hnat)
    have hlt : c.val < m + m := ZMod.val_lt c
    have hklt : k < 2 := by
      by_contra hk2; have := Nat.mul_le_mul_left m (Nat.le_of_not_lt hk2); omega
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact Or.inl (by rw [← ZMod.natCast_zmod_val c, hk]; simp)
    · exact Or.inr (by rw [← ZMod.natCast_zmod_val c, hk, mul_one])
  · rintro (rfl | rfl)
    · simp
    · rw [← Nat.cast_two, ← Nat.cast_mul, show 2 * m = m + m by omega]
      exact ZMod.natCast_self (m + m)

private lemma two_mul_sub_one_eq_zero_iff_of_even_pos {n : ℕ} (hn : Even n) (hn0 : 0 < n)
    (c : ZMod n) :
    2 * (c - 1) = 0 ↔ c = 1 ∨ c = ((n / 2 : ℕ) : ZMod n) + 1 := by
  rw [two_mul_eq_zero_iff_of_even_pos hn hn0 (c - 1)]; simp only [sub_eq_iff_eq_add, zero_add]

private lemma rightDihedralRefl_zero {n : ℕ} (a₀ a₁ : ZMod n) (h2a₀ : 2 * a₀ = 0) :
    (rightDihedralRefl n a₀ a₁ (RightDihedral.ofZMod 0)).toZMod = a₀ := by
  rw [toZMod_rightDihedralRefl, RightDihedral.toZMod_ofZMod, ZMod.val_zero,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨0, rfl⟩ h]
  calc 0 - a₀ = 2 * a₀ - a₀ := by rw [h2a₀]
    _ = a₀ := by ring

private lemma rightDihedralRefl_one {n : ℕ} (hn1 : n ≠ 1) (a₀ a₁ : ZMod n)
    (h2a₁ : 2 * (a₁ - 1) = 0) :
    (rightDihedralRefl n a₀ a₁ (RightDihedral.ofZMod 1)).toZMod = a₁ := by
  rw [toZMod_rightDihedralRefl, RightDihedral.toZMod_ofZMod, ZMod.val_one'' hn1,
    ite_eq_right_iff.mpr fun h ↦ absurd h Nat.not_even_one]
  calc (1 : ZMod n) + 1 - a₁ = a₁ - 2 * (a₁ - 1) := by ring
    _ = a₁ := by rw [h2a₁, sub_zero]

/-- Complete explicit 4-reflection parameterization for finite even dihedral quandles (`Even n`,
`0 < n`): reflections are precisely `rightDihedralRefl n a₀ a₁` with $a_0 \in \{0, n/2\}$ and
$a_1 \in \{1, n/2 + 1\}$. -/
theorem mem_reflectionSet_rightShelfSol_rightDihedral_iff_exists_of_even_pos {n : ℕ}
    (hn : Even n) (hn0 : 0 < n) (κ : RightDihedral n → RightDihedral n) :
    κ ∈ reflectionSet (rightShelfSol (RightDihedral n)) ↔
      ∃ a₀ ∈ ({0, ((n / 2 : ℕ) : ZMod n)} : Set (ZMod n)),
        ∃ a₁ ∈ ({1, ((n / 2 : ℕ) : ZMod n) + 1} : Set (ZMod n)),
          κ = rightDihedralRefl n a₀ a₁ := by
  have : NeZero n := ⟨hn0.ne'⟩
  have hn1 : n ≠ 1 := by obtain ⟨m, rfl⟩ := hn; omega
  constructor
  · intro hκ
    rcases (mem_reflectionSet_rightShelfSol_rightDihedral_iff_of_even hn κ).mp hκ with
      ⟨h0, h1, hcos⟩
    let a₀ : ZMod n := (κ (RightDihedral.ofZMod 0)).toZMod
    let a₁ : ZMod n := (κ (RightDihedral.ofZMod 1)).toZMod
    refine ⟨a₀, (two_mul_eq_zero_iff_of_even_pos hn hn0 a₀).mp h0,
      a₁, (two_mul_sub_one_eq_zero_iff_of_even_pos hn hn0 a₁).mp h1,
      funext fun x ↦ RightDihedral.ext ?_⟩
    rw [toZMod_rightDihedralRefl]
    by_cases hx : Even x.toZMod.val
    · obtain ⟨k, hk⟩ := hx
      have hxk : x.toZMod = 2 * (k : ZMod n) := by
        rw [← ZMod.natCast_zmod_val x.toZMod, hk]; push_cast; ring
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨k, hk⟩ h, hxk]
      have hx' : x = RightDihedral.ofZMod (2 * (k : ZMod n)) := RightDihedral.ext hxk
      conv_lhs => rw [hx']
      exact (hcos (k : ZMod n)).1
    · have hodd : x.toZMod.val % 2 = 1 := Nat.mod_two_ne_zero.mp fun hm ↦ hx (Nat.even_iff.mpr hm)
      let k : ℕ := x.toZMod.val / 2
      have hxk : x.toZMod = 2 * ((k + 1 : ℕ) : ZMod n) - 1 := by
        rw [← ZMod.natCast_zmod_val x.toZMod, show x.toZMod.val = 2 * k + 1 by omega]
        push_cast; ring
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx,
        show x.toZMod + 1 = 2 * ((k + 1 : ℕ) : ZMod n) by rw [hxk]; ring]
      have hx' : x = RightDihedral.ofZMod (2 * ((k + 1 : ℕ) : ZMod n) - 1) :=
        RightDihedral.ext hxk
      conv_lhs => rw [hx']
      exact (hcos ((k + 1 : ℕ) : ZMod n)).2
  · rintro ⟨a₀, ha₀, a₁, ha₁, rfl⟩
    rw [mem_reflectionSet_rightShelfSol_rightDihedral_iff_of_even hn]
    have h2a₀ := (two_mul_eq_zero_iff_of_even_pos hn hn0 a₀).mpr ha₀
    have h2a₁ := (two_mul_sub_one_eq_zero_iff_of_even_pos hn hn0 a₁).mpr ha₁
    have hk0 := rightDihedralRefl_zero a₀ a₁ h2a₀
    have hk1 := rightDihedralRefl_one hn1 a₀ a₁ h2a₁
    refine ⟨by simpa only [Function.comp_apply, hk0] using h2a₀,
      by simpa only [Function.comp_apply, hk1] using h2a₁, fun y ↦ ⟨?_, ?_⟩⟩
    · dsimp only [Function.comp_apply]
      rw [toZMod_rightDihedralRefl, RightDihedral.toZMod_ofZMod,
        ite_eq_left_iff.mpr fun h ↦ absurd (even_val_two_mul_of_even_pos hn hn0 y) h, hk0]
    · dsimp only [Function.comp_apply]
      rw [toZMod_rightDihedralRefl, RightDihedral.toZMod_ofZMod,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_even_val_two_mul_sub_one_of_even_pos hn hn0 y),
        hk1]
      ring

/-- Injectivity of the 4-element reflection parameterization on `{0, n/2} × {1, n/2 + 1}` for
even $n > 0$. -/
theorem rightDihedralRefl_injOn_of_even_pos {n : ℕ} (hn : Even n) (hn0 : 0 < n)
    {a₀ b₀ a₁ b₁ : ZMod n}
    (ha₀ : a₀ ∈ ({0, ((n / 2 : ℕ) : ZMod n)} : Set (ZMod n)))
    (hb₀ : b₀ ∈ ({0, ((n / 2 : ℕ) : ZMod n)} : Set (ZMod n)))
    (ha₁ : a₁ ∈ ({1, ((n / 2 : ℕ) : ZMod n) + 1} : Set (ZMod n)))
    (hb₁ : b₁ ∈ ({1, ((n / 2 : ℕ) : ZMod n) + 1} : Set (ZMod n)))
    (heq : rightDihedralRefl n a₀ a₁ = rightDihedralRefl n b₀ b₁) :
    a₀ = b₀ ∧ a₁ = b₁ := by
  have hn1 : n ≠ 1 := by obtain ⟨m, rfl⟩ := hn; omega
  have h0' := congr_arg (fun f ↦ (f (RightDihedral.ofZMod 0)).toZMod) heq
  have h1' := congr_arg (fun f ↦ (f (RightDihedral.ofZMod 1)).toZMod) heq
  rw [rightDihedralRefl_zero a₀ a₁ ((two_mul_eq_zero_iff_of_even_pos hn hn0 a₀).mpr ha₀),
    rightDihedralRefl_zero b₀ b₁ ((two_mul_eq_zero_iff_of_even_pos hn hn0 b₀).mpr hb₀)] at h0'
  rw [rightDihedralRefl_one hn1 a₀ a₁ ((two_mul_sub_one_eq_zero_iff_of_even_pos hn hn0 a₁).mpr ha₁),
    rightDihedralRefl_one hn1 b₀ b₁
      ((two_mul_sub_one_eq_zero_iff_of_even_pos hn hn0 b₁).mpr hb₁)] at h1'
  exact ⟨h0', h1'⟩

/-- Distinctness of the parameter choices `0 ≠ n / 2` and `1 ≠ n / 2 + 1` in `ZMod n` for even
$n > 0$. -/
theorem zero_ne_half_and_one_ne_half_add_one_of_even_pos {n : ℕ} (hn : Even n) (hn0 : 0 < n) :
    (0 : ZMod n) ≠ ((n / 2 : ℕ) : ZMod n) ∧ (1 : ZMod n) ≠ ((n / 2 : ℕ) : ZMod n) + 1 := by
  have : NeZero n := ⟨hn0.ne'⟩
  obtain ⟨m, rfl⟩ := hn
  have hm0 : 0 < m := by omega
  rw [show (m + m) / 2 = m by omega]
  have h0 : (0 : ZMod (m + m)) ≠ (m : ZMod (m + m)) := fun h ↦ by
    have hval := congr_arg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega : m < m + m)] at hval; omega
  exact ⟨h0, fun h ↦ h0 (add_left_cancel (a := (1 : ZMod (m + m))) (by simpa using h))⟩

end RightDihedralExample

/-! ### Right Multiplications, Center of `RMlt`, and `RightCyclicRack` -/

section RightMultiplications

/-- Every right multiplication `rightMul a` is unconditionally a right shelf endomorphism. -/
theorem rightMul_map_actR {S : Type*} [RightShelf S] (a x y : S) :
    rightMul a (x ◁ y) = rightMul a x ◁ rightMul a y :=
  (rightMul a).map_actR x y

/-- Equivalence between commutation of right multiplications and self-conjugation of right
multiplications on any right shelf `S`. -/
theorem rightMul_comm_iff_self_rightMul {S : Type*} [RightShelf S] (a : S) :
    (∀ x y : S, (y ◁ x) ◁ a = (y ◁ a) ◁ x) ↔
      (∀ x y : S, (y ◁ a) ◁ (x ◁ a) = (y ◁ a) ◁ x) := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · rw [← RightShelf.self_distribR]; exact h x y
  · rw [RightShelf.self_distribR]; exact h x y

/-- Equivalence between `IsReflection (rightShelfSol S) (rightMul a)` and commutation of
`rightMul a` with every `rightMul x`. -/
theorem isReflection_rightShelfSol_rightMul_iff_comm {S : Type*} [RightShelf S] (a : S) :
    IsReflection (rightShelfSol S) (rightMul a) ↔ ∀ x y : S, (y ◁ x) ◁ a = (y ◁ a) ◁ x := by
  rw [isReflection_rightShelfSol_iff]
  refine ⟨fun ⟨hQ, _⟩ x y ↦ by simpa only [rightMul_apply] using hQ x y, fun hcomm ↦ ?_⟩
  refine ⟨fun x y ↦ by simpa only [rightMul_apply] using hcomm x y, fun u v ↦ ?_⟩
  simpa only [rightMul_apply] using ((rightMul_comm_iff_self_rightMul a).mp hcomm) (v ◁ u) u

/-- Equivalence between `IsReflection (rightShelfSol S) (rightMul a)` and self-conjugation
$(y \triangleleft a) \triangleleft (x \triangleleft a) = (y \triangleleft a) \triangleleft x$ on
any right shelf `S`. -/
theorem isReflection_rightShelfSol_rightMul_iff_self {S : Type*} [RightShelf S] (a : S) :
    IsReflection (rightShelfSol S) (rightMul a) ↔
      ∀ x y : S, (y ◁ a) ◁ (x ◁ a) = (y ◁ a) ◁ x :=
  (isReflection_rightShelfSol_rightMul_iff_comm a).trans (rightMul_comm_iff_self_rightMul a)

/-- Three-way `List.TFAE` formulation for right multiplication reflections on a right shelf `S`. -/
theorem rightMul_isReflection_tfae {S : Type*} [RightShelf S] (a : S) :
    List.TFAE
      [IsReflection (rightShelfSol S) (rightMul a),
       ∀ x y : S, (y ◁ x) ◁ a = (y ◁ a) ◁ x,
       ∀ x y : S, (y ◁ a) ◁ (x ◁ a) = (y ◁ a) ◁ x] := by
  tfae_have 1 ↔ 2 := isReflection_rightShelfSol_rightMul_iff_comm a
  tfae_have 2 ↔ 3 := rightMul_comm_iff_self_rightMul a
  tfae_finish

/-- Monoid-endomorphism form of the three-way characterization for `rightMul a` in `S →◁ S`. -/
theorem isReflection_rightShelfSol_rightMul_iff_hom {S : Type*} [RightShelf S] (a : S) :
    IsReflection (rightShelfSol S) (rightMul a) ↔
      (∀ x : S, rightMul a * rightMul x = rightMul x * rightMul a) ∧
      (∀ x : S, rightMul (rightMul a x) * rightMul a = rightMul x * rightMul a) := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩, fun ⟨h, _⟩ ↦ ?_⟩
  · ext y; exact (isReflection_rightShelfSol_rightMul_iff_comm a).mp h x y
  · ext y; exact (isReflection_rightShelfSol_rightMul_iff_self a).mp h x y
  · exact (isReflection_rightShelfSol_rightMul_iff_comm a).mpr fun x y ↦
      congr_arg (fun f : S →◁ S ↦ f y) (h x)

private lemma commute_closure_left {G : Type*} [Group G] {S : Set G} {a u : G}
    (hu : u ∈ Subgroup.closure S) (h : ∀ s ∈ S, s * a = a * s) : u * a = a * u := by
  induction hu using Subgroup.closure_induction with
  | mem v hv => exact h v hv
  | one => simp
  | mul v w _ _ ihv ihw => rw [mul_assoc, ihw, ← mul_assoc, ihv, mul_assoc]
  | inv v _ ihv =>
    calc v⁻¹ * a = v⁻¹ * (a * v) * v⁻¹ := by simp [mul_assoc]
      _ = v⁻¹ * (v * a) * v⁻¹ := by rw [ihv]
      _ = a * v⁻¹ := by simp [← mul_assoc]

/-- Every element in the center of `RMlt(R, ◁)` provides a reflection for `rightShelfSol R`. -/
theorem mem_reflectionSet_rightShelfSol_of_mem_center_rmlt {R : Type*} [RightRack R]
    {g : RightRack.rmltSubgroup R} (hg : g ∈ Subgroup.center (RightRack.rmltSubgroup R)) :
    (g.1 : R → R) ∈ reflectionSet (rightShelfSol R) := by
  rw [mem_reflectionSet_rightShelfSol_iff_of_rightRack]
  have hcomm : ∀ x : R, g.1 * RightRack.innerAutR x = RightRack.innerAutR x * g.1 := fun x ↦
    (congr_arg Subtype.val (Subgroup.mem_center_iff.mp hg
      ⟨RightRack.innerAutR x, RightRack.innerAutR_mem_rmltSubgroup x⟩)).symm
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · simpa only [RightShelfEquiv.mul_apply, RightRack.innerAutR_apply] using
      congr_arg (fun α : R ≃◁ R ↦ α y) (hcomm x)
  · have hconj : RightRack.innerAutR (g.1 y) = RightRack.innerAutR y := by
      rw [← RightRack.conj_innerAutR g.1 y, hcomm y, mul_assoc, mul_inv_cancel, mul_one]
    simpa only [RightRack.innerAutR_apply] using congr_arg (fun α : R ≃◁ R ↦ α (g.1 x)) hconj

/-- For a right rack `R`, `rightMul a` is a reflection for `rightShelfSol R` iff
`innerAutR a` belongs to the center of `RMlt(R, ◁)`. -/
theorem isReflection_rightShelfSol_rightMul_iff_mem_center_rmlt {R : Type*} [RightRack R]
    (a : R) :
    IsReflection (rightShelfSol R) (rightMul a) ↔
      (⟨RightRack.innerAutR a, RightRack.innerAutR_mem_rmltSubgroup a⟩ :
        RightRack.rmltSubgroup R) ∈ Subgroup.center (RightRack.rmltSubgroup R) := by
  refine ⟨fun ha ↦ Subgroup.mem_center_iff.mpr fun ⟨u, hu⟩ ↦ Subtype.ext ?_,
    fun hc ↦ mem_reflectionSet_rightShelfSol_of_mem_center_rmlt hc⟩
  have hcomm := (isReflection_rightShelfSol_rightMul_iff_comm a).mp ha
  exact commute_closure_left hu fun v hv ↦ by
    obtain ⟨x, rfl⟩ := hv; ext y; exact (hcomm x y).symm

/-- If `RMlt(R, ◁)` is abelian, every element of `RMlt(R, ◁)` is a reflection for
`rightShelfSol R`. -/
theorem mem_reflectionSet_rightShelfSol_of_abelian_rmlt {R : Type*} [RightRack R]
    (hcomm : ∀ g h : RightRack.rmltSubgroup R, g * h = h * g) (g : RightRack.rmltSubgroup R) :
    (g.1 : R → R) ∈ reflectionSet (rightShelfSol R) :=
  mem_reflectionSet_rightShelfSol_of_mem_center_rmlt (Subgroup.mem_center_iff.mpr fun h ↦ hcomm h g)

/-- If `RMlt(R, ◁)` is abelian, every right multiplication `rightMul a` is a reflection for
`rightShelfSol R`. -/
theorem rightMul_mem_reflectionSet_of_abelian_rmlt {R : Type*} [RightRack R]
    (hcomm : ∀ g h : RightRack.rmltSubgroup R, g * h = h * g) (a : R) :
    (rightMul a : R → R) ∈ reflectionSet (rightShelfSol R) :=
  mem_reflectionSet_rightShelfSol_of_abelian_rmlt hcomm
    ⟨RightRack.innerAutR a, RightRack.innerAutR_mem_rmltSubgroup a⟩

/-- The right multiplication group `RMlt(RightCyclicRack n)` is abelian for every
$n \in \mathbb{N}$. -/
theorem rmltSubgroup_comm_rightCyclicRack (n : ℕ)
    (g h : RightRack.rmltSubgroup (RightCyclicRack n)) : g * h = h * g := by
  rcases g with ⟨g, hg⟩; rcases h with ⟨h, hh⟩; apply Subtype.ext
  refine commute_closure_left hg fun u hu ↦ (commute_closure_left hh fun v hv ↦ ?_).symm
  obtain ⟨x, rfl⟩ := hu; obtain ⟨y, rfl⟩ := hv; exact RightCyclicRack.innerAutR_comm n y x

/-- Every right multiplication of `RightCyclicRack n` ($n \in \mathbb{N}$) is a reflection for
`rightShelfSol (RightCyclicRack n)`. -/
theorem rightMul_mem_reflectionSet_rightCyclicRack (n : ℕ) (a : RightCyclicRack n) :
    (rightMul a : RightCyclicRack n → RightCyclicRack n) ∈
      reflectionSet (rightShelfSol (RightCyclicRack n)) :=
  rightMul_mem_reflectionSet_of_abelian_rmlt (rmltSubgroup_comm_rightCyclicRack n) a

/-- Every element of `RMlt(RightCyclicRack n)` ($n \in \mathbb{N}$) is a reflection for
`rightShelfSol (RightCyclicRack n)`. -/
theorem rmlt_mem_reflectionSet_rightCyclicRack (n : ℕ)
    (g : RightRack.rmltSubgroup (RightCyclicRack n)) :
    (g.1 : RightCyclicRack n → RightCyclicRack n) ∈
      reflectionSet (rightShelfSol (RightCyclicRack n)) :=
  mem_reflectionSet_rightShelfSol_of_abelian_rmlt (rmltSubgroup_comm_rightCyclicRack n) g

end RightMultiplications

/-! ### Idempotent Right Non-Degenerate Solutions -/

section IdempotentRightNondegenerate
variable {X : Type*}

/-- For an idempotent right non-degenerate solution, the unique $\rho$-invariant reflection is the
identity map $\mathrm{id}_X$. -/
theorem isReflection_iff_eq_id_of_idempotent_rightNondegenerate {r : X × X → X × X}
    (hid : IsIdempotentYBESolution r) (hr : IsRightNondegenerate r)
    {κ : X → X} (hrho : IsRhoInvariant r κ) :
    IsReflection r κ ↔ κ = id := by
  refine ⟨fun hκ ↦ funext fun x ↦ ?_, fun h ↦ h ▸ isReflection_id r⟩
  have hQ := (isReflection_rnd_forward ⟨hid.1, hr⟩ hrho hκ).1
  simpa only [id_eq, rightDerivedOp_eq_of_idempotent hid hr] using hQ x x

end IdempotentRightNondegenerate

end Papers.arxiv_2405_19105
