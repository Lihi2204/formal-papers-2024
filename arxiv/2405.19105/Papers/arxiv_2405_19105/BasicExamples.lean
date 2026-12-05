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

public import Papers.arxiv_2405_19105.Derived
public import Mathlib.Data.ZMod.Basic

import Mathlib.GroupTheory.Perm.Fin

/-!
# Basic Examples of Reflections, Shelves, Racks, and Quandles

This module formalizes the foundational examples from Sections 1.1 and 1.2 of Andrea Albano,
Marzia Mazzotta, and Paola Stefanelli, *Reflections to set-theoretic solutions of the Yang-Baxter
equation* (`arXiv:2405.19105`): elementary reflections for the identity, constant, and projection
solutions; Lyubashenko solutions and their reflections; the three-element involutive example
(`ex_123`) together with its non-$\lambda$-centralizing and non-$\rho$-invariant reflections; and
canonical shelf, rack, and quandle families (constant and idempotent left shelves, the order-6
shelf, permutation racks, cyclic racks, conjugation-invariant subsets, dihedral quandles, and the
right-sided dihedral quandle and cyclic rack used in Section 3). All results are proved under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2405.19105».isReflection_id_sol`,
  `Papers.«arxiv-2405.19105».constSol`, `Papers.«arxiv-2405.19105».isReflection_constSol_iff`,
  `Papers.«arxiv-2405.19105».leftProjSol`, `Papers.«arxiv-2405.19105».isReflection_leftProjSol_iff`,
  `Papers.«arxiv-2405.19105».rightProjSol`,
  `Papers.«arxiv-2405.19105».isReflection_rightProjSol_iff`:
  elementary idempotent and identity solution reflection examples and flip-duality separation.
- `Papers.«arxiv-2405.19105».lyubashenkoSol`,
  `Papers.«arxiv-2405.19105».isYBESolution_lyubashenkoSol`,
  `Papers.«arxiv-2405.19105».isReflection_lyubashenkoSol_iff`,
  `Papers.«arxiv-2405.19105».isNondegenerateYBESolution_lyubashenkoSol`,
  `Papers.«arxiv-2405.19105».isInvolutiveYBESolution_lyubashenkoSol_inv`:
  Lyubashenko solutions and characterization of their reflections.
- `Papers.«arxiv-2405.19105».ex123Map`, `Papers.«arxiv-2405.19105».ex123Sol`,
  `Papers.«arxiv-2405.19105».isReflection_ex123Sol_iff`,
  `Papers.«arxiv-2405.19105».isInvolutiveReflection_ex123Sol_iff`:
  complete classification of the five reflections (and two involutive reflections) on `Fin 3`,
  together with witnesses failing $\lambda$-centralizing (`![0, 0, 2]`) and $\rho$-invariance
  (`![2, 2, 2]`).
- `Papers.«arxiv-2405.19105».ConstLeftShelf`, `Papers.«arxiv-2405.19105».IdempLeftShelf`,
  `Papers.«arxiv-2405.19105».ZModSixShelf`: left shelf examples (`ex_shelf`).
- `Papers.«arxiv-2405.19105».PermRack`, `Papers.«arxiv-2405.19105».CyclicRack`,
  `Papers.«arxiv-2405.19105».ConjSubset`, `Papers.«arxiv-2405.19105».RightDihedral`,
  `Papers.«arxiv-2405.19105».RightCyclicRack`: rack and quandle examples (and right-sided
  counterparts for Section 3).

## Source correspondence

- `\label{exs_riflessioni}` (1)--(4) and flip remark: `isReflection_id_sol`, `constSol`,
  `leftProjSol`, `rightProjSol`, `leftProjSol_eq_swap_comp_rightProjSol_comp_swap`,
  `exists_isReflection_leftProjSol_not_isReflection_rightProjSol`.
- `\label{ex:fg}`: `lyubashenkoSol`, `isYBESolution_lyubashenkoSol`,
  `isReflection_lyubashenkoSol_iff`, `isNondegenerateYBESolution_lyubashenkoSol`,
  `isInvolutiveYBESolution_lyubashenkoSol_inv`, `isReflection_lyubashenkoSol_inv`.
- `\label{ex_123}` and remarks on $\lambda$-centralizing / $\rho$-invariant failure: `ex123Map`,
  `ex123Sol`, `isReflection_ex123Sol_iff`, `isInvolutiveReflection_ex123Sol_iff`,
  `not_isLambdaCentralizing_ex123Sol_k2`, `not_isRhoInvariant_ex123Sol_k5`.
- `\label{ex_shelf}` (1)--(3): `ConstLeftShelf`, `IdempLeftShelf`, `ZModSixShelf`.
- Section 1.2 Examples (1)--(4): `PermRack`, `CyclicRack`, `ConjSubset` (reusing `Quandle.Conj`),
  `Quandle.Dihedral` (reused), `RightDihedral`, `RightCyclicRack`.
-/

@[expose] public section

namespace Papers.arxiv_2405_19105

open YangBaxter
open scoped Quandles
open scoped Papers.arxiv_2405_19105

/-! ### Section 1.1: Elementary Reflections (`exs_riflessioni`) -/

section ElementaryReflections

/-- The identity map on $X \times X$ is a set-theoretic Yang--Baxter solution. -/
theorem isYBESolution_id (X : Type*) : IsYBESolution (id : X × X → X × X) :=
  (isYBESolution_iff_forall _).mpr fun _ _ _ ↦ rfl

/-- The identity map on $X \times X$ is an involutive Yang--Baxter solution. -/
theorem isInvolutiveYBESolution_id (X : Type*) :
    IsInvolutiveYBESolution (id : X × X → X × X) :=
  ⟨isYBESolution_id X, fun _ ↦ rfl⟩

/-- Any map $\kappa : X \to X$ is a reflection for $(X, \mathrm{id}_{X \times X})$
(`\label{exs_riflessioni}`, part 1). -/
theorem isReflection_id_sol {X : Type*} (κ : X → X) :
    IsReflection (id : X × X → X × X) κ :=
  (isReflection_iff_forall _ _).mpr fun _ _ ↦ rfl

/-- The constant map $r(x, y) = (c, c)$ on $X \times X$. -/
def constSol {X : Type*} (c : X) (_ : X × X) : X × X := (c, c)

lemma constSol_def {X : Type*} (c : X) (p : X × X) : constSol c p = (c, c) := rfl
@[simp, grind =] lemma constSol_apply {X : Type*} (c x y : X) : constSol c (x, y) = (c, c) := rfl
@[grind =] lemma ybeLeft_constSol {X : Type*} (c x y : X) : ybeLeft (constSol c) x y = c := rfl
@[grind =] lemma ybeRight_constSol {X : Type*} (c y x : X) : ybeRight (constSol c) y x = c := rfl

/-- The constant map $r(x, y) = (c, c)$ is an idempotent Yang--Baxter solution
(`\label{exs_riflessioni}`, part 2). -/
theorem isIdempotentYBESolution_constSol {X : Type*} (c : X) :
    IsIdempotentYBESolution (constSol c) :=
  ⟨(isYBESolution_iff_forall _).mpr fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- A map $\kappa : X \to X$ is a reflection for $r(x, y) = (c, c)$ iff $\kappa(c) = c$
(`\label{exs_riflessioni}`, part 2). -/
theorem isReflection_constSol_iff {X : Type*} (c : X) (κ : X → X) :
    IsReflection (constSol c) κ ↔ κ c = c := by
  rw [isReflection_iff_forall]
  refine ⟨fun h ↦ (congr_arg Prod.snd (h c c)).symm, fun hc x y ↦ ?_⟩
  simp only [constSol_apply, Prod.map_apply, id_eq, hc]

/-- The idempotent left non-degenerate map $r(x, y) = (y, y)$ on $X \times X$. -/
def leftProjSol {X : Type*} (p : X × X) : X × X := (p.2, p.2)

lemma leftProjSol_def {X : Type*} (p : X × X) : leftProjSol p = (p.2, p.2) := rfl
@[simp, grind =] lemma leftProjSol_apply {X : Type*} (x y : X) :
    leftProjSol (x, y) = (y, y) := rfl
@[grind =] lemma ybeLeft_leftProjSol {X : Type*} (x y : X) : ybeLeft leftProjSol x y = y := rfl
@[grind =] lemma ybeRight_leftProjSol {X : Type*} (y x : X) : ybeRight leftProjSol y x = y := rfl

/-- The map `leftProjSol` is an idempotent Yang--Baxter solution. -/
theorem isIdempotentYBESolution_leftProjSol (X : Type*) :
    IsIdempotentYBESolution (leftProjSol : X × X → X × X) :=
  ⟨(isYBESolution_iff_forall _).mpr fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- Every left translation $\lambda_x(y) = y$ of `leftProjSol` is bijective. -/
theorem isLeftNondegenerate_leftProjSol (X : Type*) :
    IsLeftNondegenerate (leftProjSol : X × X → X × X) :=
  fun _ ↦ Function.bijective_id

/-- The map `leftProjSol` is a left non-degenerate Yang--Baxter solution. -/
theorem isLeftNondegenerateYBESolution_leftProjSol (X : Type*) :
    IsLeftNondegenerateYBESolution (leftProjSol : X × X → X × X) :=
  ⟨(isIdempotentYBESolution_leftProjSol X).1, isLeftNondegenerate_leftProjSol X⟩

/-- A map $\kappa : X \to X$ is a reflection for $r(x, y) = (y, y)$ iff $\kappa^2 = \kappa$
(`\label{exs_riflessioni}`, part 3). -/
theorem isReflection_leftProjSol_iff {X : Type*} (κ : X → X) :
    IsReflection leftProjSol κ ↔ ∀ x : X, κ (κ x) = κ x := by
  rw [isReflection_iff_forall]
  refine ⟨fun h x ↦ congr_arg Prod.fst (h x x), fun hκ x y ↦ ?_⟩
  simp only [leftProjSol_apply, Prod.map_apply, id_eq, hκ y]

/-- The idempotent right non-degenerate map $s(x, y) = (x, x)$ on $X \times X$. -/
def rightProjSol {X : Type*} (p : X × X) : X × X := (p.1, p.1)

lemma rightProjSol_def {X : Type*} (p : X × X) : rightProjSol p = (p.1, p.1) := rfl
@[simp, grind =] lemma rightProjSol_apply {X : Type*} (x y : X) :
    rightProjSol (x, y) = (x, x) := rfl
@[grind =] lemma ybeLeft_rightProjSol {X : Type*} (x y : X) : ybeLeft rightProjSol x y = x := rfl
@[grind =] lemma ybeRight_rightProjSol {X : Type*} (y x : X) : ybeRight rightProjSol y x = x := rfl

/-- The map `rightProjSol` is an idempotent Yang--Baxter solution. -/
theorem isIdempotentYBESolution_rightProjSol (X : Type*) :
    IsIdempotentYBESolution (rightProjSol : X × X → X × X) :=
  ⟨(isYBESolution_iff_forall _).mpr fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- Every right translation $\rho_y(x) = x$ of `rightProjSol` is bijective. -/
theorem isRightNondegenerate_rightProjSol (X : Type*) :
    IsRightNondegenerate (rightProjSol : X × X → X × X) :=
  fun _ ↦ Function.bijective_id

/-- The map `rightProjSol` is a right non-degenerate Yang--Baxter solution. -/
theorem isRightNondegenerateYBESolution_rightProjSol (X : Type*) :
    IsRightNondegenerateYBESolution (rightProjSol : X × X → X × X) :=
  ⟨(isIdempotentYBESolution_rightProjSol X).1, isRightNondegenerate_rightProjSol X⟩

/-- The unique reflection for $s(x, y) = (x, x)$ is the identity map $\mathrm{id}_X$
(`\label{exs_riflessioni}`, part 4). -/
theorem isReflection_rightProjSol_iff {X : Type*} (κ : X → X) :
    IsReflection rightProjSol κ ↔ κ = id := by
  rw [isReflection_iff_forall]
  refine ⟨fun h ↦ funext fun x ↦ (congr_arg Prod.snd (h x x)).symm, fun h _ _ ↦ ?_⟩
  subst h; rfl

/-- Flip duality between `leftProjSol` and `rightProjSol`: `leftProjSol = flipSol rightProjSol`. -/
theorem leftProjSol_eq_flipSol_rightProjSol (X : Type*) :
    (leftProjSol : X × X → X × X) = flipSol rightProjSol := rfl

/-- Flip-conjugation relation $r = \tau \circ s \circ \tau$ between `leftProjSol` and
`rightProjSol`. -/
theorem leftProjSol_eq_swap_comp_rightProjSol_comp_swap (X : Type*) :
    (leftProjSol : X × X → X × X) = Prod.swap ∘ rightProjSol ∘ Prod.swap := rfl

/-- Every constant map is a reflection for `leftProjSol`. -/
theorem isReflection_leftProjSol_const {X : Type*} (c : X) :
    IsReflection leftProjSol (fun _ : X ↦ c) :=
  (isReflection_leftProjSol_iff _).mpr fun _ ↦ rfl

/-- Separation between reflections of `leftProjSol` and `id`: on any nontrivial set, `leftProjSol`
admits a reflection other than $\mathrm{id}_X$. -/
theorem exists_isReflection_leftProjSol_ne_id {X : Type*} [Nontrivial X] :
    ∃ κ : X → X, IsReflection leftProjSol κ ∧ κ ≠ id := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  exact ⟨fun _ ↦ a, isReflection_leftProjSol_const a, fun h ↦ hab (congr_fun h b)⟩

/-- Separation between reflections of `leftProjSol` and its flip conjugate `rightProjSol`. -/
theorem exists_isReflection_leftProjSol_not_isReflection_rightProjSol {X : Type*} [Nontrivial X] :
    ∃ κ : X → X, IsReflection leftProjSol κ ∧ ¬ IsReflection rightProjSol κ := by
  obtain ⟨κ, hleft, hne⟩ := exists_isReflection_leftProjSol_ne_id (X := X)
  exact ⟨κ, hleft, fun hright ↦ hne ((isReflection_rightProjSol_iff κ).mp hright)⟩

end ElementaryReflections

/-! ### Section 1.1: Lyubashenko Solutions (`ex:fg`) -/

section Lyubashenko

/-- Lyubashenko map $r(x, y) = (f(y), g(x))$ determined by two maps $f, g : X \to X$. -/
def lyubashenkoSol {X : Type*} (f g : X → X) (p : X × X) : X × X := (f p.2, g p.1)

lemma lyubashenkoSol_def {X : Type*} (f g : X → X) (p : X × X) :
    lyubashenkoSol f g p = (f p.2, g p.1) := rfl
@[simp, grind =] lemma lyubashenkoSol_apply {X : Type*} (f g : X → X) (x y : X) :
    lyubashenkoSol f g (x, y) = (f y, g x) := rfl
@[grind =] lemma ybeLeft_lyubashenkoSol {X : Type*} (f g : X → X) (x y : X) :
    ybeLeft (lyubashenkoSol f g) x y = f y := rfl
@[grind =] lemma ybeRight_lyubashenkoSol {X : Type*} (f g : X → X) (y x : X) :
    ybeRight (lyubashenkoSol f g) y x = g x := rfl

/-- If $f \circ g = g \circ f$, then $r(x, y) = (f(y), g(x))$ is a set-theoretic Yang--Baxter
solution. -/
theorem isYBESolution_lyubashenkoSol {X : Type*} {f g : X → X} (hfg : f ∘ g = g ∘ f) :
    IsYBESolution (lyubashenkoSol f g) := by
  refine (isYBESolution_iff_forall _).mpr fun x y z ↦ ?_
  simp only [map12_apply, map23_apply, lyubashenkoSol_apply, Prod.mk.injEq, true_and, and_true]
  exact (congr_fun hfg y).symm

/-- A map $\kappa : X \to X$ is a reflection for `lyubashenkoSol f g` (when $f \circ g = g \circ f$)
if and only if $\kappa \circ (f \circ g) = (f \circ g) \circ \kappa$ (without requiring bijectivity
of $f$ or $g$). -/
theorem isReflection_lyubashenkoSol_iff {X : Type*} {f g : X → X} (hfg : f ∘ g = g ∘ f)
    (κ : X → X) :
    IsReflection (lyubashenkoSol f g) κ ↔ κ ∘ (f ∘ g) = (f ∘ g) ∘ κ := by
  rw [isReflection_iff_forall]
  constructor
  · intro h
    funext y
    have hsnd := congr_arg Prod.snd (h y y)
    simp only [lyubashenkoSol_apply, Prod.map_apply, id_eq] at hsnd
    change (κ ∘ (f ∘ g)) y = ((f ∘ g) ∘ κ) y
    rw [hfg]
    exact hsnd.symm
  · intro hκ x y
    simp only [lyubashenkoSol_apply, Prod.map_apply, id_eq]
    refine Prod.ext rfl ?_
    change ((g ∘ f) ∘ κ) y = (κ ∘ (g ∘ f)) y
    rw [← hfg]
    exact (congr_fun hκ y).symm

/-- For permutations $f, g \in \mathrm{Sym}_X$, `lyubashenkoSol f g` is bijective on
$X \times X$. -/
theorem bijective_lyubashenkoSol {X : Type*} (f g : Equiv.Perm X) :
    Function.Bijective (lyubashenkoSol (f : X → X) g) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun p ↦ (g.symm p.2, f.symm p.1), ?_, ?_⟩
  · intro ⟨x, y⟩; simp only [lyubashenkoSol_apply, Equiv.symm_apply_apply]
  · intro ⟨x, y⟩; simp only [lyubashenkoSol_apply, Equiv.apply_symm_apply]

private lemma perm_comp_eq_of_comm {X : Type*} {f g : Equiv.Perm X} (hfg : f * g = g * f) :
    (f : X → X) ∘ g = (g : X → X) ∘ f :=
  funext fun x ↦ by
    simpa only [Function.comp_apply, Equiv.Perm.mul_apply] using Equiv.Perm.congr_fun hfg x

/-- For commuting permutations $f, g \in \mathrm{Sym}_X$ (`f * g = g * f`), `lyubashenkoSol f g` is
a non-degenerate Yang--Baxter solution (`\label{ex:fg}`). -/
theorem isNondegenerateYBESolution_lyubashenkoSol {X : Type*} {f g : Equiv.Perm X}
    (hfg : f * g = g * f) :
    IsNondegenerateYBESolution (lyubashenkoSol (f : X → X) g) :=
  ⟨isYBESolution_lyubashenkoSol (perm_comp_eq_of_comm hfg),
    fun _ ↦ f.bijective, fun _ ↦ g.bijective⟩

/-- Reflection characterization for a bijective non-degenerate Lyubashenko solution
(`\label{ex:fg}`): $\kappa$ is a reflection iff $\kappa$ commutes with $f \circ g$. -/
theorem isReflection_lyubashenkoSol_perm_iff {X : Type*} {f g : Equiv.Perm X}
    (hfg : f * g = g * f) (κ : X → X) :
    IsReflection (lyubashenkoSol (f : X → X) g) κ ↔
      κ ∘ ((f : X → X) ∘ g) = ((f : X → X) ∘ g) ∘ κ :=
  isReflection_lyubashenkoSol_iff (perm_comp_eq_of_comm hfg) κ

/-- Characterization of when `lyubashenkoSol f g` for $f, g \in \mathrm{Sym}_X$ is involutive:
exactly when $g = f^{-1}$. -/
theorem isInvolutiveYBESolution_lyubashenkoSol_iff {X : Type*} (f g : Equiv.Perm X) :
    IsInvolutiveYBESolution (lyubashenkoSol (f : X → X) g) ↔ g = f⁻¹ := by
  constructor
  · intro ⟨_, hinv⟩
    ext x
    have hp := congr_arg Prod.fst (hinv (x, x))
    simp only [lyubashenkoSol_apply] at hp
    exact f.eq_symm_apply.mpr hp
  · rintro rfl
    have hfg' : (f : X → X) ∘ (f⁻¹ : Equiv.Perm X) = (f⁻¹ : Equiv.Perm X) ∘ (f : X → X) := by
      funext x
      change f (f.symm x) = f.symm (f x)
      rw [f.apply_symm_apply, f.symm_apply_apply]
    refine ⟨isYBESolution_lyubashenkoSol hfg', fun ⟨x, y⟩ ↦ ?_⟩
    change (f (f.symm x), f.symm (f y)) = (x, y)
    rw [f.apply_symm_apply, f.symm_apply_apply]

/-- For $f \in \mathrm{Sym}_X$, `lyubashenkoSol f f⁻¹` is an involutive Yang--Baxter solution. -/
theorem isInvolutiveYBESolution_lyubashenkoSol_inv {X : Type*} (f : Equiv.Perm X) :
    IsInvolutiveYBESolution (lyubashenkoSol (f : X → X) (f⁻¹ : Equiv.Perm X)) :=
  (isInvolutiveYBESolution_lyubashenkoSol_iff f f⁻¹).mpr rfl

/-- If $g = f^{-1}$ in $\mathrm{Sym}_X$, every map $\kappa : X \to X$ is a reflection for
`lyubashenkoSol f f⁻¹` (`\label{ex:fg}`). -/
theorem isReflection_lyubashenkoSol_inv {X : Type*} (f : Equiv.Perm X) (κ : X → X) :
    IsReflection (lyubashenkoSol (f : X → X) (f⁻¹ : Equiv.Perm X)) κ := by
  have hcomm : f * f⁻¹ = f⁻¹ * f := by rw [mul_inv_cancel, inv_mul_cancel]
  rw [isReflection_lyubashenkoSol_perm_iff hcomm]
  have hfg : (f : X → X) ∘ (f⁻¹ : Equiv.Perm X) = id := funext f.apply_symm_apply
  rw [hfg, Function.comp_id, Function.id_comp]

end Lyubashenko

/-! ### Section 1.1: Three-Element Involutive Example (`ex_123`) -/

section Ex123

/-- Family of permutations $f_x \in \mathrm{Sym}(\mathrm{Fin}\ 3)$ from `\label{ex_123}`, where
$0, 1, 2 \in \mathrm{Fin}\ 3$ represent $1, 2, 3$ in the paper: $f_0 = f_1 = \mathrm{id}$ and
$f_2 = (0\ 1)$. -/
def ex123Map : Fin 3 → Equiv.Perm (Fin 3)
  | 0 => 1
  | 1 => 1
  | 2 => Equiv.swap 0 1

@[simp, grind =] lemma ex123Map_zero : ex123Map 0 = 1 := rfl
@[simp, grind =] lemma ex123Map_one : ex123Map 1 = 1 := rfl
@[simp, grind =] lemma ex123Map_two : ex123Map 2 = Equiv.swap 0 1 := rfl

/-- The three-element solution $r(x, y) = (f_x(y), f_y(x))$ on `Fin 3` (`\label{ex_123}`). -/
def ex123Sol (p : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  (ex123Map p.1 p.2, ex123Map p.2 p.1)

lemma ex123Sol_def (p : Fin 3 × Fin 3) :
    ex123Sol p = (ex123Map p.1 p.2, ex123Map p.2 p.1) := rfl
@[simp, grind =] lemma ex123Sol_apply (x y : Fin 3) :
    ex123Sol (x, y) = (ex123Map x y, ex123Map y x) := rfl
@[grind =] lemma ybeLeft_ex123Sol (x y : Fin 3) : ybeLeft ex123Sol x y = ex123Map x y := rfl
@[grind =] lemma ybeRight_ex123Sol (y x : Fin 3) : ybeRight ex123Sol y x = ex123Map y x := rfl

/-- The three-element map `ex123Sol` is an involutive Yang--Baxter solution (`\label{ex_123}`). -/
theorem isInvolutiveYBESolution_ex123Sol : IsInvolutiveYBESolution ex123Sol := by
  refine ⟨(isYBESolution_iff_forall _).mpr ?_, fun ⟨x, y⟩ ↦ ?_⟩
  · decide
  · revert x y; decide

/-- The three-element map `ex123Sol` is a non-degenerate Yang--Baxter solution
(`\label{ex_123}`). -/
theorem isNondegenerateYBESolution_ex123Sol : IsNondegenerateYBESolution ex123Sol :=
  ⟨isInvolutiveYBESolution_ex123Sol.1, fun x ↦ (ex123Map x).bijective,
    fun y ↦ (ex123Map y).bijective⟩

/-- Complete classification of the five reflections for `ex123Sol` on `Fin 3` (`\label{ex_123}`),
where `![0, 1, 2]`, `![0, 0, 2]`, `![1, 0, 2]`, `![1, 1, 2]`, `![2, 2, 2]` correspond to
$\kappa_1 = 123, \kappa_2 = 113, \kappa_3 = 213, \kappa_4 = 223, \kappa_5 = 333$. -/
theorem isReflection_ex123Sol_iff (κ : Fin 3 → Fin 3) :
    IsReflection ex123Sol κ ↔
      κ = ![0, 1, 2] ∨ κ = ![0, 0, 2] ∨ κ = ![1, 0, 2] ∨
        κ = ![1, 1, 2] ∨ κ = ![2, 2, 2] := by
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : Fin 3, κ = ![a, b, c] :=
    ⟨κ 0, κ 1, κ 2, funext fun i ↦ by fin_cases i <;> rfl⟩
  rw [isReflection_iff_forall]
  simp only [funext_iff, Fin.forall_fin_succ, Fin.isValue]
  revert a b c
  decide

/-- Classification of the involutive reflections for `ex123Sol`: precisely $\kappa_1 = \mathrm{id}$
and $\kappa_3 = (0\ 1)$ (`\label{ex_123}`). -/
theorem isInvolutiveReflection_ex123Sol_iff (κ : Fin 3 → Fin 3) :
    IsInvolutiveReflection ex123Sol κ ↔ κ = ![0, 1, 2] ∨ κ = ![1, 0, 2] := by
  rw [isInvolutiveReflection_iff, isReflection_ex123Sol_iff]
  constructor
  · rintro ⟨hmem, hinv⟩
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd (hinv 1) (by decide)
    · exact Or.inr rfl
    · exact absurd (hinv 0) (by decide)
    · exact absurd (hinv 0) (by decide)
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, fun x ↦ by revert x; decide⟩
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), fun x ↦ by revert x; decide⟩

/-- The reflection $\kappa_2 = 113$ (`![0, 0, 2]`) in `\label{ex_123}` is not
$\lambda$-centralizing. -/
theorem not_isLambdaCentralizing_ex123Sol_k2 :
    ¬ IsLambdaCentralizing ex123Sol ![0, 0, 2] := by
  rw [isLambdaCentralizing_iff]; intro h; exact absurd (h 2 0) (by decide)

/-- The reflection $\kappa_5 = 333$ (`![2, 2, 2]`) in `\label{ex_123}` is not $\rho$-invariant. -/
theorem not_isRhoInvariant_ex123Sol_k5 :
    ¬ IsRhoInvariant ex123Sol ![2, 2, 2] := by
  rw [isRhoInvariant_iff]; intro h; exact absurd (h 0 0) (by decide)

/-- Witness that reflections for an involutive left non-degenerate solution need not be
$\lambda$-centralizing (Section 1.1 remark citing $\kappa_2$ in `\label{ex_123}`). -/
theorem exists_isReflection_not_isLambdaCentralizing_ex123Sol :
    ∃ κ : Fin 3 → Fin 3, IsReflection ex123Sol κ ∧ ¬ IsLambdaCentralizing ex123Sol κ :=
  ⟨![0, 0, 2], (isReflection_ex123Sol_iff _).mpr (Or.inr (Or.inl rfl)),
    not_isLambdaCentralizing_ex123Sol_k2⟩

/-- Witness that reflections for an involutive right non-degenerate solution need not be
$\rho$-invariant (Section 1.1 remark citing $\kappa_5$ in `\label{ex_123}`). -/
theorem exists_isReflection_not_isRhoInvariant_ex123Sol :
    ∃ κ : Fin 3 → Fin 3, IsReflection ex123Sol κ ∧ ¬ IsRhoInvariant ex123Sol κ :=
  ⟨![2, 2, 2], (isReflection_ex123Sol_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
    not_isRhoInvariant_ex123Sol_k5⟩

end Ex123

/-! ### Section 1.2: Left Shelf Examples (`ex_shelf`) -/

section LeftShelfExamples

/-- Wrapper equipping a type `X` with the constant left shelf operation $x \triangleright y = a$
(`\label{ex_shelf}`, part 1). -/
@[ext]
structure ConstLeftShelf (X : Type*) (a : X) where
  /-- Wraps an element of `X`. -/
  ofVal ::
  /-- Underlying element in `X`. -/
  val : X

namespace ConstLeftShelf
variable {X : Type*} {a : X}

/-- Canonical bijection between `ConstLeftShelf X a` and `X`. -/
def equiv (X : Type*) (a : X) : ConstLeftShelf X a ≃ X :=
  ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] lemma equiv_apply (x : ConstLeftShelf X a) : equiv X a x = x.val := rfl
@[simp, grind =] lemma equiv_symm_apply (x : X) : (equiv X a).symm x = ofVal x := rfl

instance instNonempty (a : X) : Nonempty (ConstLeftShelf X a) := ⟨ofVal a⟩
instance instInhabited (a : X) : Inhabited (ConstLeftShelf X a) := ⟨ofVal a⟩
instance instSubsingleton [Subsingleton X] : Subsingleton (ConstLeftShelf X a) :=
  (equiv X a).injective.subsingleton
instance instNontrivial [Nontrivial X] : Nontrivial (ConstLeftShelf X a) :=
  (equiv X a).symm.injective.nontrivial
instance instFinite [Finite X] : Finite (ConstLeftShelf X a) :=
  Finite.of_equiv X (equiv X a).symm
instance instFintype [Fintype X] : Fintype (ConstLeftShelf X a) :=
  Fintype.ofEquiv X (equiv X a).symm
instance instDecidableEq [DecidableEq X] : DecidableEq (ConstLeftShelf X a) :=
  (equiv X a).decidableEq

/-- Constant left shelf structure $x \triangleright y = a$. -/
instance instShelf (X : Type*) (a : X) : Shelf (ConstLeftShelf X a) where
  act _ _ := ofVal a
  self_distrib := rfl

@[simp, grind =] lemma act_eq (x y : ConstLeftShelf X a) : x ◃ y = ofVal a := rfl
@[simp, grind =] lemma act_val (x y : ConstLeftShelf X a) : (x ◃ y).val = a := rfl

end ConstLeftShelf

/-- Wrapper equipping a type `X` with the left shelf operation $x \triangleright y = f(x)$ for an
idempotent map $f : X \to X$ (`\label{ex_shelf}`, part 2). -/
@[ext]
structure IdempLeftShelf {X : Type*} {f : X → X} (hf : ∀ x : X, f (f x) = f x) where
  /-- Wraps an element of `X`. -/
  ofVal ::
  /-- Underlying element in `X`. -/
  val : X

namespace IdempLeftShelf
variable {X : Type*} {f : X → X} {hf : ∀ x : X, f (f x) = f x}

/-- Canonical bijection between `IdempLeftShelf hf` and `X`. -/
def equiv (hf : ∀ x : X, f (f x) = f x) : IdempLeftShelf hf ≃ X :=
  ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] lemma equiv_apply (x : IdempLeftShelf hf) : equiv hf x = x.val := rfl
@[simp, grind =] lemma equiv_symm_apply (x : X) : (equiv hf).symm x = ofVal x := rfl

instance instNonempty [h : Nonempty X] : Nonempty (IdempLeftShelf hf) := h.map ofVal
instance instInhabited [Inhabited X] : Inhabited (IdempLeftShelf hf) := ⟨ofVal default⟩
instance instSubsingleton [Subsingleton X] : Subsingleton (IdempLeftShelf hf) :=
  (equiv hf).injective.subsingleton
instance instNontrivial [Nontrivial X] : Nontrivial (IdempLeftShelf hf) :=
  (equiv hf).symm.injective.nontrivial
instance instFinite [Finite X] : Finite (IdempLeftShelf hf) :=
  Finite.of_equiv X (equiv hf).symm
instance instFintype [Fintype X] : Fintype (IdempLeftShelf hf) :=
  Fintype.ofEquiv X (equiv hf).symm
instance instDecidableEq [DecidableEq X] : DecidableEq (IdempLeftShelf hf) :=
  (equiv hf).decidableEq

/-- Left shelf structure $x \triangleright y = f(x)$ for an idempotent map $f$. -/
instance instShelf (hf : ∀ x : X, f (f x) = f x) : Shelf (IdempLeftShelf hf) where
  act x _ := ofVal (f x.val)
  self_distrib {x _ _} := IdempLeftShelf.ext (hf x.val).symm

@[simp, grind =] lemma act_val (x y : IdempLeftShelf hf) : (x ◃ y).val = f x.val := rfl
@[simp, grind =] lemma ofVal_act (x y : X) :
    (ofVal x : IdempLeftShelf hf) ◃ ofVal y = ofVal (f x) := rfl

end IdempLeftShelf

/-- The idempotent left shelf $x \triangleright y = x$ (from $f = \mathrm{id}_X$) gives an
associated solution equivalent to `leftProjSol`. -/
def leftShelfSolIdempIdEquiv (X : Type*) :
    SolEquiv (leftShelfSol (IdempLeftShelf (fun _ : X ↦ rfl))) (leftProjSol (X := X)) where
  toEquiv := IdempLeftShelf.equiv (fun _ : X ↦ rfl)
  map_sol _ _ := rfl

/-- Wrapper equipping `ZMod 6` with the left shelf operation $x \triangleright y = 2x + 2y \bmod 6$
(`\label{ex_shelf}`, part 3). -/
@[ext]
structure ZModSixShelf where
  /-- Wraps a residue class in `ZMod 6`. -/
  ofZMod ::
  /-- Underlying residue class in `ZMod 6`. -/
  toZMod : ZMod 6

namespace ZModSixShelf

/-- Canonical bijection between `ZModSixShelf` and `ZMod 6`. -/
def equivZMod : ZModSixShelf ≃ ZMod 6 :=
  ⟨toZMod, ofZMod, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] lemma equivZMod_apply (x : ZModSixShelf) : equivZMod x = x.toZMod := rfl
@[simp, grind =] lemma equivZMod_symm_apply (x : ZMod 6) : equivZMod.symm x = ofZMod x := rfl
@[simp] lemma toZMod_ofZMod (x : ZMod 6) : (ofZMod x).toZMod = x := rfl
@[simp, grind =] lemma ofZMod_toZMod (x : ZModSixShelf) : ofZMod x.toZMod = x := rfl

instance instNonempty : Nonempty ZModSixShelf := ⟨ofZMod 0⟩
instance instInhabited : Inhabited ZModSixShelf := ⟨ofZMod 0⟩
instance instNontrivial : Nontrivial ZModSixShelf :=
  ⟨⟨ofZMod 0, ofZMod 1, fun h ↦ absurd (congr_arg toZMod h) (by decide)⟩⟩
instance instFintype : Fintype ZModSixShelf := Fintype.ofEquiv (ZMod 6) equivZMod.symm
instance instDecidableEq : DecidableEq ZModSixShelf := equivZMod.decidableEq

/-- Left shelf structure $x \triangleright y = 2x + 2y$ on $\mathbb{Z}/6\mathbb{Z}$. -/
instance instShelf : Shelf ZModSixShelf where
  act x y := ofZMod (2 * x.toZMod + 2 * y.toZMod)
  self_distrib {x y z} := ZModSixShelf.ext <| by
    change 2 * x.toZMod + 2 * (2 * y.toZMod + 2 * z.toZMod) =
      2 * (2 * x.toZMod + 2 * y.toZMod) + 2 * (2 * x.toZMod + 2 * z.toZMod)
    calc 2 * x.toZMod + 2 * (2 * y.toZMod + 2 * z.toZMod)
        = 2 * x.toZMod + 4 * y.toZMod + 4 * z.toZMod := by ring
      _ = 8 * x.toZMod + 4 * y.toZMod + 4 * z.toZMod := by
          rw [show (2 : ZMod 6) = 8 by decide]
      _ = 2 * (2 * x.toZMod + 2 * y.toZMod) + 2 * (2 * x.toZMod + 2 * z.toZMod) := by ring

@[simp, grind =] lemma toZMod_act (x y : ZModSixShelf) :
    (x ◃ y).toZMod = 2 * x.toZMod + 2 * y.toZMod := rfl
@[simp, grind =] lemma ofZMod_act (x y : ZMod 6) :
    ofZMod x ◃ ofZMod y = ofZMod (2 * x + 2 * y) := rfl

end ZModSixShelf

end LeftShelfExamples

/-! ### Section 1.2: Racks, Quandles, and Right-Sided Counterparts -/

section RackAndQuandleExamples

/-- Permutation rack on a type `X` determined by a permutation $f \in \mathrm{Sym}_X$, with
$x \triangleright y = f(y)$ (Section 1.2, Example 1). -/
@[ext]
structure PermRack (X : Type*) (f : Equiv.Perm X) where
  /-- Wraps an element of `X`. -/
  ofVal ::
  /-- Underlying element in `X`. -/
  val : X

namespace PermRack
variable {X : Type*} {f : Equiv.Perm X}

/-- Canonical bijection between `PermRack X f` and `X`. -/
def equiv (X : Type*) (f : Equiv.Perm X) : PermRack X f ≃ X :=
  ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] lemma equiv_apply (x : PermRack X f) : equiv X f x = x.val := rfl
@[simp, grind =] lemma equiv_symm_apply (x : X) : (equiv X f).symm x = ofVal x := rfl

instance instNonempty [h : Nonempty X] : Nonempty (PermRack X f) := h.map ofVal
instance instInhabited [Inhabited X] : Inhabited (PermRack X f) := ⟨ofVal default⟩
instance instSubsingleton [Subsingleton X] : Subsingleton (PermRack X f) :=
  (equiv X f).injective.subsingleton
instance instNontrivial [Nontrivial X] : Nontrivial (PermRack X f) :=
  (equiv X f).symm.injective.nontrivial
instance instFinite [Finite X] : Finite (PermRack X f) :=
  Finite.of_equiv X (equiv X f).symm
instance instFintype [Fintype X] : Fintype (PermRack X f) :=
  Fintype.ofEquiv X (equiv X f).symm
instance instDecidableEq [DecidableEq X] : DecidableEq (PermRack X f) :=
  (equiv X f).decidableEq

/-- Left rack structure $x \triangleright y = f(y)$, $x \triangleright^{-1} y = f^{-1}(y)$ on
`PermRack X f`. -/
instance instRack (X : Type*) (f : Equiv.Perm X) : Rack (PermRack X f) where
  act _ y := ofVal (f y.val)
  self_distrib := rfl
  invAct _ y := ofVal (f⁻¹ y.val)
  left_inv _ _ := PermRack.ext (f.symm_apply_apply _)
  right_inv _ _ := PermRack.ext (f.apply_symm_apply _)

@[simp, grind =] lemma act_eq (x y : PermRack X f) : x ◃ y = ofVal (f y.val) := rfl
@[simp, grind =] lemma invAct_eq (x y : PermRack X f) : x ◃⁻¹ y = ofVal (f⁻¹ y.val) := rfl
@[simp, grind =] lemma act_val (x y : PermRack X f) : (x ◃ y).val = f y.val := rfl
@[simp, grind =] lemma invAct_val (x y : PermRack X f) : (x ◃⁻¹ y).val = f⁻¹ y.val := rfl

/-- `PermRack X f` is the trivial rack iff $f = 1$. -/
theorem isTrivial_iff {X : Type*} (f : Equiv.Perm X) :
    Shelf.IsTrivial (PermRack X f) ↔ f = 1 := by
  rw [Shelf.isTrivial_iff]
  refine ⟨fun h ↦ Equiv.ext fun y ↦ congr_arg val (h (ofVal y) (ofVal y)), fun h x y ↦ ?_⟩
  subst h; rfl

/-- `PermRack X 1` is a trivial rack (`Shelf.IsTrivial`). -/
theorem isTrivial_one (X : Type*) : Shelf.IsTrivial (PermRack X 1) :=
  (isTrivial_iff (1 : Equiv.Perm X)).mpr rfl

/-- `PermRack X f` satisfies the quandle axiom $x \triangleright x = x$ iff $f = 1$. -/
theorem fix_iff {X : Type*} (f : Equiv.Perm X) :
    (∀ x : PermRack X f, x ◃ x = x) ↔ f = 1 := by
  refine ⟨fun h ↦ Equiv.ext fun x ↦ congr_arg val (h (ofVal x)), fun h _ ↦ ?_⟩
  subst h; rfl

/-- When $f = 1$, `PermRack X 1` is a quandle (the trivial quandle). -/
instance instQuandleOne (X : Type*) : Quandle (PermRack X 1) where
  fix := rfl

/-- Canonical shelf isomorphism between `PermRack X 1` and `Shelf.Trivial X`. -/
def equivTrivial (X : Type*) : PermRack X 1 ≃◃ Shelf.Trivial X where
  toEquiv := (equiv X 1).trans (Shelf.Trivial.equiv X).symm
  map_act' := rfl

@[simp, grind =] lemma equivTrivial_apply (X : Type*) (x : PermRack X 1) :
    equivTrivial X x = Shelf.Trivial.ofVal x.val := rfl

end PermRack

/-- Cyclic rack of order $n \in \mathbb{N}$ on $\mathbb{Z}/n\mathbb{Z}$ (with $n = 0$ giving the
infinite cyclic rack on $\mathbb{Z}$), defined by $x \triangleright y = y + 1$
(Section 1.2, Example 2). -/
@[ext]
structure CyclicRack (n : ℕ) where
  /-- Wraps a residue class in `ZMod n`. -/
  ofZMod ::
  /-- Underlying residue class in `ZMod n`. -/
  toZMod : ZMod n

namespace CyclicRack

/-- Canonical bijection between `CyclicRack n` and `ZMod n`. -/
def equivZMod (n : ℕ) : CyclicRack n ≃ ZMod n :=
  ⟨toZMod, ofZMod, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] lemma equivZMod_apply {n : ℕ} (x : CyclicRack n) : equivZMod n x = x.toZMod := rfl
@[simp, grind =] lemma equivZMod_symm_apply {n : ℕ} (x : ZMod n) :
    (equivZMod n).symm x = ofZMod x := rfl
@[simp] lemma toZMod_ofZMod {n : ℕ} (x : ZMod n) : (ofZMod x).toZMod = x := rfl
@[simp, grind =] lemma ofZMod_toZMod {n : ℕ} (x : CyclicRack n) : ofZMod x.toZMod = x := rfl

instance instNonempty (n : ℕ) : Nonempty (CyclicRack n) := ⟨ofZMod 0⟩
instance instInhabited (n : ℕ) : Inhabited (CyclicRack n) := ⟨ofZMod 0⟩
instance instSubsingletonOne : Subsingleton (CyclicRack 1) :=
  (equivZMod 1).injective.subsingleton
instance instNontrivial {n : ℕ} [Fact (1 < n)] : Nontrivial (CyclicRack n) :=
  (equivZMod n).symm.injective.nontrivial
instance instNontrivialZero : Nontrivial (CyclicRack 0) :=
  (equivZMod 0).symm.injective.nontrivial
instance instFintype (n : ℕ) [NeZero n] : Fintype (CyclicRack n) :=
  Fintype.ofEquiv (ZMod n) (equivZMod n).symm
instance instDecidableEq (n : ℕ) : DecidableEq (CyclicRack n) := (equivZMod n).decidableEq

/-- Left rack structure $x \triangleright y = y + 1$, $x \triangleright^{-1} y = y - 1$ on
`CyclicRack n` for all $n \in \mathbb{N}$. -/
instance instRack (n : ℕ) : Rack (CyclicRack n) where
  act _ y := ofZMod (y.toZMod + 1)
  self_distrib := rfl
  invAct _ y := ofZMod (y.toZMod - 1)
  left_inv _ y := CyclicRack.ext (add_sub_cancel_right y.toZMod 1)
  right_inv _ y := CyclicRack.ext (sub_add_cancel y.toZMod 1)

@[simp, grind =] lemma toZMod_act {n : ℕ} (x y : CyclicRack n) :
    (x ◃ y).toZMod = y.toZMod + 1 := rfl
@[simp, grind =] lemma toZMod_invAct {n : ℕ} (x y : CyclicRack n) :
    (x ◃⁻¹ y).toZMod = y.toZMod - 1 := rfl
@[simp, grind =] lemma ofZMod_act {n : ℕ} (x y : ZMod n) :
    ofZMod x ◃ ofZMod y = ofZMod (y + 1) := rfl
@[simp, grind =] lemma ofZMod_invAct {n : ℕ} (x y : ZMod n) :
    ofZMod x ◃⁻¹ ofZMod y = ofZMod (y - 1) := rfl

/-- `CyclicRack n` satisfies the quandle identity $x \triangleright x = x$ iff $n = 1$
(Section 1.2, Example 2). -/
theorem act_self_iff (n : ℕ) : (∀ x : CyclicRack n, x ◃ x = x) ↔ n = 1 := by
  constructor
  · intro h
    have h0 := congr_arg toZMod (h (ofZMod 0))
    simp only [toZMod_act, zero_add] at h0
    exact ZMod.one_eq_zero_iff.mp h0
  · rintro rfl x
    exact Subsingleton.elim _ _

/-- `CyclicRack 1` is a quandle (the one-element quandle). -/
instance instQuandleOne : Quandle (CyclicRack 1) where
  fix := Subsingleton.elim _ _

end CyclicRack

/-- A subset of a group `G` is closed under right conjugation $x \mapsto g^{-1} x g$ iff it is
closed under left conjugation $x \mapsto g x g^{-1}$. -/
theorem isConjugationInvariant_iff_mul_inv {G : Type*} [Group G] (S : Set G) :
    (∀ g x : G, x ∈ S → g⁻¹ * x * g ∈ S) ↔ ∀ g x : G, x ∈ S → g * x * g⁻¹ ∈ S :=
  ⟨fun h g x hx ↦ by simpa only [inv_inv] using h g⁻¹ x hx,
   fun h g x hx ↦ by simpa only [inv_inv] using h g⁻¹ x hx⟩

/-- A subset of a group `G` is invariant under conjugation iff it is a union of conjugacy
classes. -/
theorem isConjugationInvariant_iff_isConj {G : Type*} [Group G] (S : Set G) :
    (∀ g x : G, x ∈ S → g⁻¹ * x * g ∈ S) ↔ ∀ x y : G, x ∈ S → IsConj x y → y ∈ S := by
  constructor
  · intro h x y hx ⟨c, hc⟩
    have hcy : (c : G) * x * (c : G)⁻¹ = y := by simp [hc.eq]
    rw [← hcy]
    exact (isConjugationInvariant_iff_mul_inv S).mp h (c : G) x hx
  · intro h g x hx
    refine h x (g⁻¹ * x * g) hx ⟨⟨g⁻¹, g, inv_mul_cancel g, mul_inv_cancel g⟩, ?_⟩
    change g⁻¹ * x = (g⁻¹ * x * g) * g⁻¹
    group

/-- Subquandle of `Quandle.Conj G` on any conjugation-invariant subset (union of conjugacy
classes) of a group `G` (Section 1.2, Example 3). -/
structure ConjSubset (G : Type*) [Group G] {S : Set G}
    (hS : ∀ g x : G, x ∈ S → g⁻¹ * x * g ∈ S) where
  /-- Wraps an element of `G` with proof of membership in `S`. -/
  ofVal ::
  /-- Underlying group element in `G`. -/
  val : G
  /-- Proof that `val ∈ S`. -/
  mem : val ∈ S

namespace ConjSubset
variable {G : Type*} [Group G] {S : Set G} {hS : ∀ g x : G, x ∈ S → g⁻¹ * x * g ∈ S}

@[ext] lemma ext {x y : ConjSubset G hS} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

/-- Canonical bijection between `ConjSubset G hS` and the subtype `{x : G // x ∈ S}`. -/
def equivSubtype (hS : ∀ g x : G, x ∈ S → g⁻¹ * x * g ∈ S) : ConjSubset G hS ≃ S where
  toFun x := ⟨x.val, x.mem⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma equivSubtype_apply (x : ConjSubset G hS) :
    (equivSubtype hS x : G) = x.val := rfl
@[simp, grind =] lemma equivSubtype_symm_apply (x : S) :
    ((equivSubtype hS).symm x).val = x.1 := rfl

instance instSubsingleton [Subsingleton G] : Subsingleton (ConjSubset G hS) :=
  (equivSubtype hS).injective.subsingleton
instance instFinite [Finite G] : Finite (ConjSubset G hS) :=
  Finite.of_equiv S (equivSubtype hS).symm
instance instDecidableEq [DecidableEq G] : DecidableEq (ConjSubset G hS) :=
  (equivSubtype hS).decidableEq

/-- Inherited conjugation quandle structure on a conjugation-invariant subset `S` of `G`. -/
instance instQuandle (hS : ∀ g x : G, x ∈ S → g⁻¹ * x * g ∈ S) :
    Quandle (ConjSubset G hS) where
  act x y :=
    ⟨x.val * y.val * x.val⁻¹, (isConjugationInvariant_iff_mul_inv S).mp hS x.val y.val y.mem⟩
  self_distrib {x y z} := ConjSubset.ext <| by
    change x.val * (y.val * z.val * y.val⁻¹) * x.val⁻¹ =
      (x.val * y.val * x.val⁻¹) * (x.val * z.val * x.val⁻¹) * (x.val * y.val * x.val⁻¹)⁻¹
    group
  invAct x y := ⟨x.val⁻¹ * y.val * x.val, hS x.val y.val y.mem⟩
  left_inv x y := ConjSubset.ext <| by
    change x.val⁻¹ * (x.val * y.val * x.val⁻¹) * x.val = y.val; group
  right_inv x y := ConjSubset.ext <| by
    change x.val * (x.val⁻¹ * y.val * x.val) * x.val⁻¹ = y.val; group
  fix {x} := ConjSubset.ext <| by change x.val * x.val * x.val⁻¹ = x.val; group

@[simp, grind =] lemma act_val (x y : ConjSubset G hS) :
    (x ◃ y).val = x.val * y.val * x.val⁻¹ := rfl
@[simp, grind =] lemma invAct_val (x y : ConjSubset G hS) :
    (x ◃⁻¹ y).val = x.val⁻¹ * y.val * x.val := rfl

/-- Canonical subquandle embedding `ConjSubset G hS →◃ Quandle.Conj G`. -/
def toConj (hS : ∀ g x : G, x ∈ S → g⁻¹ * x * g ∈ S) : ConjSubset G hS →◃ Quandle.Conj G where
  toFun x := x.val
  map_act' := rfl

@[simp, grind =] lemma toConj_apply (x : ConjSubset G hS) : (toConj hS x : G) = x.val := rfl

/-- The inclusion `ConjSubset.toConj hS` is injective. -/
theorem toConj_injective : Function.Injective (toConj hS) := fun _ _ h ↦ ConjSubset.ext h

/-- The opposite quandle `(ConjSubset G hS)ᵐᵒᵖ` realizes the right-hand conjugation formula
$x^{-1} y x$. -/
@[simp, grind =] theorem op_act_val (x y : ConjSubset G hS) :
    (MulOpposite.op x ◃ MulOpposite.op y).unop.val = x.val⁻¹ * y.val * x.val := rfl

end ConjSubset

/-- The solution associated with the left dihedral quandle `Quandle.Dihedral n` is non-degenerate
for every $n \in \mathbb{N}$ (including $n = 0$, the infinite dihedral quandle on $\mathbb{Z}$). -/
theorem isNondegenerateYBESolution_leftShelfSol_dihedral (n : ℕ) :
    IsNondegenerateYBESolution (leftShelfSol (Quandle.Dihedral n)) :=
  isNondegenerateYBESolution_leftShelfSol (Quandle.Dihedral n)

/-- Canonical identification of the infinite dihedral quandle `Quandle.Dihedral 0` with `ℤ`. -/
def dihedralZeroEquivInt : Quandle.Dihedral 0 ≃ ℤ := Quandle.Dihedral.equivZMod 0

@[simp, grind =] lemma dihedralZeroEquivInt_act (x y : Quandle.Dihedral 0) :
    dihedralZeroEquivInt (x ◃ y) = 2 * dihedralZeroEquivInt x - dihedralZeroEquivInt y :=
  Quandle.Dihedral.toZMod_act x y

/-- Right dihedral quandle of order $n \in \mathbb{N}$ on $\mathbb{Z}/n\mathbb{Z}$ (with $n = 0$
giving the right infinite dihedral quandle on $\mathbb{Z}$), defined by
$x \triangleleft y = 2y - x$ (used in Section 3). -/
@[ext]
structure RightDihedral (n : ℕ) where
  /-- Wraps a residue class in `ZMod n`. -/
  ofZMod ::
  /-- Underlying residue class in `ZMod n`. -/
  toZMod : ZMod n

namespace RightDihedral

/-- Canonical coordinate equivalence between `RightDihedral n` and `ZMod n`. -/
def equivZMod (n : ℕ) : RightDihedral n ≃ ZMod n :=
  ⟨toZMod, ofZMod, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] lemma equivZMod_apply {n : ℕ} (x : RightDihedral n) :
    equivZMod n x = x.toZMod := rfl
@[simp, grind =] lemma equivZMod_symm_apply {n : ℕ} (x : ZMod n) :
    (equivZMod n).symm x = ofZMod x := rfl
@[simp] lemma toZMod_ofZMod {n : ℕ} (x : ZMod n) : (ofZMod x).toZMod = x := rfl
@[simp, grind =] lemma ofZMod_toZMod {n : ℕ} (x : RightDihedral n) : ofZMod x.toZMod = x := rfl

instance instNonempty (n : ℕ) : Nonempty (RightDihedral n) := ⟨ofZMod 0⟩
instance instInhabited (n : ℕ) : Inhabited (RightDihedral n) := ⟨ofZMod 0⟩
instance instNontrivial {n : ℕ} [Fact (1 < n)] : Nontrivial (RightDihedral n) :=
  (equivZMod n).symm.injective.nontrivial
instance instNontrivialZero : Nontrivial (RightDihedral 0) :=
  (equivZMod 0).symm.injective.nontrivial
instance instFintype (n : ℕ) [NeZero n] : Fintype (RightDihedral n) :=
  Fintype.ofEquiv (ZMod n) (equivZMod n).symm
instance instDecidableEq (n : ℕ) : DecidableEq (RightDihedral n) := (equivZMod n).decidableEq

/-- Right quandle structure $x \triangleleft y = 2y - x$, $x \triangleleft^{-1} y = 2y - x$ on
`RightDihedral n` for all $n \in \mathbb{N}$. -/
instance instRightQuandle (n : ℕ) : RightQuandle (RightDihedral n) where
  actR x y := ofZMod (2 * y.toZMod - x.toZMod)
  self_distribR {x y z} := RightDihedral.ext <| by
    change 2 * z.toZMod - (2 * y.toZMod - x.toZMod) =
      2 * (2 * z.toZMod - y.toZMod) - (2 * z.toZMod - x.toZMod)
    ring
  invActR x y := ofZMod (2 * y.toZMod - x.toZMod)
  left_invR y x := RightDihedral.ext <| by
    change 2 * y.toZMod - (2 * y.toZMod - x.toZMod) = x.toZMod; ring
  right_invR y x := RightDihedral.ext <| by
    change 2 * y.toZMod - (2 * y.toZMod - x.toZMod) = x.toZMod; ring
  fixR {x} := RightDihedral.ext <| by
    change 2 * x.toZMod - x.toZMod = x.toZMod; ring

@[simp, grind =] lemma toZMod_actR {n : ℕ} (x y : RightDihedral n) :
    (x ◁ y).toZMod = 2 * y.toZMod - x.toZMod := rfl
@[simp, grind =] lemma toZMod_invActR {n : ℕ} (x y : RightDihedral n) :
    (x ◁⁻¹ y).toZMod = 2 * y.toZMod - x.toZMod := rfl
@[simp, grind =] lemma ofZMod_actR {n : ℕ} (x y : ZMod n) :
    ofZMod x ◁ ofZMod y = ofZMod (2 * y - x) := rfl
@[simp, grind =] lemma ofZMod_invActR {n : ℕ} (x y : ZMod n) :
    ofZMod x ◁⁻¹ ofZMod y = ofZMod (2 * y - x) := rfl

end RightDihedral

/-- Canonical anti-isomorphism between the left and right dihedral quandles of order $n$. -/
def dihedralAntiEquiv (n : ℕ) : ShelfAntiEquiv (Quandle.Dihedral n) (RightDihedral n) where
  toEquiv := (Quandle.Dihedral.equivZMod n).trans (RightDihedral.equivZMod n).symm
  map_act_anti' := rfl

/-- The solution associated with `RightDihedral n` is non-degenerate for every
$n \in \mathbb{N}$. -/
theorem isNondegenerateYBESolution_rightShelfSol_rightDihedral (n : ℕ) :
    IsNondegenerateYBESolution (rightShelfSol (RightDihedral n)) :=
  isNondegenerateYBESolution_rightShelfSol (RightDihedral n)

/-- Right cyclic rack of order $n \in \mathbb{N}$ on $\mathbb{Z}/n\mathbb{Z}$ (with $n = 0$ giving
the right infinite cyclic rack on $\mathbb{Z}$), defined by $x \triangleleft y = x + 1$
(used in Section 3). -/
@[ext]
structure RightCyclicRack (n : ℕ) where
  /-- Wraps a residue class in `ZMod n`. -/
  ofZMod ::
  /-- Underlying residue class in `ZMod n`. -/
  toZMod : ZMod n

namespace RightCyclicRack

/-- Canonical coordinate equivalence between `RightCyclicRack n` and `ZMod n`. -/
def equivZMod (n : ℕ) : RightCyclicRack n ≃ ZMod n :=
  ⟨toZMod, ofZMod, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] lemma equivZMod_apply {n : ℕ} (x : RightCyclicRack n) :
    equivZMod n x = x.toZMod := rfl
@[simp, grind =] lemma equivZMod_symm_apply {n : ℕ} (x : ZMod n) :
    (equivZMod n).symm x = ofZMod x := rfl
@[simp] lemma toZMod_ofZMod {n : ℕ} (x : ZMod n) : (ofZMod x).toZMod = x := rfl
@[simp, grind =] lemma ofZMod_toZMod {n : ℕ} (x : RightCyclicRack n) : ofZMod x.toZMod = x := rfl

instance instNonempty (n : ℕ) : Nonempty (RightCyclicRack n) := ⟨ofZMod 0⟩
instance instInhabited (n : ℕ) : Inhabited (RightCyclicRack n) := ⟨ofZMod 0⟩
instance instSubsingletonOne : Subsingleton (RightCyclicRack 1) :=
  (equivZMod 1).injective.subsingleton
instance instNontrivial {n : ℕ} [Fact (1 < n)] : Nontrivial (RightCyclicRack n) :=
  (equivZMod n).symm.injective.nontrivial
instance instNontrivialZero : Nontrivial (RightCyclicRack 0) :=
  (equivZMod 0).symm.injective.nontrivial
instance instFintype (n : ℕ) [NeZero n] : Fintype (RightCyclicRack n) :=
  Fintype.ofEquiv (ZMod n) (equivZMod n).symm
instance instDecidableEq (n : ℕ) : DecidableEq (RightCyclicRack n) := (equivZMod n).decidableEq

/-- Right rack structure $x \triangleleft y = x + 1$, $x \triangleleft^{-1} y = x - 1$ on
`RightCyclicRack n` for all $n \in \mathbb{N}$. -/
instance instRightRack (n : ℕ) : RightRack (RightCyclicRack n) where
  actR x _ := ofZMod (x.toZMod + 1)
  self_distribR := rfl
  invActR x _ := ofZMod (x.toZMod - 1)
  left_invR _ x := RightCyclicRack.ext (add_sub_cancel_right x.toZMod 1)
  right_invR _ x := RightCyclicRack.ext (sub_add_cancel x.toZMod 1)

@[simp, grind =] lemma toZMod_actR {n : ℕ} (x y : RightCyclicRack n) :
    (x ◁ y).toZMod = x.toZMod + 1 := rfl
@[simp, grind =] lemma toZMod_invActR {n : ℕ} (x y : RightCyclicRack n) :
    (x ◁⁻¹ y).toZMod = x.toZMod - 1 := rfl
@[simp, grind =] lemma ofZMod_actR {n : ℕ} (x y : ZMod n) :
    ofZMod x ◁ ofZMod y = ofZMod (x + 1) := rfl
@[simp, grind =] lemma ofZMod_invActR {n : ℕ} (x y : ZMod n) :
    ofZMod x ◁⁻¹ ofZMod y = ofZMod (x - 1) := rfl

/-- `RightCyclicRack n` satisfies $x \triangleleft x = x$ iff $n = 1$. -/
theorem actR_self_iff (n : ℕ) : (∀ x : RightCyclicRack n, x ◁ x = x) ↔ n = 1 := by
  constructor
  · intro h
    have h0 := congr_arg toZMod (h (ofZMod 0))
    simp only [toZMod_actR, zero_add] at h0
    exact ZMod.one_eq_zero_iff.mp h0
  · rintro rfl x
    exact Subsingleton.elim _ _

/-- Right inner automorphisms of `RightCyclicRack n` commute (`RMlt` is abelian). -/
theorem innerAutR_comm (n : ℕ) (x y : RightCyclicRack n) :
    RightRack.innerAutR x * RightRack.innerAutR y =
      RightRack.innerAutR y * RightRack.innerAutR x := by
  ext z
  simp only [RightShelfEquiv.mul_apply, RightRack.innerAutR_apply, toZMod_actR]

end RightCyclicRack

/-- Canonical anti-isomorphism between `CyclicRack n` and `RightCyclicRack n`. -/
def cyclicAntiEquiv (n : ℕ) : ShelfAntiEquiv (CyclicRack n) (RightCyclicRack n) where
  toEquiv := (CyclicRack.equivZMod n).trans (RightCyclicRack.equivZMod n).symm
  map_act_anti' := rfl

/-- The solution associated with `RightCyclicRack n` is non-degenerate for every
$n \in \mathbb{N}$. -/
theorem isNondegenerateYBESolution_rightShelfSol_rightCyclicRack (n : ℕ) :
    IsNondegenerateYBESolution (rightShelfSol (RightCyclicRack n)) :=
  isNondegenerateYBESolution_rightShelfSol (RightCyclicRack n)

end RackAndQuandleExamples

end Papers.arxiv_2405_19105
