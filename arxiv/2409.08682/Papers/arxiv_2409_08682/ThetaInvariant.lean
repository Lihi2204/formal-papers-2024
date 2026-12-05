module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Nola, Giacomo Lenzi, Brunella
   Gerla, "Tropicalization through the lens of {\L}ukasiewicz logic, with a topos theoretic
   perspective", arXiv:2409.08682 (v1), https://arxiv.org/abs/2409.08682. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.MVAlgebra.Perfect
public import PaperLib.Algebra.MVAlgebra.Hyperarchimedean
import Papers.arxiv_2409_08682.SemifieldEquivalences

/-!
# The $\theta$ and $\theta^*$ Varieties in Chang's Variety $V(C)$

This module formalizes the geometric varieties $\theta(A) = \{x \in A \mid 2(x^2) \leq x\}$ and
$\theta^*(A) = \{x \in A \mid x \leq 2(x^2)\}$ for MV-algebras, especially inside Chang's variety
$V(C)$ (`MVAlgebra.IsInVC`). We establish their invariance under MV-algebra homomorphisms and
isomorphisms, the negation duality between $\theta$ and $\theta^*$, inclusions of the Boolean
skeleton and radical, the trivial coradical intersection $\mathrm{co\text{-}Rad}(A) \cap
\theta(A) = \{1\}$, the Boolean-plus-infinitesimal characterization in $V(C)$ via prime quotients,
closure of $\theta(A)$ under $\oplus, \odot, \wedge, \vee, 0, 1$, the negation-closure equivalence
with semisimplicity and Boolean algebras, and the explicit calculation on Chang's MV-chain
`MVAlgebra.ChangChain`.

## Main declarations

- `theta`, `thetaStar`, `MVHom.map_mem_theta`, `MVHom.map_mem_thetaStar`,
  `MVEquiv.thetaEquiv`, `MVEquiv.thetaStarEquiv`: the varieties $\theta(A)$ and $\theta^*(A)$ and
  their invariance under MV-homomorphisms and MV-isomorphisms.
- `mem_thetaStar_iff_mvNeg_mem_theta`, `theta_closed_mvNeg_iff_eq_thetaStar`: negation duality in
  $V(C)$ between $\theta^*(A)$ and $\theta(A)$.
- `IsBoolean.mem_theta`, `mem_theta_of_mem_radical`, `coradical_inter_theta_eq_singleton`,
  `mem_theta_iff_exists_isBoolean_add_mem_radical`: Boolean and infinitesimal inclusions,
  coradical intersection, and Boolean-plus-infinitesimal decomposition in $V(C)$.
- `mvAdd_mem_theta`, `mvMul_mem_theta`, `mvInf_mem_theta`, `mvSup_mem_theta`: closure of
  $\theta(A)$ under the lattice and MV-monoid operations in $V(C)$.
- `IsInVC.mvInf_mvNeg_self_mem_radical`, `theta_closed_mvNeg_tfae`,
  `theta_closed_mvNeg_iff_forall_isBoolean`: five-way equivalence between negation closure of
  $\theta(A)$, $\theta(A) = \theta^*(A)$, semisimplicity, Booleanness, and $\theta(A) = A$ in
  $V(C)$.
- `isPerfect_changChain`, `isInVC_changChain`, `theta_changChain_eq`,
  `theta_changChain_not_closed_mvNeg`: complete description of $\theta(C)$ on
  `MVAlgebra.ChangChain` and non-closure under negation.

## Source correspondence

Formalizes Section 3.1 (`arXiv:2409.08682v1`, `main.tex`):

- `main.tex:253-257`: `theta`, `thetaStar`.
- `main.tex:258-259`: `isPerfect_changChain`, `isInVC_changChain`, `mem_theta_changChain_iff`,
  `theta_changChain_eq`, `mem_theta_changChain_iff_exists_nat`.
- `main.tex:260`: `MVHom.map_mem_theta`, `MVHom.map_mem_thetaStar`, `MVEquiv.thetaEquiv`,
  `MVEquiv.thetaStarEquiv`, `mem_theta_iff_mvSub_eq_zero`.
- `main.tex:262-268`: `mem_thetaStar_iff_mvNeg_mem_theta`, `theta_closed_mvNeg_iff_eq_thetaStar`.
- `main.tex:270-274`: `IsBoolean.mem_theta`, `mvZero_mem_theta`, `mvOne_mem_theta`,
  `mem_theta_of_mem_radical`, `coradical_inter_theta_eq_singleton`,
  `mem_theta_iff_exists_isBoolean_add_mem_radical`.
- `main.tex:286-290`: `mvAdd_mem_theta`, `mvMul_mem_theta`, `mvInf_mem_theta`,
  `mvSup_mem_theta`.
- `main.tex:295`: `mvSub_two_mvAdd_self_eq_mvInf_mvNeg`, `IsInVC.mvInf_mvNeg_self_mem_radical`,
  `theta_closed_mvNeg_tfae`, `theta_closed_mvNeg_iff_forall_isBoolean`,
  `theta_changChain_not_closed_mvNeg`.
-/

@[expose] public section

namespace Papers.arxiv_2409_08682

open MVAlgebra

/-! ### Definitions and Morphism Invariance -/

section DefinitionsAndInvariance

/-- The variety $\theta(A) = \{x \in A \mid (x \odot x) \oplus (x \odot x) \leq x\}$ of an
MV-algebra `A`. -/
def theta (A : Type*) [MVAlgebra A] : Set A :=
  {x : A | mvLe (mvAdd (mvMul x x) (mvMul x x)) x}

/-- Definitional unfolding of `theta`. -/
theorem theta_def (A : Type*) [MVAlgebra A] :
    theta A = {x : A | mvLe (mvAdd (mvMul x x) (mvMul x x)) x} := rfl

/-- Membership characterization of `theta A`. -/
@[simp, grind =] theorem mem_theta_iff {A : Type*} [MVAlgebra A] {x : A} :
    x ∈ theta A ↔ mvLe (mvAdd (mvMul x x) (mvMul x x)) x := Iff.rfl

/-- Zero-set characterization of `theta A` as the vanishing locus of `2(x^2) ⊖ x`. -/
theorem mem_theta_iff_mvSub_eq_zero {A : Type*} [MVAlgebra A] {x : A} :
    x ∈ theta A ↔ mvSub (mvAdd (mvMul x x) (mvMul x x)) x = mvZero :=
  mvLe_iff_mvSub_eq_zero

/-- The dual variety $\theta^*(A) = \{x \in A \mid x \leq (x \odot x) \oplus (x \odot x)\}$ of an
MV-algebra `A`. -/
def thetaStar (A : Type*) [MVAlgebra A] : Set A :=
  {x : A | mvLe x (mvAdd (mvMul x x) (mvMul x x))}

/-- Definitional unfolding of `thetaStar`. -/
theorem thetaStar_def (A : Type*) [MVAlgebra A] :
    thetaStar A = {x : A | mvLe x (mvAdd (mvMul x x) (mvMul x x))} := rfl

/-- Membership characterization of `thetaStar A`. -/
@[simp, grind =] theorem mem_thetaStar_iff {A : Type*} [MVAlgebra A] {x : A} :
    x ∈ thetaStar A ↔ mvLe x (mvAdd (mvMul x x) (mvMul x x)) := Iff.rfl

/-- Zero-set characterization of `thetaStar A` as the vanishing locus of `x ⊖ 2(x^2)`. -/
theorem mem_thetaStar_iff_mvSub_eq_zero {A : Type*} [MVAlgebra A] {x : A} :
    x ∈ thetaStar A ↔ mvSub x (mvAdd (mvMul x x) (mvMul x x)) = mvZero :=
  mvLe_iff_mvSub_eq_zero

/-- Every MV-algebra homomorphism sends `theta A` into `theta B`. -/
theorem MVHom.map_mem_theta {A B : Type*} [MVAlgebra A] [MVAlgebra B]
    (f : MVHom A B) {x : A} (hx : x ∈ theta A) : f x ∈ theta B := by
  rw [mem_theta_iff, ← f.map_mvMul, ← f.map_mvAdd]
  exact f.map_mvLe hx

/-- Every MV-algebra homomorphism sends `thetaStar A` into `thetaStar B`. -/
theorem MVHom.map_mem_thetaStar {A B : Type*} [MVAlgebra A] [MVAlgebra B]
    (f : MVHom A B) {x : A} (hx : x ∈ thetaStar A) : f x ∈ thetaStar B := by
  rw [mem_thetaStar_iff, ← f.map_mvMul, ← f.map_mvAdd]
  exact f.map_mvLe hx

/-- MV-algebra isomorphisms preserve and reflect membership in `theta`. -/
theorem MVEquiv.map_mem_theta_iff {A B : Type*} [MVAlgebra A] [MVAlgebra B]
    (e : MVEquiv A B) {x : A} : e x ∈ theta B ↔ x ∈ theta A :=
  ⟨fun h ↦ by simpa using MVHom.map_mem_theta e.symm.toMVHom h,
   fun h ↦ MVHom.map_mem_theta e.toMVHom h⟩

/-- MV-algebra isomorphisms preserve and reflect membership in `thetaStar`. -/
theorem MVEquiv.map_mem_thetaStar_iff {A B : Type*} [MVAlgebra A] [MVAlgebra B]
    (e : MVEquiv A B) {x : A} : e x ∈ thetaStar B ↔ x ∈ thetaStar A :=
  ⟨fun h ↦ by simpa using MVHom.map_mem_thetaStar e.symm.toMVHom h,
   fun h ↦ MVHom.map_mem_thetaStar e.toMVHom h⟩

/-- The image of `theta A` under an MV-algebra isomorphism `e : MVEquiv A B` equals `theta B`. -/
@[simp] theorem MVEquiv.image_theta {A B : Type*} [MVAlgebra A] [MVAlgebra B]
    (e : MVEquiv A B) : e '' theta A = theta B := by
  ext y
  refine ⟨?_, fun hy ↦
    ⟨e.symm y, (MVEquiv.map_mem_theta_iff e (x := e.symm y)).mp (by simpa), by simp⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact MVHom.map_mem_theta e.toMVHom hx

/-- The image of `thetaStar A` under an MV-algebra isomorphism `e : MVEquiv A B` equals
`thetaStar B`. -/
@[simp] theorem MVEquiv.image_thetaStar {A B : Type*} [MVAlgebra A] [MVAlgebra B]
    (e : MVEquiv A B) : e '' thetaStar A = thetaStar B := by
  ext y
  refine ⟨?_, fun hy ↦
    ⟨e.symm y, (MVEquiv.map_mem_thetaStar_iff e (x := e.symm y)).mp (by simpa), by simp⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact MVHom.map_mem_thetaStar e.toMVHom hx

/-- Explicit bijection `theta A ≃ theta B` induced by an MV-algebra isomorphism `MVEquiv A B`. -/
def MVEquiv.thetaEquiv {A B : Type*} [MVAlgebra A] [MVAlgebra B]
    (e : MVEquiv A B) : theta A ≃ theta B where
  toFun x := ⟨e x.1, MVHom.map_mem_theta e.toMVHom x.2⟩
  invFun y := ⟨e.symm y.1, MVHom.map_mem_theta e.symm.toMVHom y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

/-- Coercion of `e.thetaEquiv x` to `B`. -/
@[simp, grind =] theorem MVEquiv.coe_thetaEquiv {A B : Type*} [MVAlgebra A] [MVAlgebra B]
    (e : MVEquiv A B) (x : theta A) :
    ((MVEquiv.thetaEquiv e x : theta B) : B) = e x.1 := rfl

/-- Coercion of `e.thetaEquiv.symm y` to `A`. -/
@[simp, grind =] theorem MVEquiv.coe_thetaEquiv_symm {A B : Type*} [MVAlgebra A] [MVAlgebra B]
    (e : MVEquiv A B) (y : theta B) :
    ((MVEquiv.thetaEquiv e |>.symm y : theta A) : A) = e.symm y.1 := rfl

/-- `MVEquiv.thetaEquiv` preserves and reflects the natural MV-order `mvLe`. -/
theorem MVEquiv.thetaEquiv_mvLe_iff {A B : Type*} [MVAlgebra A] [MVAlgebra B]
    (e : MVEquiv A B) (x y : theta A) :
    mvLe (MVEquiv.thetaEquiv e x).1 (MVEquiv.thetaEquiv e y).1 ↔ mvLe x.1 y.1 :=
  ⟨fun h ↦ by simpa using e.symm.toMVHom.map_mvLe h, fun h ↦ e.toMVHom.map_mvLe h⟩

/-- Explicit bijection `thetaStar A ≃ thetaStar B` induced by an MV-algebra isomorphism
`MVEquiv A B`. -/
def MVEquiv.thetaStarEquiv {A B : Type*} [MVAlgebra A] [MVAlgebra B]
    (e : MVEquiv A B) : thetaStar A ≃ thetaStar B where
  toFun x := ⟨e x.1, MVHom.map_mem_thetaStar e.toMVHom x.2⟩
  invFun y := ⟨e.symm y.1, MVHom.map_mem_thetaStar e.symm.toMVHom y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

/-- Coercion of `e.thetaStarEquiv x` to `B`. -/
@[simp, grind =] theorem MVEquiv.coe_thetaStarEquiv {A B : Type*} [MVAlgebra A] [MVAlgebra B]
    (e : MVEquiv A B) (x : thetaStar A) :
    ((MVEquiv.thetaStarEquiv e x : thetaStar B) : B) = e x.1 := rfl

/-- Coercion of `e.thetaStarEquiv.symm y` to `A`. -/
@[simp, grind =] theorem MVEquiv.coe_thetaStarEquiv_symm {A B : Type*} [MVAlgebra A] [MVAlgebra B]
    (e : MVEquiv A B) (y : thetaStar B) :
    ((MVEquiv.thetaStarEquiv e |>.symm y : thetaStar A) : A) = e.symm y.1 := rfl

/-- `MVEquiv.thetaStarEquiv` preserves and reflects the natural MV-order `mvLe`. -/
theorem MVEquiv.thetaStarEquiv_mvLe_iff {A B : Type*} [MVAlgebra A] [MVAlgebra B]
    (e : MVEquiv A B) (x y : thetaStar A) :
    mvLe (MVEquiv.thetaStarEquiv e x).1 (MVEquiv.thetaStarEquiv e y).1 ↔ mvLe x.1 y.1 :=
  ⟨fun h ↦ by simpa using e.symm.toMVHom.map_mvLe h, fun h ↦ e.toMVHom.map_mvLe h⟩

end DefinitionsAndInvariance

/-! ### Negation Duality, Boolean/Radical Inclusions, and Coradical Intersection -/

section DualityAndInclusions

/-- In any MV-algebra `A ∈ V(C)`, `x ∈ thetaStar A` if and only if `mvNeg x ∈ theta A`. -/
theorem mem_thetaStar_iff_mvNeg_mem_theta {A : Type*} [MVAlgebra A] (hA : IsInVC A) (x : A) :
    x ∈ thetaStar A ↔ mvNeg x ∈ theta A := by
  rw [mem_thetaStar_iff, mem_theta_iff, ← mvNeg_mvLe_mvNeg_iff]
  have hneg : mvNeg (mvAdd (mvMul x x) (mvMul x x)) =
      mvAdd (mvMul (mvNeg x) (mvNeg x)) (mvMul (mvNeg x) (mvNeg x)) := by
    rw [mvNeg_mvAdd, mvNeg_mvMul, hA (mvNeg x)]
  rw [hneg]

/-- In any MV-algebra `A ∈ V(C)`, `x ∈ theta A` if and only if `mvNeg x ∈ thetaStar A`. -/
theorem mem_theta_iff_mvNeg_mem_thetaStar {A : Type*} [MVAlgebra A] (hA : IsInVC A) (x : A) :
    x ∈ theta A ↔ mvNeg x ∈ thetaStar A := by
  rw [mem_thetaStar_iff_mvNeg_mem_theta hA, mvNeg_neg]

/-- In any MV-algebra `A ∈ V(C)`, `theta A` is closed under negation if and only if
`theta A = thetaStar A`. -/
theorem theta_closed_mvNeg_iff_eq_thetaStar {A : Type*} [MVAlgebra A] (hA : IsInVC A) :
    (∀ x ∈ theta A, mvNeg x ∈ theta A) ↔ theta A = thetaStar A := by
  refine ⟨fun hclosed ↦ Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩,
    fun heq x hx ↦ (mem_thetaStar_iff_mvNeg_mem_theta hA x).mp (heq ▸ hx)⟩
  · exact (mem_thetaStar_iff_mvNeg_mem_theta hA x).mpr (hclosed x hx)
  · simpa only [mvNeg_neg] using
      hclosed (mvNeg x) ((mem_thetaStar_iff_mvNeg_mem_theta hA x).mp hx)

/-- Every Boolean element of an MV-algebra `A` belongs to `theta A`. -/
theorem IsBoolean.mem_theta {A : Type*} [MVAlgebra A] {x : A} (hx : IsBoolean x) :
    x ∈ theta A := by
  rw [mem_theta_iff, hx.mvMul_self, isBoolean_iff.mp hx]
  exact mvLe_refl x

/-- Every Boolean element of an MV-algebra `A` belongs to `thetaStar A`. -/
theorem IsBoolean.mem_thetaStar {A : Type*} [MVAlgebra A] {x : A} (hx : IsBoolean x) :
    x ∈ thetaStar A := by
  rw [mem_thetaStar_iff, hx.mvMul_self, isBoolean_iff.mp hx]
  exact mvLe_refl x

/-- `mvZero` always belongs to `theta A`. -/
theorem mvZero_mem_theta {A : Type*} [MVAlgebra A] : (mvZero : A) ∈ theta A :=
  IsBoolean.mem_theta isBoolean_zero

/-- `mvOne` always belongs to `theta A`. -/
theorem mvOne_mem_theta {A : Type*} [MVAlgebra A] : (mvOne : A) ∈ theta A :=
  IsBoolean.mem_theta isBoolean_one

/-- `mvZero` always belongs to `thetaStar A`. -/
theorem mvZero_mem_thetaStar {A : Type*} [MVAlgebra A] : (mvZero : A) ∈ thetaStar A :=
  IsBoolean.mem_thetaStar isBoolean_zero

/-- `mvOne` always belongs to `thetaStar A`. -/
theorem mvOne_mem_thetaStar {A : Type*} [MVAlgebra A] : (mvOne : A) ∈ thetaStar A :=
  IsBoolean.mem_thetaStar isBoolean_one

/-- Every infinitesimal (`x ∈ radical A`) belongs to `theta A`. -/
theorem mem_theta_of_mem_radical {A : Type*} [MVAlgebra A] {x : A} (hx : x ∈ radical A) :
    x ∈ theta A := by
  have h1 := (isInfinitesimal_iff_forall_mvNSMul_le_mvNeg x).mp
    (mem_radical_iff_isInfinitesimal.mp hx) 1
  rw [mvNSMul_one, ← isPartialAddDefined_iff_mvLe_mvNeg, isPartialAddDefined_iff] at h1
  rw [mem_theta_iff, h1, mvAdd_zero]
  exact zero_mvLe x

/-- Membership characterization of `coradical A ∩ theta A`: an element lies in both `coradical A`
and `theta A` if and only if it equals `mvOne`. -/
theorem mem_coradical_and_mem_theta_iff {A : Type*} [MVAlgebra A] {x : A} :
    x ∈ coradical A ∧ x ∈ theta A ↔ x = mvOne := by
  refine ⟨fun ⟨hcor, hth⟩ ↦ ?_, ?_⟩
  · have hinf : IsInfinitesimal (mvNeg x) :=
      mem_radical_iff_isInfinitesimal.mp (mem_coradical_iff.mp hcor)
    have h2 : mvLe (mvAdd (mvNeg x) (mvNeg x)) (mvNeg (mvNeg x)) := by
      have h := (isInfinitesimal_iff_forall_mvNSMul_le_mvNeg (mvNeg x)).mp hinf 2
      rwa [mvNSMul_succ, mvNSMul_one] at h
    have h3 : mvLe (mvAdd (mvAdd (mvNeg x) (mvNeg x)) (mvNeg x)) (mvNeg (mvNeg x)) := by
      have h := (isInfinitesimal_iff_forall_mvNSMul_le_mvNeg (mvNeg x)).mp hinf 3
      rwa [mvNSMul_succ, mvNSMul_succ, mvNSMul_one] at h
    have hp : IsPartialAddDefined (mvAdd (mvNeg x) (mvNeg x)) (mvNeg x) :=
      isPartialAddDefined_iff_mvLe_mvNeg.mpr h2
    have hsub : mvLe (mvAdd (mvNeg x) (mvNeg x)) (mvNeg (mvAdd (mvNeg x) (mvNeg x))) := by
      have hm := mvSub_mono h3 (mvLe_refl (mvNeg x))
      rw [mvAdd_comm (mvAdd (mvNeg x) (mvNeg x)) (mvNeg x), hp.symm.mvSub_mvAdd_self,
        mvSub_def, mvMul_def, mvNeg_neg] at hm
      exact hm
    have hmul0 : mvMul (mvAdd (mvNeg x) (mvNeg x)) (mvAdd (mvNeg x) (mvNeg x)) = mvZero :=
      isPartialAddDefined_iff.mp (isPartialAddDefined_iff_mvLe_mvNeg.mpr hsub)
    have htwo1 : mvAdd (mvMul x x) (mvMul x x) = mvOne := by
      have hneg := congrArg mvNeg hmul0
      rwa [mvNeg_mvMul, ← mvMul_def, ← mvOne_def] at hneg
    rw [mem_theta_iff, htwo1] at hth
    exact one_mvLe_iff.mp hth
  · rintro rfl
    exact ⟨mvOne_mem_coradical, mvOne_mem_theta⟩

/-- For every MV-algebra `A` (in particular for `A ∈ V(C)`),
`coradical A ∩ theta A = {mvOne}`. -/
theorem coradical_inter_theta_eq_singleton {A : Type*} [MVAlgebra A] :
    coradical A ∩ theta A = {mvOne} :=
  Set.ext fun _ ↦ mem_coradical_and_mem_theta_iff

/-- In any MV-algebra `A ∈ V(C)`, `theta A ∩ thetaStar A` consists precisely of the Boolean
elements of `A`. -/
theorem theta_inter_thetaStar_eq_boolean {A : Type*} [MVAlgebra A] (hA : IsInVC A) :
    theta A ∩ thetaStar A = {x : A | IsBoolean x} := by
  refine Set.ext fun x ↦
    ⟨fun ⟨hx1, hx2⟩ ↦ ?_, fun hx ↦ ⟨IsBoolean.mem_theta hx, IsBoolean.mem_thetaStar hx⟩⟩
  have heq : x = mvAdd (mvMul x x) (mvMul x x) := mvLe_antisymm hx2 hx1
  exact heq ▸ hA.isBoolean_two_mvMul_self x

end DualityAndInclusions

/-! ### Prime Quotients, Boolean–Radical Decomposition, and Closure Operations -/

section DecompositionAndClosure

private lemma mvHom_mem_radical {A B : Type*} [MVAlgebra A] [MVAlgebra B]
    (f : MVHom A B) {x : A} (hx : x ∈ radical A) : f x ∈ radical B := by
  rw [mem_radical_iff_isInfinitesimal, isInfinitesimal_iff_forall_mvNSMul_le_mvNeg] at hx ⊢
  intro n
  rw [← f.map_mvNSMul, ← f.map_mvNeg]
  exact f.map_mvLe (hx n)

/-- Local-global characterization of `theta A` via prime quotients: `x ∈ theta A` if and only if
its image lies in `theta P.Quotient` for every prime ideal `P` of `A`. -/
theorem mem_theta_iff_forall_isPrime {A : Type*} [MVAlgebra A] {x : A} :
    x ∈ theta A ↔ ∀ P : Ideal A, P.IsPrime → P.quotientMk x ∈ theta P.Quotient := by
  refine ⟨fun hx P _ ↦ MVHom.map_mem_theta P.quotientMkHom hx, fun hall ↦ ?_⟩
  rw [mem_theta_iff_mvSub_eq_zero, ← Ideal.mem_bot (A := A), ← Ideal.sInf_isPrime_eq_bot,
    Ideal.mem_sInf]
  intro P hP
  rw [← P.quotientMk_mvLe_iff]
  simpa only [P.quotientMk_mvAdd, P.quotientMk_mvMul] using (mem_theta_iff.mp (hall P hP))

/-- In any linearly ordered MV-algebra `L ∈ V(C)`, `theta L` equals `radical L ∪ {mvOne}`. -/
theorem mem_theta_iff_mem_radical_or_eq_one_of_isMVChain {L : Type*} [MVAlgebra L]
    (hL : IsInVC L) (hchain : IsMVChain L) {x : L} :
    x ∈ theta L ↔ x ∈ radical L ∨ x = mvOne := by
  have hperf : IsPerfect L := IsPerfect.of_isInVC_of_isMVChain hL hchain
  refine ⟨fun hx ↦ ?_,
    fun h ↦ h.elim mem_theta_of_mem_radical (fun h1 ↦ h1 ▸ mvOne_mem_theta)⟩
  rcases hperf.mem_radical_or_coradical x with hrad | hcor
  · exact Or.inl hrad
  · exact Or.inr (mem_coradical_and_mem_theta_iff.mp ⟨hcor, hx⟩)

private lemma quotientMk_mem_radical_or_eq_one {A : Type*} [MVAlgebra A] (hA : IsInVC A)
    {P : Ideal A} (hP : P.IsPrime) {x : A} (hx : x ∈ theta A) :
    P.quotientMk x ∈ radical P.Quotient ∨ P.quotientMk x = mvOne :=
  (mem_theta_iff_mem_radical_or_eq_one_of_isMVChain
    (hA.of_surjective P.quotientMkHom P.quotientMkHom_surjective)
    (P.isMVChain_quotient_iff_isPrime.mpr hP)).mp
    (MVHom.map_mem_theta P.quotientMkHom hx)

/-- **Boolean–Infinitesimal Decomposition**: for every MV-algebra `A ∈ V(C)` and `x : A`,
`x ∈ theta A` if and only if `x = mvAdd b ε` for some Boolean element `b` and infinitesimal
`ε ∈ radical A`. -/
theorem mem_theta_iff_exists_isBoolean_add_mem_radical {A : Type*} [MVAlgebra A]
    (hA : IsInVC A) {x : A} :
    x ∈ theta A ↔ ∃ b : A, IsBoolean b ∧ ∃ ε ∈ radical A, x = mvAdd b ε := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · let b := mvAdd (mvMul x x) (mvMul x x)
    let ε := mvSub x b
    refine ⟨b, hA.isBoolean_two_mvMul_self x, ε, ?_,
      (mvAdd_mvSub_of_mvLe (mem_theta_iff.mp hx)).symm⟩
    rw [hA.mem_radical_iff_mvMul_self_eq_zero, ← Ideal.mem_bot (A := A),
      ← Ideal.sInf_isPrime_eq_bot, Ideal.mem_sInf]
    intro P hP
    rw [← P.quotientMk_eq_zero_iff, P.quotientMk_mvMul]
    have hQ : IsInVC P.Quotient := hA.of_surjective P.quotientMkHom P.quotientMkHom_surjective
    rcases quotientMk_mem_radical_or_eq_one hA hP hx with hqrad | hqone
    · have hmul0 : mvMul (P.quotientMk x) (P.quotientMk x) = mvZero :=
        hQ.mem_radical_iff_mvMul_self_eq_zero.mp hqrad
      have hb0 : P.quotientMk b = mvZero := by
        simp only [b, P.quotientMk_mvAdd, P.quotientMk_mvMul, hmul0, mvAdd_zero]
      have hε : P.quotientMk ε = P.quotientMk x := by
        simp only [ε, P.quotientMk_mvSub, hb0, mvSub_zero]
      rw [hε, hmul0]
    · have hb1 : P.quotientMk b = mvOne := by
        simp only [b, P.quotientMk_mvAdd, P.quotientMk_mvMul, hqone, mvMul_one, mvAdd_one]
      have hε0 : P.quotientMk ε = mvZero := by
        simp only [ε, P.quotientMk_mvSub, hqone, hb1, mvSub_self]
      rw [hε0, mvMul_zero]
  · rintro ⟨b, hb, ε, hε, rfl⟩
    rw [mem_theta_iff_forall_isPrime]
    intro P hP
    have hQ : IsInVC P.Quotient := hA.of_surjective P.quotientMkHom P.quotientMkHom_surjective
    have hchain : IsMVChain P.Quotient := P.isMVChain_quotient_iff_isPrime.mpr hP
    rw [mem_theta_iff_mem_radical_or_eq_one_of_isMVChain hQ hchain, P.quotientMk_mvAdd]
    rcases isBoolean_eq_zero_or_one_of_isMVChain hchain (hb.map P.quotientMkHom) with
      hb0 | hb1
    · rw [← P.quotientMkHom_apply b, hb0, zero_mvAdd]
      exact Or.inl (mvHom_mem_radical P.quotientMkHom hε)
    · rw [← P.quotientMkHom_apply b, hb1, mvOne_mvAdd]
      exact Or.inr rfl

/-- In any MV-algebra `A ∈ V(C)`, `theta A` is closed under `mvAdd`. -/
theorem mvAdd_mem_theta {A : Type*} [MVAlgebra A] (hA : IsInVC A) {x y : A}
    (hx : x ∈ theta A) (hy : y ∈ theta A) : mvAdd x y ∈ theta A := by
  rw [mem_theta_iff_forall_isPrime]
  intro P hP
  have hQ : IsInVC P.Quotient := hA.of_surjective P.quotientMkHom P.quotientMkHom_surjective
  have hchain : IsMVChain P.Quotient := P.isMVChain_quotient_iff_isPrime.mpr hP
  rw [mem_theta_iff_mem_radical_or_eq_one_of_isMVChain hQ hchain, P.quotientMk_mvAdd]
  rcases quotientMk_mem_radical_or_eq_one hA hP hx with hxrad | hx1
  · rcases quotientMk_mem_radical_or_eq_one hA hP hy with hyrad | hy1
    · exact Or.inl ((radical P.Quotient).mvAdd_mem hxrad hyrad)
    · exact Or.inr (by rw [hy1, mvAdd_one])
  · exact Or.inr (by rw [hx1, mvOne_mvAdd])

/-- In any MV-algebra `A ∈ V(C)`, `theta A` is closed under `mvMul`. -/
theorem mvMul_mem_theta {A : Type*} [MVAlgebra A] (hA : IsInVC A) {x y : A}
    (hx : x ∈ theta A) (hy : y ∈ theta A) : mvMul x y ∈ theta A := by
  rw [mem_theta_iff_forall_isPrime]
  intro P hP
  have hQ : IsInVC P.Quotient := hA.of_surjective P.quotientMkHom P.quotientMkHom_surjective
  have hchain : IsMVChain P.Quotient := P.isMVChain_quotient_iff_isPrime.mpr hP
  rw [mem_theta_iff_mem_radical_or_eq_one_of_isMVChain hQ hchain, P.quotientMk_mvMul]
  rcases quotientMk_mem_radical_or_eq_one hA hP hx with hxrad | hx1
  · exact Or.inl ((radical P.Quotient).mem_of_mvLe (mvMul_le_left _ _) hxrad)
  · rcases quotientMk_mem_radical_or_eq_one hA hP hy with hyrad | hy1
    · exact Or.inl ((radical P.Quotient).mem_of_mvLe (mvMul_le_right _ _) hyrad)
    · exact Or.inr (by rw [hx1, hy1, mvMul_one])

/-- In any MV-algebra `A ∈ V(C)`, `theta A` is closed under `mvInf`. -/
theorem mvInf_mem_theta {A : Type*} [MVAlgebra A] (hA : IsInVC A) {x y : A}
    (hx : x ∈ theta A) (hy : y ∈ theta A) : mvInf x y ∈ theta A := by
  rw [mem_theta_iff_forall_isPrime]
  intro P hP
  have hQ : IsInVC P.Quotient := hA.of_surjective P.quotientMkHom P.quotientMkHom_surjective
  have hchain : IsMVChain P.Quotient := P.isMVChain_quotient_iff_isPrime.mpr hP
  rw [mem_theta_iff_mem_radical_or_eq_one_of_isMVChain hQ hchain, P.quotientMk_mvInf]
  rcases quotientMk_mem_radical_or_eq_one hA hP hx with hxrad | hx1
  · exact Or.inl ((radical P.Quotient).mvInf_mem_left hxrad _)
  · rcases quotientMk_mem_radical_or_eq_one hA hP hy with hyrad | hy1
    · exact Or.inl ((radical P.Quotient).mvInf_mem_right _ hyrad)
    · exact Or.inr (by rw [hx1, hy1, mvInf_self])

/-- In any MV-algebra `A ∈ V(C)`, `theta A` is closed under `mvSup`. -/
theorem mvSup_mem_theta {A : Type*} [MVAlgebra A] (hA : IsInVC A) {x y : A}
    (hx : x ∈ theta A) (hy : y ∈ theta A) : mvSup x y ∈ theta A := by
  rw [mem_theta_iff_forall_isPrime]
  intro P hP
  have hQ : IsInVC P.Quotient := hA.of_surjective P.quotientMkHom P.quotientMkHom_surjective
  have hchain : IsMVChain P.Quotient := P.isMVChain_quotient_iff_isPrime.mpr hP
  rw [mem_theta_iff_mem_radical_or_eq_one_of_isMVChain hQ hchain, P.quotientMk_mvSup]
  rcases quotientMk_mem_radical_or_eq_one hA hP hx with hxrad | hx1
  · rcases quotientMk_mem_radical_or_eq_one hA hP hy with hyrad | hy1
    · exact Or.inl ((radical P.Quotient).mvSup_mem_iff.mpr ⟨hxrad, hyrad⟩)
    · exact Or.inr (by rw [hy1, mvSup_eq_right_of_mvLe (mvLe_one _)])
  · exact Or.inr (by rw [hx1, mvSup_comm, mvSup_eq_right_of_mvLe (mvLe_one _)])

/-- In any MV-algebra `A ∈ V(C)`, `thetaStar A` is closed under `mvAdd`. -/
theorem mvAdd_mem_thetaStar {A : Type*} [MVAlgebra A] (hA : IsInVC A) {x y : A}
    (hx : x ∈ thetaStar A) (hy : y ∈ thetaStar A) : mvAdd x y ∈ thetaStar A := by
  rw [mem_thetaStar_iff_mvNeg_mem_theta hA, mvNeg_mvAdd]
  exact mvMul_mem_theta hA ((mem_thetaStar_iff_mvNeg_mem_theta hA x).mp hx)
    ((mem_thetaStar_iff_mvNeg_mem_theta hA y).mp hy)

/-- In any MV-algebra `A ∈ V(C)`, `thetaStar A` is closed under `mvMul`. -/
theorem mvMul_mem_thetaStar {A : Type*} [MVAlgebra A] (hA : IsInVC A) {x y : A}
    (hx : x ∈ thetaStar A) (hy : y ∈ thetaStar A) : mvMul x y ∈ thetaStar A := by
  rw [mem_thetaStar_iff_mvNeg_mem_theta hA, mvNeg_mvMul]
  exact mvAdd_mem_theta hA ((mem_thetaStar_iff_mvNeg_mem_theta hA x).mp hx)
    ((mem_thetaStar_iff_mvNeg_mem_theta hA y).mp hy)

/-- In any MV-algebra `A ∈ V(C)`, `thetaStar A` is closed under `mvInf`. -/
theorem mvInf_mem_thetaStar {A : Type*} [MVAlgebra A] (hA : IsInVC A) {x y : A}
    (hx : x ∈ thetaStar A) (hy : y ∈ thetaStar A) : mvInf x y ∈ thetaStar A := by
  rw [mem_thetaStar_iff_mvNeg_mem_theta hA, mvNeg_mvInf]
  exact mvSup_mem_theta hA ((mem_thetaStar_iff_mvNeg_mem_theta hA x).mp hx)
    ((mem_thetaStar_iff_mvNeg_mem_theta hA y).mp hy)

/-- In any MV-algebra `A ∈ V(C)`, `thetaStar A` is closed under `mvSup`. -/
theorem mvSup_mem_thetaStar {A : Type*} [MVAlgebra A] (hA : IsInVC A) {x y : A}
    (hx : x ∈ thetaStar A) (hy : y ∈ thetaStar A) : mvSup x y ∈ thetaStar A := by
  rw [mem_thetaStar_iff_mvNeg_mem_theta hA, mvNeg_mvSup]
  exact mvInf_mem_theta hA ((mem_thetaStar_iff_mvNeg_mem_theta hA x).mp hx)
    ((mem_thetaStar_iff_mvNeg_mem_theta hA y).mp hy)

end DecompositionAndClosure

/-! ### Negation Closure Criterion and Chang's MV-Chain -/

section NegationClosureAndChangChain

/-- Identity `(x ⊕ x) ⊖ x = x ∧ ¬x` in every MV-algebra. -/
theorem mvSub_two_mvAdd_self_eq_mvInf_mvNeg {A : Type*} [MVAlgebra A] (x : A) :
    mvSub (mvAdd x x) x = mvInf x (mvNeg x) := by
  rw [mvInf_comm, mvInf_eq_mvMul_mvImp, mvImp_def, mvNeg_neg, mvMul_comm, ← mvSub_def]

/-- Distance identity `d(x, x ⊕ x) = x ∧ ¬x` in every MV-algebra. -/
theorem mvDist_two_mvAdd_self_eq_mvInf_mvNeg {A : Type*} [MVAlgebra A] (x : A) :
    mvDist x (mvAdd x x) = mvInf x (mvNeg x) := by
  rw [mvDist_def, mvLe_iff_mvSub_eq_zero.mp (mvLe_mvAdd_left x x), zero_mvAdd]
  exact mvSub_two_mvAdd_self_eq_mvInf_mvNeg x

/-- In any MV-algebra `A ∈ V(C)`, `x ∧ ¬x` belongs to `radical A` for every `x : A`. -/
theorem IsInVC.mvInf_mvNeg_self_mem_radical {A : Type*} [MVAlgebra A] (hA : IsInVC A) (x : A) :
    mvInf x (mvNeg x) ∈ radical A := by
  rw [hA.mem_radical_iff_mvMul_self_eq_zero, ← mvLe_zero_iff]
  have hle : mvLe (mvMul (mvInf x (mvNeg x)) (mvInf x (mvNeg x))) (mvMul x (mvNeg x)) :=
    mvMul_mono (mvInf_le_left x (mvNeg x)) (mvInf_le_right x (mvNeg x))
  rwa [mvMul_mvNeg_self] at hle

/-- In any MV-algebra `A ∈ V(C)`, `d(x, x ⊕ x)` belongs to `radical A` for every `x : A`. -/
theorem IsInVC.mvDist_two_mvAdd_self_mem_radical {A : Type*} [MVAlgebra A] (hA : IsInVC A)
    (x : A) : mvDist x (mvAdd x x) ∈ radical A :=
  mvDist_two_mvAdd_self_eq_mvInf_mvNeg x ▸ IsInVC.mvInf_mvNeg_self_mem_radical hA x

/-- An MV-algebra `A ∈ V(C)` is semisimple if and only if every element of `A` is Boolean. -/
theorem isInVC_isSemisimple_iff_forall_isBoolean {A : Type*} [MVAlgebra A] (hA : IsInVC A) :
    IsSemisimple A ↔ ∀ x : A, IsBoolean x := by
  rw [isSemisimple_iff]
  refine ⟨fun hss x ↦ ?_, fun hbool ↦ le_antisymm (fun x hx ↦ ?_) bot_le⟩
  · have hrad : mvInf x (mvNeg x) ∈ radical A := IsInVC.mvInf_mvNeg_self_mem_radical hA x
    rw [hss, Ideal.mem_bot] at hrad
    exact ((isBoolean_tfae x).out 4 1).mp hrad
  · have hle : mvLe x (mvNeg x) := by
      have h := (isInfinitesimal_iff_forall_mvNSMul_le_mvNeg x).mp
        (mem_radical_iff_isInfinitesimal.mp hx) 1
      rwa [mvNSMul_one] at h
    have hinf : mvInf x (mvNeg x) = mvZero := (hbool x).mvInf_mvNeg
    exact Ideal.mem_bot.mpr (hinf ▸ mvLe_antisymm (le_mvInf (mvLe_refl x) hle)
      (mvInf_le_left _ _))

/-- Five-way `List.TFAE` equivalence for an MV-algebra `A ∈ V(C)`: `theta A` is closed under
`mvNeg`, `theta A = thetaStar A`, `A` is semisimple, every element of `A` is Boolean, and
`theta A = Set.univ`. -/
theorem theta_closed_mvNeg_tfae {A : Type*} [MVAlgebra A] (hA : IsInVC A) :
    List.TFAE [∀ x ∈ theta A, mvNeg x ∈ theta A,
      theta A = thetaStar A,
      IsSemisimple A,
      ∀ x : A, IsBoolean x,
      theta A = Set.univ] := by
  have h13 : (∀ x ∈ theta A, mvNeg x ∈ theta A) → IsSemisimple A := fun hclosed ↦ by
    rw [isSemisimple_iff]
    refine le_antisymm (fun ε hε ↦ Ideal.mem_bot.mpr ?_) bot_le
    have hneg_mem : mvNeg ε ∈ theta A := hclosed ε (mem_theta_of_mem_radical hε)
    have hcor : mvNeg ε ∈ coradical A := mvNeg_mem_coradical_iff.mpr hε
    have h1 : mvNeg ε = mvOne := mem_coradical_and_mem_theta_iff.mp ⟨hcor, hneg_mem⟩
    simpa only [mvNeg_neg, mvNeg_one] using congrArg mvNeg h1
  have h45 : (∀ x : A, IsBoolean x) → theta A = Set.univ := fun hbool ↦
    Set.eq_univ_iff_forall.mpr fun x ↦ IsBoolean.mem_theta (hbool x)
  have h51 : theta A = Set.univ → ∀ x ∈ theta A, mvNeg x ∈ theta A := fun huniv x _ ↦
    huniv ▸ Set.mem_univ (mvNeg x)
  tfae_have 1 ↔ 2 := theta_closed_mvNeg_iff_eq_thetaStar hA
  tfae_have 1 → 3 := h13
  tfae_have 3 ↔ 4 := isInVC_isSemisimple_iff_forall_isBoolean hA
  tfae_have 4 → 5 := h45
  tfae_have 5 → 1 := h51
  tfae_finish

/-- In any MV-algebra `A ∈ V(C)`, `theta A` is closed under negation if and only if `A` is
semisimple. -/
theorem theta_closed_mvNeg_iff_isSemisimple {A : Type*} [MVAlgebra A] (hA : IsInVC A) :
    (∀ x ∈ theta A, mvNeg x ∈ theta A) ↔ IsSemisimple A :=
  (theta_closed_mvNeg_tfae hA).out 1 3

/-- In any MV-algebra `A ∈ V(C)`, `theta A` is closed under negation if and only if every element
of `A` is Boolean. -/
theorem theta_closed_mvNeg_iff_forall_isBoolean {A : Type*} [MVAlgebra A] (hA : IsInVC A) :
    (∀ x ∈ theta A, mvNeg x ∈ theta A) ↔ ∀ x : A, IsBoolean x :=
  (theta_closed_mvNeg_tfae hA).out 1 4

/-- In any MV-algebra `A ∈ V(C)`, `theta A = Set.univ` if and only if every element of `A` is
Boolean. -/
theorem theta_eq_univ_iff_forall_isBoolean {A : Type*} [MVAlgebra A] (hA : IsInVC A) :
    theta A = Set.univ ↔ ∀ x : A, IsBoolean x :=
  (theta_closed_mvNeg_tfae hA).out 5 4

/-- Chang's MV-chain `MVAlgebra.ChangChain` belongs to Chang's variety $V(C)$. -/
theorem isInVC_changChain : IsInVC ChangChain :=
  isPerfect_changChain.isInVC

/-- Membership characterization of `theta ChangChain`: an element of `ChangChain` lies in
`theta ChangChain` if and only if it belongs to `radical ChangChain` or equals `mvOne`. -/
theorem mem_theta_changChain_iff {x : ChangChain} :
    x ∈ theta ChangChain ↔ x ∈ radical ChangChain ∨ x = mvOne :=
  mem_theta_iff_mem_radical_or_eq_one_of_isMVChain isInVC_changChain ChangChain.isMVChain

/-- Set equality `theta ChangChain = (radical ChangChain : Set ChangChain) ∪ {mvOne}`. -/
theorem theta_changChain_eq :
    theta ChangChain = (radical ChangChain : Set ChangChain) ∪ {mvOne} :=
  Set.ext fun _ ↦ mem_theta_changChain_iff

/-- First-coordinate characterization of `theta ChangChain`: `x ∈ theta ChangChain` if and only if
`(ofLex x.1).1 = 0 ∨ x = mvOne`. -/
theorem mem_theta_changChain_iff_fst_eq_zero {x : ChangChain} :
    x ∈ theta ChangChain ↔ (ofLex x.1).1 = 0 ∨ x = mvOne :=
  mem_theta_changChain_iff.trans
    (or_congr_left ChangChain.mem_infinitesimalIdeal_iff)

/-- Explicit coordinate description of `theta ChangChain` as
`{(0, n) | n ∈ ℕ} ∪ {(1, 0)}`. -/
theorem mem_theta_changChain_iff_exists_nat {x : ChangChain} :
    x ∈ theta ChangChain ↔ (∃ n : ℕ, x.1 = toLex (0, (n : ℤ))) ∨ x.1 = toLex (1, 0) := by
  rw [mem_theta_changChain_iff_fst_eq_zero]
  have hmvOne : (mvOne : ChangChain).1 = toLex (1, 0) := coe_mvOne_icc
  refine ⟨fun h ↦ h.elim (fun hx0 ↦ Or.inl ?_) (fun h1 ↦ Or.inr (h1 ▸ hmvOne)),
    fun h ↦ h.elim (fun ⟨n, hn⟩ ↦ Or.inl ?_) (fun h1 ↦ Or.inr ?_)⟩
  · have hnonneg : (0 : ℤ) ≤ (ofLex x.1).2 := by
      rcases Prod.Lex.le_iff.mp x.2.1 with hlt | ⟨_, hle⟩
      · simp [hx0] at hlt
      · exact hle
    refine ⟨(ofLex x.1).2.toNat, ?_⟩
    apply ofLex.injective
    exact Prod.ext hx0 (Int.toNat_of_nonneg hnonneg).symm
  · rw [hn]; rfl
  · exact Subtype.ext (h1.trans hmvOne.symm)

/-- The infinitesimal generator `ChangChain.eps = (0, 1)` belongs to `theta ChangChain`. -/
theorem changChain_eps_mem_theta : ChangChain.eps ∈ theta ChangChain :=
  mem_theta_of_mem_radical (ChangChain.mem_infinitesimalIdeal_iff.mpr rfl)

/-- The negated generator `mvNeg ChangChain.eps = (1, -1)` does not belong to
`theta ChangChain`. -/
theorem mvNeg_changChain_eps_notMem_theta : mvNeg ChangChain.eps ∉ theta ChangChain := by
  intro hmem
  have hrad : ChangChain.eps ∈ radical ChangChain :=
    ChangChain.mem_infinitesimalIdeal_iff.mpr rfl
  have hcor : mvNeg ChangChain.eps ∈ coradical ChangChain :=
    mvNeg_mem_coradical_iff.mpr hrad
  have h1 : mvNeg ChangChain.eps = mvOne :=
    mem_coradical_and_mem_theta_iff.mp ⟨hcor, hmem⟩
  have h0 : ChangChain.eps = mvZero := by
    simpa only [mvNeg_neg, mvNeg_one] using congrArg mvNeg h1
  exact ChangChain.eps_ne_mvZero h0

/-- Counterexample showing `theta A` is not closed under negation in general for `A ∈ V(C)`. -/
theorem theta_changChain_not_closed_mvNeg :
    ¬ ∀ x ∈ theta ChangChain, mvNeg x ∈ theta ChangChain := fun h ↦
  mvNeg_changChain_eps_notMem_theta (h ChangChain.eps changChain_eps_mem_theta)

/-- `theta ChangChain` is strictly distinct from `thetaStar ChangChain`. -/
theorem theta_changChain_ne_thetaStar : theta ChangChain ≠ thetaStar ChangChain :=
  mt (theta_closed_mvNeg_iff_eq_thetaStar isInVC_changChain).mpr
    theta_changChain_not_closed_mvNeg

/-- `theta ChangChain` is a proper subset of `ChangChain`. -/
theorem theta_changChain_ne_univ : theta ChangChain ≠ Set.univ := fun h ↦
  mvNeg_changChain_eps_notMem_theta (h ▸ Set.mem_univ (mvNeg ChangChain.eps))

end NegationClosureAndChangChain

end Papers.arxiv_2409_08682
