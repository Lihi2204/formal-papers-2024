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

public import Papers.arxiv_2405_19105.Shelves

/-!
# Derived Shelves, Racks, and Drinfel'd Twist Decompositions

This module formalizes the derived shelf and rack constructions from Section 1.2 of
Andrea Albano, Marzia Mazzotta, and Paola Stefanelli, *Reflections to set-theoretic solutions of
the Yang-Baxter equation* (`arXiv:2405.19105`): the associated left shelf `(X, ▷_r)` and right
shelf `(X, ◁_r)` of one-sided non-degenerate solutions, the Drinfel'd twist description
(`λ_x ∈ Aut(X, ▷_r)` and `ρ_x ∈ Aut(X, ◁_r)`), the associated left/right derived solutions,
the bijective-solution rack upgrade, and the triviality specializations for involutive and
idempotent solutions.

## Main declarations

- `Papers.«arxiv-2405.19105».flipSol`: conjugation of a map `r : X × X → X × X` by `Prod.swap`,
  providing duality between left and right derived operations.
- `Papers.«arxiv-2405.19105».leftDerivedOp`,
  `Papers.«arxiv-2405.19105».ybeLeft_map_leftDerivedOp`,
  `Papers.«arxiv-2405.19105».ybeRight_eq_leftDerivedOp`,
  `Papers.«arxiv-2405.19105».leftDerivedOp_self_distrib`,
  `Papers.«arxiv-2405.19105».LeftDerived`, `Papers.«arxiv-2405.19105».LeftDerivedRack`,
  `Papers.«arxiv-2405.19105».leftDerivedSol`: associated left shelf/rack, Drinfel'd twist, and
  left derived solution.
- `Papers.«arxiv-2405.19105».rightDerivedOp`,
  `Papers.«arxiv-2405.19105».ybeRight_map_rightDerivedOp`,
  `Papers.«arxiv-2405.19105».ybeLeft_eq_rightDerivedOp`,
  `Papers.«arxiv-2405.19105».rightDerivedOp_self_distribR`,
  `Papers.«arxiv-2405.19105».RightDerived`, `Papers.«arxiv-2405.19105».RightDerivedRack`,
  `Papers.«arxiv-2405.19105».rightDerivedSol`: associated right shelf/rack, Drinfel'd twist,
  and right derived solution.
- `Papers.«arxiv-2405.19105».leftDerivedOp_eq_of_involutive`,
  `Papers.«arxiv-2405.19105».rightDerivedOp_eq_of_involutive`,
  `Papers.«arxiv-2405.19105».leftDerivedOp_eq_of_idempotent`,
  `Papers.«arxiv-2405.19105».rightDerivedOp_eq_of_idempotent`: trivial rack and trivial shelf
  specializations for involutive and idempotent solutions.

## Source correspondence

- `\label{YBE_and_shelf}` (converse) and Section 1.2 (right shelf `◁_r`):
  `leftDerivedOp`, `leftDerivedOp_self_distrib`, `LeftDerived`, `leftDerivedSol`,
  `rightDerivedOp`, `rightDerivedOp_self_distribR`, `RightDerived`, `rightDerivedSol`.
- `\label{sol:lnd}`: `ybeLeft_map_leftDerivedOp`, `ybeRight_eq_leftDerivedOp`,
  `ybeRight_map_rightDerivedOp`, `ybeLeft_eq_rightDerivedOp`.
- Section 1.2 / Section 2 (`[DoRySt24x, Corollary 2.16]`): `LeftDerivedRack`, `RightDerivedRack`,
  `isNondegenerateYBESolution_leftDerivedSol_of_bijective`,
  `isNondegenerateYBESolution_rightDerivedSol_of_bijective`.
- Section 1.2 (`r` involutive) and Section 2 (`r` idempotent):
  `leftDerivedOp_eq_of_involutive`, `rightDerivedOp_eq_of_involutive`,
  `leftDerivedOp_eq_of_idempotent`, `rightDerivedOp_eq_of_idempotent`.
-/

@[expose] public section

namespace Papers.arxiv_2405_19105

open YangBaxter
open scoped Quandles
open scoped Papers.arxiv_2405_19105

/-! ### Flip Duality Between Left and Right Maps -/

section FlipDuality
variable {X : Type*}

/-- Conjugate of $r : X \times X \to X \times X$ by `Prod.swap`, exchanging left and right
translations $\lambda$ and $\rho$. -/
def flipSol (r : X × X → X × X) (p : X × X) : X × X :=
  Prod.swap (r (Prod.swap p))

lemma flipSol_def (r : X × X → X × X) (p : X × X) :
    flipSol r p = Prod.swap (r (Prod.swap p)) := rfl

@[simp, grind =] lemma flipSol_apply (r : X × X → X × X) (x y : X) :
    flipSol r (x, y) = (ybeRight r x y, ybeLeft r y x) := rfl

@[simp] lemma flipSol_flipSol (r : X × X → X × X) : flipSol (flipSol r) = r := by
  funext ⟨x, y⟩
  simp [flipSol]

@[grind =] lemma ybeLeft_flipSol (r : X × X → X × X) (x y : X) :
    ybeLeft (flipSol r) x y = ybeRight r x y := rfl

@[grind =] lemma ybeRight_flipSol (r : X × X → X × X) (y x : X) :
    ybeRight (flipSol r) y x = ybeLeft r y x := rfl

theorem isYBESolution_flipSol_iff (r : X × X → X × X) :
    IsYBESolution (flipSol r) ↔ IsYBESolution r := by
  rw [isYBESolution_iff_y1_y2_y3, isYBESolution_iff_y1_y2_y3]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun x y z ↦ h3 z y x, fun x y z ↦ (h2 z y x).symm, fun x y z ↦ h1 z y x⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun x y z ↦ h3 z y x, fun x y z ↦ (h2 z y x).symm, fun x y z ↦ h1 z y x⟩

theorem isLeftNondegenerate_flipSol_iff (r : X × X → X × X) :
    IsLeftNondegenerate (flipSol r) ↔ IsRightNondegenerate r := Iff.rfl

theorem isRightNondegenerate_flipSol_iff (r : X × X → X × X) :
    IsRightNondegenerate (flipSol r) ↔ IsLeftNondegenerate r := Iff.rfl

theorem isLeftNondegenerateYBESolution_flipSol_iff (r : X × X → X × X) :
    IsLeftNondegenerateYBESolution (flipSol r) ↔ IsRightNondegenerateYBESolution r := by
  simp only [isLeftNondegenerateYBESolution_iff, isRightNondegenerateYBESolution_iff,
    isYBESolution_flipSol_iff, isLeftNondegenerate_flipSol_iff]

theorem bijective_flipSol_iff (r : X × X → X × X) :
    Function.Bijective (flipSol r) ↔ Function.Bijective r := by
  have heq : flipSol r = Prod.swap ∘ r ∘ Prod.swap := rfl
  rw [heq]
  constructor
  · intro h
    have hcomp : Prod.swap ∘ (Prod.swap ∘ r ∘ Prod.swap) ∘ Prod.swap = r := by
      funext ⟨x, y⟩; simp
    rw [← hcomp]
    exact (Equiv.prodComm X X).bijective.comp (h.comp (Equiv.prodComm X X).bijective)
  · intro h
    exact (Equiv.prodComm X X).bijective.comp (h.comp (Equiv.prodComm X X).bijective)

theorem isInvolutiveYBESolution_flipSol_iff (r : X × X → X × X) :
    IsInvolutiveYBESolution (flipSol r) ↔ IsInvolutiveYBESolution r := by
  simp only [isInvolutiveYBESolution_iff, isYBESolution_flipSol_iff]
  constructor
  · intro ⟨hsol, hinv⟩
    refine ⟨hsol, fun p ↦ ?_⟩
    have hp := congr_arg Prod.swap (hinv (Prod.swap p))
    simpa [flipSol] using hp
  · intro ⟨hsol, hinv⟩
    refine ⟨hsol, fun p ↦ ?_⟩
    simp [flipSol, hinv (Prod.swap p)]

theorem isIdempotentYBESolution_flipSol_iff (r : X × X → X × X) :
    IsIdempotentYBESolution (flipSol r) ↔ IsIdempotentYBESolution r := by
  simp only [isIdempotentYBESolution_iff, isYBESolution_flipSol_iff]
  constructor
  · intro ⟨hsol, hid⟩
    refine ⟨hsol, fun p ↦ ?_⟩
    have hp := congr_arg Prod.swap (hid (Prod.swap p))
    simpa [flipSol] using hp
  · intro ⟨hsol, hid⟩
    refine ⟨hsol, fun p ↦ ?_⟩
    simp [flipSol, hid (Prod.swap p)]

end FlipDuality

/-! ### Left Derived Shelf, Rack, and Twist -/

section LeftDerivedSection
variable {X : Type*}

/-- Left derived binary operation $x \triangleright_r y = \lambda_x \rho_{\lambda_y^{-1}(x)}(y)$
for a left non-degenerate map $r : X \times X \to X \times X$. -/
noncomputable def leftDerivedOp {r : X × X → X × X} (hl : IsLeftNondegenerate r)
    (x y : X) : X :=
  ybeLeft r x (ybeRight r ((ybeLeftEquiv hl y).symm x) y)

lemma leftDerivedOp_def {r : X × X → X × X} (hl : IsLeftNondegenerate r) (x y : X) :
    leftDerivedOp hl x y = ybeLeft r x (ybeRight r ((ybeLeftEquiv hl y).symm x) y) := rfl

/-- Drinfel'd twist formula: every $\lambda_a$ preserves the left derived operation
`leftDerivedOp` (Theorem 1.2 / `\label{sol:lnd}`, part 1). -/
theorem ybeLeft_map_leftDerivedOp {r : X × X → X × X} (hsol : IsLeftNondegenerateYBESolution r)
    (a x y : X) :
    ybeLeft r a (leftDerivedOp hsol.2 x y) =
      leftDerivedOp hsol.2 (ybeLeft r a x) (ybeLeft r a y) := by
  let u : X := (ybeLeftEquiv hsol.2 y).symm x
  have hu : ybeLeft r y u = x := ybeLeft_ybeLeftEquiv_symm hsol.2 y x
  have h1 : ybeLeft r (ybeLeft r a y) (ybeLeft r (ybeRight r y a) u) = ybeLeft r a x := by
    rw [← ybe_y1 hsol.1 a y u, hu]
  have hsymm : (ybeLeftEquiv hsol.2 (ybeLeft r a y)).symm (ybeLeft r a x) =
      ybeLeft r (ybeRight r y a) u :=
    (ybeLeftEquiv hsol.2 (ybeLeft r a y)).symm_apply_eq.mpr h1.symm
  have h2 : ybeRight r (ybeLeft r (ybeRight r y a) u) (ybeLeft r a y) =
      ybeLeft r (ybeRight r x a) (ybeRight r u y) := by
    have hy2 := (ybe_y2 hsol.1 a y u).symm
    rwa [hu] at hy2
  rw [leftDerivedOp_def, leftDerivedOp_def, hsymm, h2]
  exact ybe_y1 hsol.1 a x (ybeRight r u y)

/-- Expresses $\rho_y(x)$ via the left derived operation and left translations:
$\rho_y(x) = \lambda_{\lambda_x(y)}^{-1}(\lambda_x(y) \triangleright_r x)$
(`\label{sol:lnd}`, part 1). -/
theorem ybeRight_eq_leftDerivedOp {r : X × X → X × X} (hl : IsLeftNondegenerate r)
    (x y : X) :
    ybeRight r y x =
      (ybeLeftEquiv hl (ybeLeft r x y)).symm (leftDerivedOp hl (ybeLeft r x y) x) := by
  rw [leftDerivedOp_def, ybeLeftEquiv_symm_ybeLeft, ybeLeftEquiv_symm_ybeLeft]

/-- Left self-distributivity of the left derived operation $\triangleright_r$
(`\label{YBE_and_shelf}`). -/
theorem leftDerivedOp_self_distrib {r : X × X → X × X} (hsol : IsLeftNondegenerateYBESolution r)
    (x y z : X) :
    leftDerivedOp hsol.2 x (leftDerivedOp hsol.2 y z) =
      leftDerivedOp hsol.2 (leftDerivedOp hsol.2 x y) (leftDerivedOp hsol.2 x z) := by
  let w : X := (ybeLeftEquiv hsol.2 z).symm y
  have hw : ybeLeft r z w = y := ybeLeft_ybeLeftEquiv_symm hsol.2 z y
  let u : X := (ybeLeftEquiv hsol.2 y).symm x
  have hu : ybeLeft r y u = x := ybeLeft_ybeLeftEquiv_symm hsol.2 y x
  let u' : X := (ybeLeftEquiv hsol.2 (ybeRight r w z)).symm u
  have hu' : ybeLeft r (ybeRight r w z) u' = u :=
    ybeLeft_ybeLeftEquiv_symm hsol.2 (ybeRight r w z) u
  have hv_eq : ybeLeft r z (ybeLeft r w u') = x := by
    rw [ybe_y1 hsol.1 z w u', hw, hu']
    exact hu
  have hv : (ybeLeftEquiv hsol.2 z).symm x = ybeLeft r w u' :=
    (ybeLeftEquiv hsol.2 z).symm_apply_eq.mpr hv_eq.symm
  have hs_eq : ybeLeft r (leftDerivedOp hsol.2 y z)
      (ybeLeft r (ybeRight r (ybeRight r w z) y) u') = x := by
    have hy1 := (ybe_y1 hsol.1 y (ybeRight r w z) u').symm
    rw [hu', hu] at hy1
    simpa only [leftDerivedOp_def] using hy1
  have hs : (ybeLeftEquiv hsol.2 (leftDerivedOp hsol.2 y z)).symm x =
      ybeLeft r (ybeRight r (ybeRight r w z) y) u' :=
    (ybeLeftEquiv hsol.2 (leftDerivedOp hsol.2 y z)).symm_apply_eq.mpr hs_eq.symm
  have hm_eq : ybeLeft r (ybeRight r (ybeLeft r w u') z) (ybeRight r u' w) =
      ybeRight r u y := by
    have hy2 := ybe_y2 hsol.1 z w u'
    rwa [hu', hw] at hy2
  have hm : (ybeLeftEquiv hsol.2 (ybeRight r (ybeLeft r w u') z)).symm (ybeRight r u y) =
      ybeRight r u' w :=
    (ybeLeftEquiv hsol.2 (ybeRight r (ybeLeft r w u') z)).symm_apply_eq.mpr hm_eq.symm
  have hlhs : leftDerivedOp hsol.2 x (leftDerivedOp hsol.2 y z) =
      ybeLeft r x (ybeLeft r (ybeRight r u y) (ybeRight r u' (ybeRight r w z))) := by
    rw [leftDerivedOp_def, hs]
    have hy2 := ybe_y2 hsol.1 y (ybeRight r w z) u'
    rw [hu'] at hy2
    have hyz : leftDerivedOp hsol.2 y z = ybeLeft r y (ybeRight r w z) := rfl
    rw [hyz, hy2]
  have hrhs : leftDerivedOp hsol.2 (leftDerivedOp hsol.2 x y) (leftDerivedOp hsol.2 x z) =
      ybeLeft r x (ybeLeft r (ybeRight r u y) (ybeRight r u' (ybeRight r w z))) := by
    have hxy : leftDerivedOp hsol.2 x y = ybeLeft r x (ybeRight r u y) := rfl
    have hxz : leftDerivedOp hsol.2 x z = ybeLeft r x (ybeRight r (ybeLeft r w u') z) := by
      simp only [leftDerivedOp_def, hv]
    rw [hxy, hxz, ← ybeLeft_map_leftDerivedOp hsol]
    congr 1
    rw [leftDerivedOp_def, hm, ← ybe_y3 hsol.1 z w u']
  exact hlhs.trans hrhs.symm

/-- Type wrapper equipping the carrier of a left non-degenerate YBE solution `(X, r)` with its
associated left shelf structure `(X, ▷_r)`. -/
@[ext]
structure LeftDerived {X : Type*} {r : X × X → X × X}
    (hsol : IsLeftNondegenerateYBESolution r) where
  /-- Wraps an element of `X`. -/
  ofVal ::
  /-- Underlying element in `X`. -/
  val : X

namespace LeftDerived
variable {r : X × X → X × X} (hsol : IsLeftNondegenerateYBESolution r)

/-- Canonical bijection between `LeftDerived hsol` and `X`. -/
def equiv : LeftDerived hsol ≃ X := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] lemma equiv_apply (x : LeftDerived hsol) : equiv hsol x = x.val := rfl

@[simp, grind =] lemma equiv_symm_apply (x : X) : (equiv hsol).symm x = ofVal x := rfl

/-- Left shelf structure `(X, ▷_r)` associated to a left non-degenerate YBE solution. -/
noncomputable instance instShelf : Shelf (LeftDerived hsol) where
  act x y := ofVal (leftDerivedOp hsol.2 x.val y.val)
  self_distrib {x y z} := LeftDerived.ext (leftDerivedOp_self_distrib hsol x.val y.val z.val)

@[simp, grind =] lemma act_val (x y : LeftDerived hsol) :
    (x ◃ y).val = leftDerivedOp hsol.2 x.val y.val := rfl

/-- Left translation $\lambda_x$ as an automorphism of the associated left shelf `(X, ▷_r)`. -/
noncomputable def twistEquiv (x : X) : LeftDerived hsol ≃◃ LeftDerived hsol where
  toEquiv := (equiv hsol).trans ((ybeLeftEquiv hsol.2 x).trans (equiv hsol).symm)
  map_act' {a b} := LeftDerived.ext (ybeLeft_map_leftDerivedOp hsol x a.val b.val)

@[simp, grind =] lemma twistEquiv_val (x : X) (y : LeftDerived hsol) :
    (twistEquiv hsol x y).val = ybeLeft r x y.val := rfl

@[simp, grind =] lemma twistEquiv_symm_val (x : X) (y : LeftDerived hsol) :
    ((twistEquiv hsol x).symm y).val = (ybeLeftEquiv hsol.2 x).symm y.val := rfl

end LeftDerived

/-- Left derived solution $r_\triangleright(x, y) = (y, y \triangleright_r x)$ on $X$ associated
to a left non-degenerate map $r : X \times X \to X \times X$. -/
noncomputable def leftDerivedSol {r : X × X → X × X} (hl : IsLeftNondegenerate r)
    (p : X × X) : X × X :=
  (p.2, leftDerivedOp hl p.2 p.1)

lemma leftDerivedSol_def {r : X × X → X × X} (hl : IsLeftNondegenerate r) (p : X × X) :
    leftDerivedSol hl p = (p.2, leftDerivedOp hl p.2 p.1) := rfl

@[simp, grind =] lemma leftDerivedSol_apply {r : X × X → X × X} (hl : IsLeftNondegenerate r)
    (x y : X) : leftDerivedSol hl (x, y) = (y, leftDerivedOp hl y x) := rfl

/-- Canonical solution isomorphism between `leftShelfSol (LeftDerived hsol)` and
`leftDerivedSol hsol.2`. -/
noncomputable def leftDerivedSolEquiv {r : X × X → X × X}
    (hsol : IsLeftNondegenerateYBESolution r) :
    SolEquiv (leftShelfSol (LeftDerived hsol)) (leftDerivedSol hsol.2) where
  toEquiv := LeftDerived.equiv hsol
  map_sol _ _ := rfl

/-- The left derived solution $r_\triangleright$ of a left non-degenerate YBE solution is a left
non-degenerate YBE solution (`\label{YBE_and_shelf}`). -/
theorem isLeftNondegenerateYBESolution_leftDerivedSol {r : X × X → X × X}
    (hsol : IsLeftNondegenerateYBESolution r) :
    IsLeftNondegenerateYBESolution (leftDerivedSol hsol.2) := by
  have h0 : IsLeftNondegenerateYBESolution (leftShelfSol (LeftDerived hsol)) :=
    isLeftNondegenerateYBESolution_leftShelfSol (LeftDerived hsol)
  have heq := leftDerivedSolEquiv hsol
  refine ⟨(heq.isYBESolution_iff).mp h0.1, fun x ↦ ?_⟩
  have h1 := h0.2 (LeftDerived.ofVal x)
  have hfun : ybeLeft (leftDerivedSol hsol.2) x =
      (LeftDerived.equiv hsol) ∘ ybeLeft (leftShelfSol (LeftDerived hsol)) (LeftDerived.ofVal x) ∘
        (LeftDerived.equiv hsol).symm := by
    funext y; rfl
  rw [hfun]
  exact (LeftDerived.equiv hsol).bijective.comp
    (h1.comp (LeftDerived.equiv hsol).symm.bijective)

/-- Inverse left derived operation for a bijective left non-degenerate solution:
$x \triangleright_r^{-1} z = (r^{-1}(x, \lambda_x^{-1}(z)))_1$. -/
noncomputable def leftDerivedInvOp {r : X × X → X × X} (hl : IsLeftNondegenerate r)
    (hbij : Function.Bijective r) (x z : X) : X :=
  ((Equiv.ofBijective r hbij).symm (x, (ybeLeftEquiv hl x).symm z)).1

lemma leftDerivedInvOp_def {r : X × X → X × X} (hl : IsLeftNondegenerate r)
    (hbij : Function.Bijective r) (x z : X) :
    leftDerivedInvOp hl hbij x z =
      ((Equiv.ofBijective r hbij).symm (x, (ybeLeftEquiv hl x).symm z)).1 := rfl

lemma leftDerivedInvOp_leftDerivedOp {r : X × X → X × X} (hl : IsLeftNondegenerate r)
    (hbij : Function.Bijective r) (x y : X) :
    leftDerivedInvOp hl hbij x (leftDerivedOp hl x y) = y := by
  let er := Equiv.ofBijective r hbij
  let u := (ybeLeftEquiv hl y).symm x
  have hr : r (y, u) = (x, (ybeLeftEquiv hl x).symm (leftDerivedOp hl x y)) := by
    apply Prod.ext
    · exact ybeLeft_ybeLeftEquiv_symm hl y x
    · exact (ybeLeftEquiv_symm_ybeLeft hl x (ybeRight r u y)).symm
  have hinv := congr_arg (fun p ↦ (er.symm p).1) hr
  have hlhs : (er.symm (r (y, u))).1 = y := congr_arg Prod.fst (er.symm_apply_apply (y, u))
  exact hinv.symm.trans hlhs

lemma leftDerivedOp_leftDerivedInvOp {r : X × X → X × X} (hl : IsLeftNondegenerate r)
    (hbij : Function.Bijective r) (x z : X) :
    leftDerivedOp hl x (leftDerivedInvOp hl hbij x z) = z := by
  let er := Equiv.ofBijective r hbij
  let p := er.symm (x, (ybeLeftEquiv hl x).symm z)
  have hr : r p = (x, (ybeLeftEquiv hl x).symm z) := er.apply_symm_apply _
  have h1 : ybeLeft r p.1 p.2 = x := congr_arg Prod.fst hr
  have h2 : ybeRight r p.2 p.1 = (ybeLeftEquiv hl x).symm z := congr_arg Prod.snd hr
  have hu : (ybeLeftEquiv hl p.1).symm x = p.2 :=
    (ybeLeftEquiv hl p.1).symm_apply_eq.mpr h1.symm
  change ybeLeft r x (ybeRight r ((ybeLeftEquiv hl p.1).symm x) p.1) = z
  rw [hu, h2, ybeLeft_ybeLeftEquiv_symm]

/-- Type wrapper equipping the carrier of a bijective left non-degenerate solution `(X, r)` with
its left rack structure `(X, ▷_r)` (`[DoRySt24x, Corollary 2.16]`). -/
@[ext]
structure LeftDerivedRack {X : Type*} {r : X × X → X × X}
    (hsol : IsLeftNondegenerateYBESolution r) (hbij : Function.Bijective r) where
  /-- Wraps an element of `X`. -/
  ofVal ::
  /-- Underlying element in `X`. -/
  val : X

namespace LeftDerivedRack
variable {r : X × X → X × X} (hsol : IsLeftNondegenerateYBESolution r)
  (hbij : Function.Bijective r)

/-- Canonical bijection between `LeftDerivedRack hsol hbij` and `X`. -/
def equiv : LeftDerivedRack hsol hbij ≃ X := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] lemma equiv_apply (x : LeftDerivedRack hsol hbij) :
    equiv hsol hbij x = x.val := rfl

@[simp, grind =] lemma equiv_symm_apply (x : X) :
    (equiv hsol hbij).symm x = ofVal x := rfl

/-- Left rack structure `(X, ▷_r)` associated to a bijective left non-degenerate solution. -/
noncomputable instance instRack : Rack (LeftDerivedRack hsol hbij) where
  act x y := ofVal (leftDerivedOp hsol.2 x.val y.val)
  self_distrib {x y z} :=
    LeftDerivedRack.ext (leftDerivedOp_self_distrib hsol x.val y.val z.val)
  invAct x z := ofVal (leftDerivedInvOp hsol.2 hbij x.val z.val)
  left_inv x y := LeftDerivedRack.ext (leftDerivedInvOp_leftDerivedOp hsol.2 hbij x.val y.val)
  right_inv x z := LeftDerivedRack.ext (leftDerivedOp_leftDerivedInvOp hsol.2 hbij x.val z.val)

@[simp, grind =] lemma act_val (x y : LeftDerivedRack hsol hbij) :
    (x ◃ y).val = leftDerivedOp hsol.2 x.val y.val := rfl

@[simp, grind =] lemma invAct_val (x z : LeftDerivedRack hsol hbij) :
    (x ◃⁻¹ z).val = leftDerivedInvOp hsol.2 hbij x.val z.val := rfl

/-- Canonical solution isomorphism between `leftShelfSol (LeftDerivedRack hsol hbij)` and
`leftDerivedSol hsol.2`. -/
noncomputable def leftDerivedSolEquiv :
    SolEquiv (leftShelfSol (LeftDerivedRack hsol hbij)) (leftDerivedSol hsol.2) where
  toEquiv := equiv hsol hbij
  map_sol _ _ := rfl

end LeftDerivedRack

/-- Every left multiplication $L_x(y) = x \triangleright_r y$ of a bijective left non-degenerate
solution is bijective. -/
theorem bijective_leftDerivedOp {r : X × X → X × X} (hl : IsLeftNondegenerate r)
    (hbij : Function.Bijective r) (x : X) :
    Function.Bijective (leftDerivedOp hl x) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨leftDerivedInvOp hl hbij x,
      leftDerivedInvOp_leftDerivedOp hl hbij x,
      leftDerivedOp_leftDerivedInvOp hl hbij x⟩

/-- The left derived solution $r_\triangleright$ of a bijective left non-degenerate YBE solution is
bijective and non-degenerate. -/
theorem bijective_leftDerivedSol_of_bijective {r : X × X → X × X}
    (hsol : IsLeftNondegenerateYBESolution r) (hbij : Function.Bijective r) :
    Function.Bijective (leftDerivedSol hsol.2) := by
  have heq := LeftDerivedRack.leftDerivedSolEquiv hsol hbij
  exact (heq.bijective_iff).mp (bijective_leftShelfSol (LeftDerivedRack hsol hbij))

theorem isNondegenerateYBESolution_leftDerivedSol_of_bijective {r : X × X → X × X}
    (hsol : IsLeftNondegenerateYBESolution r) (hbij : Function.Bijective r) :
    IsNondegenerateYBESolution (leftDerivedSol hsol.2) := by
  have hbase := isLeftNondegenerateYBESolution_leftDerivedSol hsol
  exact ⟨hbase.1, hbase.2, fun x ↦ bijective_leftDerivedOp hsol.2 hbij x⟩

end LeftDerivedSection

/-! ### Right Derived Shelf, Rack, and Twist -/

section RightDerivedSection
variable {X : Type*}

/-- Right derived binary operation $x \triangleleft_r y = \rho_y \lambda_{\rho_x^{-1}(y)}(x)$
for a right non-degenerate map $r : X \times X \to X \times X$. -/
noncomputable def rightDerivedOp {r : X × X → X × X} (hr : IsRightNondegenerate r)
    (x y : X) : X :=
  ybeRight r y (ybeLeft r ((ybeRightEquiv hr x).symm y) x)

lemma rightDerivedOp_def {r : X × X → X × X} (hr : IsRightNondegenerate r) (x y : X) :
    rightDerivedOp hr x y = ybeRight r y (ybeLeft r ((ybeRightEquiv hr x).symm y) x) := rfl

lemma rightDerivedOp_eq_leftDerivedOp_flipSol {r : X × X → X × X}
    (hr : IsRightNondegenerate r) (x y : X) :
    rightDerivedOp hr x y =
      leftDerivedOp ((isLeftNondegenerate_flipSol_iff r).mpr hr) y x := rfl

/-- Drinfel'd twist formula: every $\rho_a$ preserves the right derived operation
`rightDerivedOp` (`\label{sol:lnd}`, part 2). -/
theorem ybeRight_map_rightDerivedOp {r : X × X → X × X}
    (hsol : IsRightNondegenerateYBESolution r) (a x y : X) :
    ybeRight r a (rightDerivedOp hsol.2 x y) =
      rightDerivedOp hsol.2 (ybeRight r a x) (ybeRight r a y) := by
  have hflip : IsLeftNondegenerateYBESolution (flipSol r) :=
    (isLeftNondegenerateYBESolution_flipSol_iff r).mpr hsol
  simpa only [rightDerivedOp_eq_leftDerivedOp_flipSol, ybeLeft_flipSol] using
    ybeLeft_map_leftDerivedOp hflip a y x

/-- Expresses $\lambda_x(y)$ via the right derived operation and right translations:
$\lambda_x(y) = \rho_{\rho_y(x)}^{-1}(y \triangleleft_r \rho_y(x))$ (`\label{sol:lnd}`, part 2). -/
theorem ybeLeft_eq_rightDerivedOp {r : X × X → X × X} (hr : IsRightNondegenerate r) (x y : X) :
    ybeLeft r x y =
      (ybeRightEquiv hr (ybeRight r y x)).symm (rightDerivedOp hr y (ybeRight r y x)) := by
  rw [rightDerivedOp_def, ybeRightEquiv_symm_ybeRight, ybeRightEquiv_symm_ybeRight]

/-- Right self-distributivity of the right derived operation $\triangleleft_r$. -/
theorem rightDerivedOp_self_distribR {r : X × X → X × X}
    (hsol : IsRightNondegenerateYBESolution r) (x y z : X) :
    rightDerivedOp hsol.2 (rightDerivedOp hsol.2 x y) z =
      rightDerivedOp hsol.2 (rightDerivedOp hsol.2 x z) (rightDerivedOp hsol.2 y z) := by
  have hflip : IsLeftNondegenerateYBESolution (flipSol r) :=
    (isLeftNondegenerateYBESolution_flipSol_iff r).mpr hsol
  simpa only [rightDerivedOp_eq_leftDerivedOp_flipSol] using
    leftDerivedOp_self_distrib hflip z y x

/-- Type wrapper equipping the carrier of a right non-degenerate YBE solution `(X, r)` with its
associated right shelf structure `(X, ◁_r)`. -/
@[ext]
structure RightDerived {X : Type*} {r : X × X → X × X}
    (hsol : IsRightNondegenerateYBESolution r) where
  /-- Wraps an element of `X`. -/
  ofVal ::
  /-- Underlying element in `X`. -/
  val : X

namespace RightDerived
variable {r : X × X → X × X} (hsol : IsRightNondegenerateYBESolution r)

/-- Canonical bijection between `RightDerived hsol` and `X`. -/
def equiv : RightDerived hsol ≃ X := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] lemma equiv_apply (x : RightDerived hsol) : equiv hsol x = x.val := rfl

@[simp, grind =] lemma equiv_symm_apply (x : X) : (equiv hsol).symm x = ofVal x := rfl

/-- Right shelf structure `(X, ◁_r)` associated to a right non-degenerate YBE solution. -/
noncomputable instance instRightShelf : RightShelf (RightDerived hsol) where
  actR x y := ofVal (rightDerivedOp hsol.2 x.val y.val)
  self_distribR {x y z} := RightDerived.ext (rightDerivedOp_self_distribR hsol x.val y.val z.val)

@[simp, grind =] lemma actR_val (x y : RightDerived hsol) :
    (x ◁ y).val = rightDerivedOp hsol.2 x.val y.val := rfl

/-- Right translation $\rho_x$ as an automorphism of the associated right shelf `(X, ◁_r)`. -/
noncomputable def twistEquiv (x : X) : RightDerived hsol ≃◁ RightDerived hsol where
  toEquiv := (equiv hsol).trans ((ybeRightEquiv hsol.2 x).trans (equiv hsol).symm)
  map_actR' {a b} := RightDerived.ext (ybeRight_map_rightDerivedOp hsol x a.val b.val)

@[simp, grind =] lemma twistEquiv_val (x : X) (y : RightDerived hsol) :
    (twistEquiv hsol x y).val = ybeRight r x y.val := rfl

@[simp, grind =] lemma twistEquiv_symm_val (x : X) (y : RightDerived hsol) :
    ((twistEquiv hsol x).symm y).val = (ybeRightEquiv hsol.2 x).symm y.val := rfl

end RightDerived

/-- Right derived solution $r_\triangleleft(x, y) = (y \triangleleft_r x, x)$ on $X$ associated
to a right non-degenerate map $r : X \times X \to X \times X$. -/
noncomputable def rightDerivedSol {r : X × X → X × X} (hr : IsRightNondegenerate r)
    (p : X × X) : X × X :=
  (rightDerivedOp hr p.2 p.1, p.1)

lemma rightDerivedSol_def {r : X × X → X × X} (hr : IsRightNondegenerate r) (p : X × X) :
    rightDerivedSol hr p = (rightDerivedOp hr p.2 p.1, p.1) := rfl

@[simp, grind =] lemma rightDerivedSol_apply {r : X × X → X × X} (hr : IsRightNondegenerate r)
    (x y : X) : rightDerivedSol hr (x, y) = (rightDerivedOp hr y x, x) := rfl

/-- Canonical solution isomorphism between `rightShelfSol (RightDerived hsol)` and
`rightDerivedSol hsol.2`. -/
noncomputable def rightDerivedSolEquiv {r : X × X → X × X}
    (hsol : IsRightNondegenerateYBESolution r) :
    SolEquiv (rightShelfSol (RightDerived hsol)) (rightDerivedSol hsol.2) where
  toEquiv := RightDerived.equiv hsol
  map_sol _ _ := rfl

/-- The right derived solution $r_\triangleleft$ of a right non-degenerate YBE solution is a right
non-degenerate YBE solution. -/
theorem isRightNondegenerateYBESolution_rightDerivedSol {r : X × X → X × X}
    (hsol : IsRightNondegenerateYBESolution r) :
    IsRightNondegenerateYBESolution (rightDerivedSol hsol.2) := by
  have h0 : IsRightNondegenerateYBESolution (rightShelfSol (RightDerived hsol)) :=
    isRightNondegenerateYBESolution_rightShelfSol (RightDerived hsol)
  have heq := rightDerivedSolEquiv hsol
  refine ⟨(heq.isYBESolution_iff).mp h0.1, fun x ↦ ?_⟩
  have h1 := h0.2 (RightDerived.ofVal x)
  have hfun : ybeRight (rightDerivedSol hsol.2) x =
      (RightDerived.equiv hsol) ∘
        ybeRight (rightShelfSol (RightDerived hsol)) (RightDerived.ofVal x) ∘
        (RightDerived.equiv hsol).symm := by
    funext y; rfl
  rw [hfun]
  exact (RightDerived.equiv hsol).bijective.comp
    (h1.comp (RightDerived.equiv hsol).symm.bijective)

/-- Inverse right derived operation for a bijective right non-degenerate solution:
$z \triangleleft_r^{-1} y = (r^{-1}(\rho_y^{-1}(z), y))_2$. -/
noncomputable def rightDerivedInvOp {r : X × X → X × X} (hr : IsRightNondegenerate r)
    (hbij : Function.Bijective r) (z y : X) : X :=
  ((Equiv.ofBijective r hbij).symm ((ybeRightEquiv hr y).symm z, y)).2

lemma rightDerivedInvOp_def {r : X × X → X × X} (hr : IsRightNondegenerate r)
    (hbij : Function.Bijective r) (z y : X) :
    rightDerivedInvOp hr hbij z y =
      ((Equiv.ofBijective r hbij).symm ((ybeRightEquiv hr y).symm z, y)).2 := rfl

lemma rightDerivedInvOp_rightDerivedOp {r : X × X → X × X} (hr : IsRightNondegenerate r)
    (hbij : Function.Bijective r) (x y : X) :
    rightDerivedInvOp hr hbij (rightDerivedOp hr x y) y = x := by
  let er := Equiv.ofBijective r hbij
  let u := (ybeRightEquiv hr x).symm y
  have hr_eq : r (u, x) = ((ybeRightEquiv hr y).symm (rightDerivedOp hr x y), y) := by
    apply Prod.ext
    · exact (ybeRightEquiv_symm_ybeRight hr y (ybeLeft r u x)).symm
    · exact ybeRight_ybeRightEquiv_symm hr x y
  have hinv := congr_arg (fun p ↦ (er.symm p).2) hr_eq
  have hlhs : (er.symm (r (u, x))).2 = x := congr_arg Prod.snd (er.symm_apply_apply (u, x))
  exact hinv.symm.trans hlhs

lemma rightDerivedOp_rightDerivedInvOp {r : X × X → X × X} (hr : IsRightNondegenerate r)
    (hbij : Function.Bijective r) (z y : X) :
    rightDerivedOp hr (rightDerivedInvOp hr hbij z y) y = z := by
  let er := Equiv.ofBijective r hbij
  let p := er.symm ((ybeRightEquiv hr y).symm z, y)
  have hr_eq : r p = ((ybeRightEquiv hr y).symm z, y) := er.apply_symm_apply _
  have h1 : ybeLeft r p.1 p.2 = (ybeRightEquiv hr y).symm z := congr_arg Prod.fst hr_eq
  have h2 : ybeRight r p.2 p.1 = y := congr_arg Prod.snd hr_eq
  have hu : (ybeRightEquiv hr p.2).symm y = p.1 :=
    (ybeRightEquiv hr p.2).symm_apply_eq.mpr h2.symm
  change ybeRight r y (ybeLeft r ((ybeRightEquiv hr p.2).symm y) p.2) = z
  rw [hu, h1, ybeRight_ybeRightEquiv_symm]

/-- Type wrapper equipping the carrier of a bijective right non-degenerate solution `(X, r)` with
its right rack structure `(X, ◁_r)`. -/
@[ext]
structure RightDerivedRack {X : Type*} {r : X × X → X × X}
    (hsol : IsRightNondegenerateYBESolution r) (hbij : Function.Bijective r) where
  /-- Wraps an element of `X`. -/
  ofVal ::
  /-- Underlying element in `X`. -/
  val : X

namespace RightDerivedRack
variable {r : X × X → X × X} (hsol : IsRightNondegenerateYBESolution r)
  (hbij : Function.Bijective r)

/-- Canonical bijection between `RightDerivedRack hsol hbij` and `X`. -/
def equiv : RightDerivedRack hsol hbij ≃ X := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] lemma equiv_apply (x : RightDerivedRack hsol hbij) :
    equiv hsol hbij x = x.val := rfl

@[simp, grind =] lemma equiv_symm_apply (x : X) :
    (equiv hsol hbij).symm x = ofVal x := rfl

/-- Right rack structure `(X, ◁_r)` associated to a bijective right non-degenerate solution. -/
noncomputable instance instRightRack : RightRack (RightDerivedRack hsol hbij) where
  actR x y := ofVal (rightDerivedOp hsol.2 x.val y.val)
  self_distribR {x y z} :=
    RightDerivedRack.ext (rightDerivedOp_self_distribR hsol x.val y.val z.val)
  invActR z y := ofVal (rightDerivedInvOp hsol.2 hbij z.val y.val)
  left_invR y x := RightDerivedRack.ext (rightDerivedInvOp_rightDerivedOp hsol.2 hbij x.val y.val)
  right_invR y z := RightDerivedRack.ext (rightDerivedOp_rightDerivedInvOp hsol.2 hbij z.val y.val)

@[simp, grind =] lemma actR_val (x y : RightDerivedRack hsol hbij) :
    (x ◁ y).val = rightDerivedOp hsol.2 x.val y.val := rfl

@[simp, grind =] lemma invActR_val (z y : RightDerivedRack hsol hbij) :
    (z ◁⁻¹ y).val = rightDerivedInvOp hsol.2 hbij z.val y.val := rfl

/-- Canonical solution isomorphism between `rightShelfSol (RightDerivedRack hsol hbij)` and
`rightDerivedSol hsol.2`. -/
noncomputable def rightDerivedSolEquiv :
    SolEquiv (rightShelfSol (RightDerivedRack hsol hbij)) (rightDerivedSol hsol.2) where
  toEquiv := equiv hsol hbij
  map_sol _ _ := rfl

end RightDerivedRack

/-- Every right multiplication $R_y(x) = x \triangleleft_r y$ of a bijective right non-degenerate
solution is bijective. -/
theorem bijective_rightDerivedOp {r : X × X → X × X} (hr : IsRightNondegenerate r)
    (hbij : Function.Bijective r) (y : X) :
    Function.Bijective (fun x ↦ rightDerivedOp hr x y) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun z ↦ rightDerivedInvOp hr hbij z y,
      fun x ↦ rightDerivedInvOp_rightDerivedOp hr hbij x y,
      fun z ↦ rightDerivedOp_rightDerivedInvOp hr hbij z y⟩

/-- The right derived solution $r_\triangleleft$ of a bijective right non-degenerate YBE solution
is bijective and non-degenerate. -/
theorem bijective_rightDerivedSol_of_bijective {r : X × X → X × X}
    (hsol : IsRightNondegenerateYBESolution r) (hbij : Function.Bijective r) :
    Function.Bijective (rightDerivedSol hsol.2) := by
  have heq := RightDerivedRack.rightDerivedSolEquiv hsol hbij
  exact (heq.bijective_iff).mp (bijective_rightShelfSol (RightDerivedRack hsol hbij))

theorem isNondegenerateYBESolution_rightDerivedSol_of_bijective {r : X × X → X × X}
    (hsol : IsRightNondegenerateYBESolution r) (hbij : Function.Bijective r) :
    IsNondegenerateYBESolution (rightDerivedSol hsol.2) := by
  have hbase := isRightNondegenerateYBESolution_rightDerivedSol hsol
  exact ⟨hbase.1, fun y ↦ bijective_rightDerivedOp hsol.2 hbij y, hbase.2⟩

end RightDerivedSection

/-! ### Derived Operations of Involutive and Idempotent Solutions -/

section Specializations
variable {X : Type*}

/-- The left derived operation of an involutive left non-degenerate solution is the trivial rack
operation $x \triangleright_r y = y$. -/
theorem leftDerivedOp_eq_of_involutive {r : X × X → X × X}
    (hinv : IsInvolutiveYBESolution r) (hl : IsLeftNondegenerate r) (x y : X) :
    leftDerivedOp hl x y = y := by
  let u := (ybeLeftEquiv hl y).symm x
  have hu : ybeLeft r y u = x := ybeLeft_ybeLeftEquiv_symm hl y x
  have hfst := congr_arg Prod.fst (hinv.2 (y, u))
  rw [ybe_pair_eq r y u, ybe_pair_eq r (ybeLeft r y u) (ybeRight r u y)] at hfst
  simpa only [hu, leftDerivedOp_def] using hfst

/-- The left derived solution of an involutive left non-degenerate solution is the flip map
`Prod.swap`. -/
theorem leftDerivedSol_eq_swap_of_involutive {r : X × X → X × X}
    (hinv : IsInvolutiveYBESolution r) (hl : IsLeftNondegenerate r) :
    leftDerivedSol hl = Prod.swap := by
  funext ⟨x, y⟩
  simp [leftDerivedSol_apply, leftDerivedOp_eq_of_involutive hinv hl]

/-- The right derived operation of an involutive right non-degenerate solution is the trivial
right rack operation $x \triangleleft_r y = x$. -/
theorem rightDerivedOp_eq_of_involutive {r : X × X → X × X}
    (hinv : IsInvolutiveYBESolution r) (hr : IsRightNondegenerate r) (x y : X) :
    rightDerivedOp hr x y = x := by
  have hflip := leftDerivedOp_eq_of_involutive
    ((isInvolutiveYBESolution_flipSol_iff r).mpr hinv)
    ((isLeftNondegenerate_flipSol_iff r).mpr hr) y x
  simpa only [rightDerivedOp_eq_leftDerivedOp_flipSol] using hflip

/-- The right derived solution of an involutive right non-degenerate solution is the flip map
`Prod.swap`. -/
theorem rightDerivedSol_eq_swap_of_involutive {r : X × X → X × X}
    (hinv : IsInvolutiveYBESolution r) (hr : IsRightNondegenerate r) :
    rightDerivedSol hr = Prod.swap := by
  funext ⟨x, y⟩
  simp [rightDerivedSol_apply, rightDerivedOp_eq_of_involutive hinv hr]

/-- The left derived operation of an idempotent left non-degenerate solution is the trivial left
shelf operation $x \triangleright_r y = x$. -/
theorem leftDerivedOp_eq_of_idempotent {r : X × X → X × X}
    (hid : IsIdempotentYBESolution r) (hl : IsLeftNondegenerate r) (x y : X) :
    leftDerivedOp hl x y = x := by
  let u := (ybeLeftEquiv hl y).symm x
  have hu : ybeLeft r y u = x := ybeLeft_ybeLeftEquiv_symm hl y x
  have hfst := congr_arg Prod.fst (hid.2 (y, u))
  rw [ybe_pair_eq r y u, ybe_pair_eq r (ybeLeft r y u) (ybeRight r u y)] at hfst
  simpa only [hu, leftDerivedOp_def] using hfst

/-- The right derived operation of an idempotent right non-degenerate solution is the trivial
right shelf operation $x \triangleleft_r y = y$. -/
theorem rightDerivedOp_eq_of_idempotent {r : X × X → X × X}
    (hid : IsIdempotentYBESolution r) (hr : IsRightNondegenerate r) (x y : X) :
    rightDerivedOp hr x y = y := by
  have hflip := leftDerivedOp_eq_of_idempotent
    ((isIdempotentYBESolution_flipSol_iff r).mpr hid)
    ((isLeftNondegenerate_flipSol_iff r).mpr hr) y x
  simpa only [rightDerivedOp_eq_leftDerivedOp_flipSol] using hflip

end Specializations

end Papers.arxiv_2405_19105
