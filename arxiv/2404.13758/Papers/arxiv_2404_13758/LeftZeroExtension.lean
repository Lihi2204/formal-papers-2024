module

/- Source paper attribution (adapted work):
   Adapted from: Marco Castelli, "On commutative set-theoretic solutions of the
   Pentagon Equation", arXiv:2404.13758 (v1, 2024-04-21),
   https://arxiv.org/abs/2404.13758v1. Copyright (c) 2024 Marco Castelli, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4
   formalization and adaptations; no endorsement by the original author is
   implied.
-/

public import Papers.arxiv_2404_13758.Irretractable

/-!
# Section 5: Non-Degenerate Solutions on Left-Zero Semigroups

This module formalizes Section 5 of Marco Castelli, *On commutative set-theoretic solutions of the
Pentagon Equation* (`arXiv:2404.13758v1`), establishing the isomorphism between $\mathrm{Ret}(S, s)$
and the subsolution on any $\mathcal{G}(S, s)$-orbit of a left-zero solution, developing the
dynamical extension construction $X \times G$ via $G \times G \to \mathrm{Sym}(X)$ (together with
its converse for arbitrary, possibly infinite, left-zero solutions and the coboundary family
$\sigma : G \to \mathrm{Sym}(X)$), and proving the classification of finite left-zero solutions with
cyclic associated permutation group by positive integer pairs $(m, n)$ with $mn = |S|$.

## Main declarations

- `Papers.arxiv_2404_13758.isCommutative_of_toSemigroup_isLeftZero`,
  `Papers.arxiv_2404_13758.isSubsolution_orbit`,
  `Papers.arxiv_2404_13758.orbitRestrictSolEquivRet`,
  `Papers.arxiv_2404_13758.nonempty_solEquiv_ret_orbit`: every $\mathcal{G}(S, s)$-orbit of a
  non-degenerate left-zero pentagon solution is a subsolution isomorphic to $\mathrm{Ret}(S, s)$
  (without assuming finiteness).
- `Papers.arxiv_2404_13758.leftZeroExtMap`,
  `Papers.arxiv_2404_13758.isSolution_leftZeroExtMap_iff`,
  `Papers.arxiv_2404_13758.isSolution_leftZeroExtMap`,
  `Papers.arxiv_2404_13758.isCommutative_leftZeroExtMap`,
  `Papers.arxiv_2404_13758.isNondegenerate_leftZeroExtMap`,
  `Papers.arxiv_2404_13758.bijective_leftZeroExtMap`,
  `Papers.arxiv_2404_13758.isLeftZeroSemigroup_toSemigroup_leftZeroExtMap`,
  `Papers.arxiv_2404_13758.retSolEquivLeftZeroExtMap`,
  `Papers.arxiv_2404_13758.leftZeroExtMapTrivialSolEquiv`,
  `Papers.arxiv_2404_13758.solEquivLeftZeroExtMap`,
  `Papers.arxiv_2404_13758.exists_leftZeroExtMap_solEquiv`:
  forward extension construction on $X \times G$ with $\mathrm{Ret}(X \times G, s) \cong (G, s_G)$,
  coboundary trivialization, and converse realization for arbitrary (possibly infinite)
  non-degenerate solutions on left-zero semigroups.
- `Papers.arxiv_2404_13758.leftZeroCoboundaryMap`,
  `Papers.arxiv_2404_13758.isSolution_leftZeroCoboundaryMap`,
  `Papers.arxiv_2404_13758.isCommutative_leftZeroCoboundaryMap`,
  `Papers.arxiv_2404_13758.isNondegenerate_leftZeroCoboundaryMap`,
  `Papers.arxiv_2404_13758.retSolEquivLeftZeroCoboundaryMap`,
  `Papers.arxiv_2404_13758.involutive_leftZeroCoboundaryMap_iff`: the $\sigma : G \to
  \mathrm{Sym}(X)$ family on $X \times G$ and its characterization of involutivity via elementary
  abelian $2$-groups.
- `Papers.arxiv_2404_13758.cyclicLeftZeroMap`,
  `Papers.arxiv_2404_13758.isSolution_cyclicLeftZeroMap`,
  `Papers.arxiv_2404_13758.isCommutative_cyclicLeftZeroMap`,
  `Papers.arxiv_2404_13758.isNondegenerate_cyclicLeftZeroMap`,
  `Papers.arxiv_2404_13758.cyclicLeftZeroAssocPermEquiv`,
  `Papers.arxiv_2404_13758.isCyclic_assocPermGroup_cyclicLeftZeroMap`,
  `Papers.arxiv_2404_13758.natCard_assocPermGroup_cyclicLeftZeroMap`,
  `Papers.arxiv_2404_13758.natCard_orbitQuotient_cyclicLeftZeroMap`,
  `Papers.arxiv_2404_13758.natCard_orbit_cyclicLeftZeroMap`,
  `Papers.arxiv_2404_13758.cyclicLeftZero_classification`,
  `Papers.arxiv_2404_13758.nonempty_solEquiv_cyclicLeftZeroMap_iff`,
  `Papers.arxiv_2404_13758.existsUnique_cyclicLeftZero_params`: canonical $(m, n)$-indexed
  left-zero solutions with cyclic associated permutation group, orbit-count and orbit-size
  computation, uniqueness, and classification theorem.
- Concrete finite and infinite verification witnesses.

## Source correspondence

References labels in `main_ArXiv.tex` (`arXiv:2404.13758v1`,
Section 5, lines 515--593):

- Orbit subsolution proposition (lines 524--537): `Papers.arxiv_2404_13758.isSubsolution_orbit`,
  `Papers.arxiv_2404_13758.orbitRestrictSolEquivRet`,
  `Papers.arxiv_2404_13758.nonempty_solEquiv_ret_orbit` (generalized to arbitrary, possibly
  infinite, sets $S$).
- `\label{costruzlz}` (lines 541--558, Remark lines 560--562):
  `Papers.arxiv_2404_13758.leftZeroExtMap`,
  `Papers.arxiv_2404_13758.isSolution_leftZeroExtMap`,
  `Papers.arxiv_2404_13758.isCommutative_leftZeroExtMap`,
  `Papers.arxiv_2404_13758.isNondegenerate_leftZeroExtMap`,
  `Papers.arxiv_2404_13758.bijective_leftZeroExtMap`,
  `Papers.arxiv_2404_13758.isLeftZeroSemigroup_toSemigroup_leftZeroExtMap`,
  `Papers.arxiv_2404_13758.retSolEquivLeftZeroExtMap`,
  `Papers.arxiv_2404_13758.exists_leftZeroExtMap_solEquiv`
  (converse generalized to arbitrary, possibly infinite or empty, sets $S$).
- Coboundary proposition (lines 566--582): `Papers.arxiv_2404_13758.leftZeroCoboundaryMap`,
  `Papers.arxiv_2404_13758.isSolution_leftZeroCoboundaryMap`,
  `Papers.arxiv_2404_13758.isCommutative_leftZeroCoboundaryMap`,
  `Papers.arxiv_2404_13758.isNondegenerate_leftZeroCoboundaryMap`,
  `Papers.arxiv_2404_13758.retSolEquivLeftZeroCoboundaryMap`,
  `Papers.arxiv_2404_13758.involutive_leftZeroCoboundaryMap_of_isElemAbelian`,
  `Papers.arxiv_2404_13758.involutive_leftZeroCoboundaryMap_iff`.
- `\label{classcic}` (lines 586--593): `Papers.arxiv_2404_13758.cyclicLeftZeroMap`,
  `Papers.arxiv_2404_13758.cyclicLeftZeroAssocPermEquiv`,
  `Papers.arxiv_2404_13758.cyclicLeftZero_classification`,
  `Papers.arxiv_2404_13758.nonempty_solEquiv_cyclicLeftZeroMap_iff`,
  `Papers.arxiv_2404_13758.existsUnique_cyclicLeftZero_params`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_13758
open Pentagon

/-- Any pentagon solution whose underlying `Pentagon.toSemigroup hs` is a left-zero semigroup is
commutative. -/
theorem isCommutative_of_toSemigroup_isLeftZero {S : Type*} {s : S × S → S × S}
    (hs : IsSolution s) (hL : let _ := toSemigroup hs; Semigroup.IsLeftZeroSemigroup S) :
    YangBaxter.IsCommutative s :=
  isCommutative_of_mul_eq_fst fun x y ↦
    let _ := toSemigroup hs
    (toSemigroup_mul hs x y).symm.trans (Semigroup.isLeftZeroSemigroup_iff.mp hL x y)

/-! ### 1. Retraction Isomorphism with Orbit Subsolutions on Left-Zero Semigroups -/

section OrbitSubsolution
variable {S : Type*} {s : S × S → S × S}

/-- For a non-degenerate pentagon solution `(S, s)` on a left-zero semigroup, every
`assocPermGroup hnd`-orbit is a subsolution of `(S, s)`. -/
theorem isSubsolution_orbit (hs : IsSolution s)
    (hL : let _ := toSemigroup hs; Semigroup.IsLeftZeroSemigroup S)
    (hnd : IsNondegenerate s) (x₀ : S) :
    IsSubsolution s (MulAction.orbit (assocPermGroup hnd) x₀) := by
  let _ := toSemigroup hs
  have hmul : ∀ x y : S, mul s x y = x := fun x y ↦
    (toSemigroup_mul hs x y).symm.trans (Semigroup.isLeftZeroSemigroup_iff.mp hL x y)
  refine isSubsolution_of_invariant_of_mul_eq_fst hmul hnd _ fun g hg x hx ↦ ?_
  obtain ⟨h, hh⟩ := MulAction.mem_orbit_iff.mp hx
  refine ⟨⟨g, hg⟩ * h, ?_⟩
  change (⟨g, hg⟩ * h) • x₀ = g x
  rw [mul_smul, hh]
  rfl

/-- Explicit solution equivalence between the restriction of a (possibly infinite) non-degenerate
left-zero pentagon solution `(S, s)` to any `assocPermGroup hnd`-orbit `Z` and `Ret(S, s)`. -/
noncomputable def orbitRestrictSolEquivRet (hs : IsSolution s)
    (hL : let _ := toSemigroup hs; Semigroup.IsLeftZeroSemigroup S)
    (hnd : IsNondegenerate s) (x₀ : S) :
    YangBaxter.SolEquiv (isSubsolution_orbit hs hL hnd x₀).restrictMap
      (retMap hs (isCommutative_of_toSemigroup_isLeftZero hs hL) hnd) :=
  let hc : YangBaxter.IsCommutative s := isCommutative_of_toSemigroup_isLeftZero hs hL
  let Z := MulAction.orbit (assocPermGroup hnd) x₀
  have hinj : Function.Injective (fun z : ↥Z ↦ retMk hs hc z.1) := by
    intro z₁ z₂ hz
    have hth : thetaPerm hnd z₁.1 = thetaPerm hnd z₂.1 :=
      Equiv.ext fun w ↦ congrFun ((retMk_eq_iff hs hc).mp hz) w
    obtain ⟨_, _, hu⟩ := existsUnique_thetaPerm_eq_of_mem_orbit hs hc hnd x₀
      ⟨thetaPerm hnd z₂.1, thetaPerm_mem_assocPermGroup hnd z₂.1⟩
    exact Subtype.ext ((hu z₁.1 ⟨z₁.2, hth⟩).trans (hu z₂.1 ⟨z₂.2, rfl⟩).symm)
  have hsurj : Function.Surjective (fun z : ↥Z ↦ retMk hs hc z.1) := by
    intro q
    induction q using Ret.inductionOn with | h y =>
    obtain ⟨z, ⟨hz_orb, hz_rel⟩, _⟩ := existsUnique_orbit_and_retractCon hs hc hnd x₀ y
    exact ⟨⟨z, hz_orb⟩, Quotient.sound hz_rel⟩
  { toEquiv := Equiv.ofBijective (fun z : ↥Z ↦ retMk hs hc z.1) ⟨hinj, hsurj⟩
    map_sol z₁ z₂ := by
      change (retMk hs hc (mul s z₁.1 z₂.1), retMk hs hc (theta s z₁.1 z₂.1)) =
        retMap hs hc hnd (retMk hs hc z₁.1, retMk hs hc z₂.1)
      rw [retMap_mk] }

/-- Orbit-parameterized form: for any orbit `Z` of `assocPermGroup hnd` in a (possibly infinite)
non-degenerate left-zero solution `(S, s)`, `Ret(S, s)` is isomorphic to `(Z, s|_{Z × Z})`. -/
theorem nonempty_solEquiv_ret_orbit (hs : IsSolution s)
    (hL : let _ := toSemigroup hs; Semigroup.IsLeftZeroSemigroup S)
    (hnd : IsNondegenerate s) {Z : Set S}
    (hZ : ∃ x₀ : S, Z = MulAction.orbit (assocPermGroup hnd) x₀) :
    ∃ hsub : IsSubsolution s Z, Nonempty (YangBaxter.SolEquiv
      (retMap hs (isCommutative_of_toSemigroup_isLeftZero hs hL) hnd) hsub.restrictMap) := by
  rcases hZ with ⟨x₀, rfl⟩
  exact ⟨isSubsolution_orbit hs hL hnd x₀, ⟨(orbitRestrictSolEquivRet hs hL hnd x₀).symm⟩⟩

end OrbitSubsolution

/-! ### 2. Dynamical Left-Zero Extensions `(X × G, s_π)` -/

section LeftZeroExtension

/-- Left-zero dynamical extension map
$s_\pi((x, a), (y, b)) = ((x, a), (\pi_{a, b}(y), a^{-1} b))$ on `X × G`. -/
def leftZeroExtMap {X G : Type*} [Group G] (π : G → G → Equiv.Perm X) :
    (X × G) × (X × G) → (X × G) × (X × G) :=
  fun p ↦ (p.1, (π p.1.2 p.2.2 p.2.1, p.1.2⁻¹ * p.2.2))

lemma leftZeroExtMap_def {X G : Type*} [Group G] (π : G → G → Equiv.Perm X) :
    leftZeroExtMap π = fun p ↦ (p.1, (π p.1.2 p.2.2 p.2.1, p.1.2⁻¹ * p.2.2)) := rfl

@[simp, grind =]
lemma leftZeroExtMap_apply {X G : Type*} [Group G] (π : G → G → Equiv.Perm X)
    (x y : X) (a b : G) :
    leftZeroExtMap π ((x, a), (y, b)) = ((x, a), (π a b y, a⁻¹ * b)) := rfl

/-- First component operation `Pentagon.mul` of `Papers.arxiv_2404_13758.leftZeroExtMap π` is
left-zero. -/
@[grind =]
theorem mul_leftZeroExtMap {X G : Type*} [Group G] (π : G → G → Equiv.Perm X)
    (u v : X × G) : mul (leftZeroExtMap π) u v = u := rfl

/-- Second component map `Pentagon.theta` of `Papers.arxiv_2404_13758.leftZeroExtMap π`. -/
@[grind =]
theorem theta_leftZeroExtMap {X G : Type*} [Group G] (π : G → G → Equiv.Perm X)
    (u v : X × G) : theta (leftZeroExtMap π) u v = (π u.2 v.2 v.1, u.2⁻¹ * v.2) := rfl

/-- `Papers.arxiv_2404_13758.leftZeroExtMap π` satisfies the pentagon equation iff `π` satisfies
the multiplicative $2$-cocycle identity `π (a⁻¹ * b) (a⁻¹ * c) * π a c = π b c`. -/
theorem isSolution_leftZeroExtMap_iff {X G : Type*} [Group G] (π : G → G → Equiv.Perm X) :
    IsSolution (leftZeroExtMap π) ↔
      ∀ a b c : G, π (a⁻¹ * b) (a⁻¹ * c) * π a c = π b c := by
  rw [isSolution_iff_equations]
  constructor
  · rintro ⟨_, _, h3⟩ a b c
    ext z
    have hz := congrArg Prod.fst (h3 (z, a) (z, b) (z, c))
    simpa only [mul_leftZeroExtMap, theta_leftZeroExtMap, Equiv.Perm.mul_apply] using hz
  · intro h
    refine ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩ ↦ ?_⟩
    simp only [mul_leftZeroExtMap, theta_leftZeroExtMap]
    refine Prod.ext ?_ ?_
    · exact DFunLike.congr_fun (h a b c) z
    · rw [mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc a a⁻¹ c, mul_inv_cancel, one_mul]

/-- When `π` satisfies `π (a⁻¹ * b) (a⁻¹ * c) * π a c = π b c`,
`Papers.arxiv_2404_13758.leftZeroExtMap π` is a pentagon solution. -/
theorem isSolution_leftZeroExtMap {X G : Type*} [Group G] (π : G → G → Equiv.Perm X)
    (hπ : ∀ a b c : G, π (a⁻¹ * b) (a⁻¹ * c) * π a c = π b c) :
    IsSolution (leftZeroExtMap π) :=
  (isSolution_leftZeroExtMap_iff π).mpr hπ

/-- `Papers.arxiv_2404_13758.leftZeroExtMap π` is always commutative. -/
theorem isCommutative_leftZeroExtMap {X G : Type*} [Group G] (π : G → G → Equiv.Perm X) :
    YangBaxter.IsCommutative (leftZeroExtMap π) :=
  isCommutative_of_mul_eq_fst fun _ _ ↦ rfl

/-- `Papers.arxiv_2404_13758.leftZeroExtMap π` is always non-degenerate. -/
theorem isNondegenerate_leftZeroExtMap {X G : Type*} [Group G] (π : G → G → Equiv.Perm X) :
    IsNondegenerate (leftZeroExtMap π) := fun ⟨_, a⟩ ↦ by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun ⟨z, c⟩ ↦ ((π a (a * c))⁻¹ z, a * c), fun ⟨y, b⟩ ↦ ?_, fun ⟨z, c⟩ ↦ ?_⟩
  · simp only [theta_leftZeroExtMap, ← mul_assoc, mul_inv_cancel, one_mul]
    exact Prod.ext (by rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]) rfl
  · simp only [theta_leftZeroExtMap]
    refine Prod.ext ?_ (by rw [← mul_assoc, inv_mul_cancel, one_mul])
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

/-- `Papers.arxiv_2404_13758.leftZeroExtMap π` is always bijective. -/
theorem bijective_leftZeroExtMap {X G : Type*} [Group G] (π : G → G → Equiv.Perm X) :
    Function.Bijective (leftZeroExtMap π) :=
  (bijective_iff_isNondegenerate_of_mul_eq_fst fun _ _ ↦ rfl).mpr
    (isNondegenerate_leftZeroExtMap π)

/-- The underlying semigroup `Pentagon.toSemigroup (isSolution_leftZeroExtMap π hπ)` is a
left-zero semigroup. -/
theorem isLeftZeroSemigroup_toSemigroup_leftZeroExtMap {X G : Type*} [Group G]
    (π : G → G → Equiv.Perm X) (hπ : ∀ a b c : G, π (a⁻¹ * b) (a⁻¹ * c) * π a c = π b c) :
    let _ := toSemigroup (isSolution_leftZeroExtMap π hπ)
    Semigroup.IsLeftZeroSemigroup (X × G) :=
  fun _ _ ↦ rfl

/-- When `X` is nonempty, two pairs `(x, a)` and `(x', a')` lie in the same retraction class of
`Papers.arxiv_2404_13758.leftZeroExtMap π` iff `a = a'`. -/
theorem theta_leftZeroExtMap_eq_iff {X G : Type*} [Nonempty X] [Group G]
    (π : G → G → Equiv.Perm X) (x x' : X) (a a' : G) :
    theta (leftZeroExtMap π) (x, a) = theta (leftZeroExtMap π) (x', a') ↔ a = a' := by
  constructor
  · intro h
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hpt := congrArg Prod.snd (congrFun h (x₀, 1))
    simp only [theta_leftZeroExtMap, mul_one, inv_inj] at hpt
    exact hpt
  · rintro rfl
    funext ⟨y, b⟩
    rfl

/-- When `X` is nonempty, `Ret(X × G, leftZeroExtMap π)` is canonically isomorphic to `(G, s_G)`.
-/
noncomputable def retSolEquivLeftZeroExtMap {X G : Type*} [Nonempty X] [Group G]
    (π : G → G → Equiv.Perm X) (hπ : ∀ a b c : G, π (a⁻¹ * b) (a⁻¹ * c) * π a c = π b c) :
    YangBaxter.SolEquiv
      (retMap (isSolution_leftZeroExtMap π hπ) (isCommutative_leftZeroExtMap π)
        (isNondegenerate_leftZeroExtMap π))
      (groupIrretractableMap G) :=
  let hs := isSolution_leftZeroExtMap π hπ
  let hc := isCommutative_leftZeroExtMap π
  let hnd := isNondegenerate_leftZeroExtMap π
  let x₀ : X := Classical.arbitrary X
  let toFun : Ret hs hc → G :=
    Ret.lift hs hc (fun p : X × G ↦ p.2) fun p q hpq ↦
      (theta_leftZeroExtMap_eq_iff π p.1 q.1 p.2 q.2).mp hpq
  let invFun : G → Ret hs hc := fun a ↦ retMk hs hc (x₀, a)
  { toEquiv :=
      { toFun := toFun
        invFun := invFun
        left_inv q := by
          induction q using Ret.inductionOn with | h p =>
          rw [retMk_eq_iff]
          exact (theta_leftZeroExtMap_eq_iff π x₀ p.1 p.2 p.2).mpr rfl
        right_inv _ := rfl }
    map_sol q₁ q₂ := by
      induction q₁ using Ret.inductionOn with | h p₁ =>
      induction q₂ using Ret.inductionOn with | h p₂ =>
      change (toFun (retMap hs hc hnd (retMk hs hc p₁, retMk hs hc p₂)).1,
        toFun (retMap hs hc hnd (retMk hs hc p₁, retMk hs hc p₂)).2) =
        groupIrretractableMap G (toFun (retMk hs hc p₁), toFun (retMk hs hc p₂))
      rw [retMap_mk]
      rfl }

/-- Coboundary trivialization: any cocycle `π` satisfying
`π (a⁻¹ * b) (a⁻¹ * c) * π a c = π b c` yields a solution equivalence from `leftZeroExtMap π`
to the untwisted extension `leftZeroExtMap (fun _ _ ↦ 1)` via
`(x, a) ↦ ((π a⁻¹ 1)⁻¹ x, a)`. -/
def leftZeroExtMapTrivialSolEquiv {X G : Type*} [Group G] (π : G → G → Equiv.Perm X)
    (hπ : ∀ a b c : G, π (a⁻¹ * b) (a⁻¹ * c) * π a c = π b c) :
    YangBaxter.SolEquiv (leftZeroExtMap π) (leftZeroExtMap (X := X) (G := G) fun _ _ ↦ 1) where
  toEquiv :=
    { toFun p := ((π p.2⁻¹ 1)⁻¹ p.1, p.2)
      invFun p := (π p.2⁻¹ 1 p.1, p.2)
      left_inv p := by
        dsimp only
        refine Prod.ext ?_ rfl
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      right_inv p := by
        dsimp only
        refine Prod.ext ?_ rfl
        rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] }
  map_sol p₁ p₂ := by
    rcases p₁ with ⟨x, a⟩
    rcases p₂ with ⟨y, b⟩
    simp only [leftZeroExtMap_apply, Equiv.Perm.one_apply, mul_inv_rev, inv_inv, Prod.mk.injEq,
      true_and]
    refine ⟨?_, trivial⟩
    change (π b⁻¹ 1)⁻¹ y = (π (b⁻¹ * a) 1)⁻¹ ((π a b) y)
    have hcoc := hπ b⁻¹ (b⁻¹ * a) 1
    have hba : b * (b⁻¹ * a) = a := by rw [← mul_assoc, mul_inv_cancel, one_mul]
    rw [inv_inv, mul_one, hba] at hcoc
    have hinv : (π (b⁻¹ * a) 1)⁻¹ * π a b = (π b⁻¹ 1)⁻¹ := by
      calc (π (b⁻¹ * a) 1)⁻¹ * π a b
          = (π (b⁻¹ * a) 1)⁻¹ * (π a b * (π b⁻¹ 1 * (π b⁻¹ 1)⁻¹)) := by
            rw [mul_inv_cancel, mul_one]
        _ = ((π (b⁻¹ * a) 1)⁻¹ * (π a b * π b⁻¹ 1)) * (π b⁻¹ 1)⁻¹ := by simp only [mul_assoc]
        _ = ((π (b⁻¹ * a) 1)⁻¹ * π (b⁻¹ * a) 1) * (π b⁻¹ 1)⁻¹ := by rw [hcoc]
        _ = (π b⁻¹ 1)⁻¹ := by rw [inv_mul_cancel, one_mul]
    rw [← Equiv.Perm.mul_apply, hinv]

/-- Explicit bijection `{x : S // thetaPerm hnd x = 1} × assocPermGroup hnd ≃ S` sending `(x, a)`
to `a • x.1`, for any non-degenerate solution on a left-zero semigroup. -/
noncomputable def leftZeroNormalClassEquiv {S : Type*} {s : S × S → S × S}
    (hs : IsSolution s) (hL : let _ := toSemigroup hs; Semigroup.IsLeftZeroSemigroup S)
    (hnd : IsNondegenerate s) :
    {x : S // thetaPerm hnd x = 1} × assocPermGroup hnd ≃ S :=
  let hc : YangBaxter.IsCommutative s := isCommutative_of_toSemigroup_isLeftZero hs hL
  { toFun p := p.2 • p.1.1
    invFun u :=
      let a : assocPermGroup hnd :=
        ⟨(thetaPerm hnd u)⁻¹, inv_mem (thetaPerm_mem_assocPermGroup hnd u)⟩
      ⟨⟨a⁻¹ • u, by
        rw [thetaPerm_smul_eq hs hc hnd a⁻¹ u, Subgroup.coe_inv, inv_inv]
        exact mul_inv_cancel (thetaPerm hnd u)⟩, a⟩
    left_inv p := by
      rcases p with ⟨⟨x, hx⟩, a⟩
      have hth : thetaPerm hnd (a • x) = (a⁻¹ : assocPermGroup hnd) := by
        rw [thetaPerm_smul_eq hs hc hnd a x, hx, one_mul]
        rfl
      have ha_eq :
          (⟨(thetaPerm hnd (a • x))⁻¹, inv_mem (thetaPerm_mem_assocPermGroup hnd (a • x))⟩ :
            assocPermGroup hnd) = a := by
        refine Subtype.ext ?_
        change (thetaPerm hnd (a • x))⁻¹ = (a : Equiv.Perm S)
        rw [hth, Subgroup.coe_inv, inv_inv]
      refine Prod.ext (Subtype.ext ?_) ha_eq
      change (⟨(thetaPerm hnd (a • x))⁻¹,
        inv_mem (thetaPerm_mem_assocPermGroup hnd (a • x))⟩ : assocPermGroup hnd)⁻¹ • (a • x) = x
      rw [ha_eq, inv_smul_smul]
    right_inv u := by
      dsimp only
      exact smul_inv_smul _ u }

/-- Explicit realization of any (possibly infinite) non-degenerate left-zero pentagon solution
`(S, s)` as `leftZeroExtMap (fun _ _ ↦ 1)` on
`{x : S // thetaPerm hnd x = 1} × assocPermGroup hnd`. -/
noncomputable def solEquivLeftZeroExtMap {S : Type*} {s : S × S → S × S}
    (hs : IsSolution s) (hL : let _ := toSemigroup hs; Semigroup.IsLeftZeroSemigroup S)
    (hnd : IsNondegenerate s) :
    YangBaxter.SolEquiv
      (leftZeroExtMap (X := {x : S // thetaPerm hnd x = 1}) (G := assocPermGroup hnd)
        fun _ _ ↦ 1) s where
  toEquiv := leftZeroNormalClassEquiv hs hL hnd
  map_sol p₁ p₂ := by
    rcases p₁ with ⟨⟨x, hx⟩, a⟩
    rcases p₂ with ⟨⟨y, hy⟩, b⟩
    have hc : YangBaxter.IsCommutative s := isCommutative_of_toSemigroup_isLeftZero hs hL
    have hmul : mul s (a • x) (b • y) = a • x := by
      let _ := toSemigroup hs
      exact (toSemigroup_mul hs (a • x) (b • y)).symm.trans
        (Semigroup.isLeftZeroSemigroup_iff.mp hL (a • x) (b • y))
    have hth : theta s (a • x) (b • y) = (a⁻¹ * b) • y := by
      have hpa : thetaPerm hnd (a • x) = (a⁻¹ : Equiv.Perm S) := by
        rw [thetaPerm_smul_eq hs hc hnd a x, hx, one_mul]
      change thetaPerm hnd (a • x) (b • y) = (a⁻¹ * b) • y
      rw [hpa, mul_smul]
      rfl
    change s (a • x, b • y) = (a • x, (a⁻¹ * b) • y)
    rw [pair_eq_mul_theta s (a • x) (b • y), hmul, hth]

/-- **Converse of `\label{costruzlz}`**: every non-degenerate pentagon solution `(S, s)` on a
left-zero semigroup (finite, infinite, or empty) is isomorphic to `leftZeroExtMap π` for some type
`X`, group `G`, and cocycle `π : G → G → Equiv.Perm X`. -/
theorem exists_leftZeroExtMap_solEquiv.{u} {S : Type u} {s : S × S → S × S}
    (hs : IsSolution s) (hL : let _ := toSemigroup hs; Semigroup.IsLeftZeroSemigroup S)
    (hnd : IsNondegenerate s) :
    ∃ (X G : Type u) (_ : Group G) (π : G → G → Equiv.Perm X),
      (∀ a b c : G, π (a⁻¹ * b) (a⁻¹ * c) * π a c = π b c) ∧
        Nonempty (YangBaxter.SolEquiv s (leftZeroExtMap π)) :=
  ⟨{x : S // thetaPerm hnd x = 1}, assocPermGroup hnd, inferInstance, fun _ _ ↦ 1,
    fun _ _ _ ↦ by simp only [mul_one], ⟨(solEquivLeftZeroExtMap hs hL hnd).symm⟩⟩

end LeftZeroExtension

/-! ### 3. Coboundary Family from Arbitrary Maps `σ : G → Equiv.Perm X` -/

section CoboundaryFamily

/-- Left-zero solution on `X × G` constructed from an arbitrary map `σ : G → Equiv.Perm X`:
$s((x, a), (y, b)) = ((x, a), (\sigma_{a^{-1} b} \sigma_b^{-1}(y), a^{-1} b))$. -/
def leftZeroCoboundaryMap {X G : Type*} [Group G] (σ : G → Equiv.Perm X) :
    (X × G) × (X × G) → (X × G) × (X × G) :=
  leftZeroExtMap fun a b ↦ σ (a⁻¹ * b) * (σ b)⁻¹

lemma leftZeroCoboundaryMap_def {X G : Type*} [Group G] (σ : G → Equiv.Perm X) :
    leftZeroCoboundaryMap σ = leftZeroExtMap fun a b ↦ σ (a⁻¹ * b) * (σ b)⁻¹ := rfl

@[simp, grind =]
lemma leftZeroCoboundaryMap_apply {X G : Type*} [Group G] (σ : G → Equiv.Perm X)
    (x y : X) (a b : G) :
    leftZeroCoboundaryMap σ ((x, a), (y, b)) = ((x, a), (σ (a⁻¹ * b) ((σ b)⁻¹ y), a⁻¹ * b)) := rfl

/-- The family `fun a b ↦ σ (a⁻¹ * b) * (σ b)⁻¹` satisfies the extension cocycle identity. -/
theorem leftZeroCoboundary_cocycle {X G : Type*} [Group G] (σ : G → Equiv.Perm X)
    (a b c : G) :
    (σ ((a⁻¹ * b)⁻¹ * (a⁻¹ * c)) * (σ (a⁻¹ * c))⁻¹) * (σ (a⁻¹ * c) * (σ c)⁻¹) =
      σ (b⁻¹ * c) * (σ c)⁻¹ := by
  have harg : (a⁻¹ * b)⁻¹ * (a⁻¹ * c) = b⁻¹ * c := by
    rw [mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc a a⁻¹ c, mul_inv_cancel, one_mul]
  rw [harg, mul_assoc, ← mul_assoc (σ (a⁻¹ * c))⁻¹ (σ (a⁻¹ * c)) (σ c)⁻¹, inv_mul_cancel,
    one_mul]

/-- `Papers.arxiv_2404_13758.leftZeroCoboundaryMap σ` is a pentagon solution. -/
theorem isSolution_leftZeroCoboundaryMap {X G : Type*} [Group G] (σ : G → Equiv.Perm X) :
    IsSolution (leftZeroCoboundaryMap σ) :=
  isSolution_leftZeroExtMap _ (leftZeroCoboundary_cocycle σ)

/-- `Papers.arxiv_2404_13758.leftZeroCoboundaryMap σ` is commutative. -/
theorem isCommutative_leftZeroCoboundaryMap {X G : Type*} [Group G] (σ : G → Equiv.Perm X) :
    YangBaxter.IsCommutative (leftZeroCoboundaryMap σ) :=
  isCommutative_leftZeroExtMap _

/-- `Papers.arxiv_2404_13758.leftZeroCoboundaryMap σ` is non-degenerate. -/
theorem isNondegenerate_leftZeroCoboundaryMap {X G : Type*} [Group G] (σ : G → Equiv.Perm X) :
    IsNondegenerate (leftZeroCoboundaryMap σ) :=
  isNondegenerate_leftZeroExtMap _

/-- `Papers.arxiv_2404_13758.leftZeroCoboundaryMap σ` is bijective. -/
theorem bijective_leftZeroCoboundaryMap {X G : Type*} [Group G] (σ : G → Equiv.Perm X) :
    Function.Bijective (leftZeroCoboundaryMap σ) :=
  bijective_leftZeroExtMap _

/-- The underlying semigroup of `Papers.arxiv_2404_13758.leftZeroCoboundaryMap σ` is left-zero. -/
theorem isLeftZeroSemigroup_toSemigroup_leftZeroCoboundaryMap {X G : Type*} [Group G]
    (σ : G → Equiv.Perm X) :
    let _ := toSemigroup (isSolution_leftZeroCoboundaryMap σ)
    Semigroup.IsLeftZeroSemigroup (X × G) :=
  fun _ _ ↦ rfl

/-- For nonempty `X`, `Ret(X × G, leftZeroCoboundaryMap σ)` is isomorphic to `(G, s_G)`. -/
noncomputable def retSolEquivLeftZeroCoboundaryMap {X G : Type*} [Nonempty X] [Group G]
    (σ : G → Equiv.Perm X) :
    YangBaxter.SolEquiv
      (retMap (isSolution_leftZeroCoboundaryMap σ) (isCommutative_leftZeroCoboundaryMap σ)
        (isNondegenerate_leftZeroCoboundaryMap σ))
      (groupIrretractableMap G) :=
  retSolEquivLeftZeroExtMap _ (leftZeroCoboundary_cocycle σ)

/-- If `G` is an elementary abelian $2$-group, `Papers.arxiv_2404_13758.leftZeroCoboundaryMap σ`
is involutive. -/
theorem involutive_leftZeroCoboundaryMap_of_isElemAbelian {X G : Type*} [Group G]
    (σ : G → Equiv.Perm X) (hE : (⊤ : Subgroup G).IsElemAbelian 2) :
    Function.Involutive (leftZeroCoboundaryMap σ) := by
  rintro ⟨⟨x, a⟩, ⟨y, b⟩⟩
  have hsq : a ^ 2 = 1 := hE.pow_eq_one trivial
  have hinv_eq : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by rwa [← sq])
  have haab : a⁻¹ * (a⁻¹ * b) = b := by
    rw [hinv_eq, ← mul_assoc, ← sq, hsq, one_mul]
  simp only [leftZeroCoboundaryMap_apply, haab]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change ((σ b * (σ (a⁻¹ * b))⁻¹) * (σ (a⁻¹ * b) * (σ b)⁻¹)) y = y
  rw [mul_assoc, ← mul_assoc (σ (a⁻¹ * b))⁻¹ (σ (a⁻¹ * b)) (σ b)⁻¹, inv_mul_cancel, one_mul,
    mul_inv_cancel, Equiv.Perm.one_apply]

/-- For nonempty `X`, `Papers.arxiv_2404_13758.leftZeroCoboundaryMap σ` is involutive iff `G` is
an elementary abelian $2$-group. -/
theorem involutive_leftZeroCoboundaryMap_iff {X G : Type*} [Nonempty X] [Group G]
    (σ : G → Equiv.Perm X) :
    Function.Involutive (leftZeroCoboundaryMap σ) ↔ (⊤ : Subgroup G).IsElemAbelian 2 := by
  constructor
  · intro hinv
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hsq : ∀ a : G, a ^ 2 = 1 := fun a ↦ by
      have hg := congrArg (fun p ↦ p.2.2) (hinv ((x₀, a), (x₀, 1)))
      simp only [leftZeroCoboundaryMap_apply, mul_one] at hg
      have hinv2 : (a⁻¹) ^ 2 = 1 := by rwa [sq]
      simpa only [inv_pow, inv_eq_one] using hinv2
    have := Group.isMulCommutative_of_forall_sq_eq_one hsq
    exact ⟨inferInstance, fun a _ ↦ hsq a⟩
  · exact involutive_leftZeroCoboundaryMap_of_isElemAbelian σ

end CoboundaryFamily

/-! ### 4. Classification of Finite Left-Zero Solutions with Cyclic Group -/

section CyclicClassification

/-- Canonical left-zero pentagon solution on `Fin m × ZMod n` with `m` orbits of size `n` and
cyclic associated permutation group `Multiplicative (ZMod n)`:
`s((i, j), (k, l)) = ((i, j), (k, l - j))`. -/
def cyclicLeftZeroMap (m n : ℕ) :
    (Fin m × ZMod n) × (Fin m × ZMod n) → (Fin m × ZMod n) × (Fin m × ZMod n) :=
  fun p ↦ (p.1, (p.2.1, p.2.2 - p.1.2))

lemma cyclicLeftZeroMap_def (m n : ℕ) :
    cyclicLeftZeroMap m n = fun p ↦ (p.1, (p.2.1, p.2.2 - p.1.2)) := rfl

@[simp, grind =]
lemma cyclicLeftZeroMap_apply (m n : ℕ) (i k : Fin m) (j l : ZMod n) :
    cyclicLeftZeroMap m n ((i, j), (k, l)) = ((i, j), (k, l - j)) := rfl

/-- First component operation `Pentagon.mul` of `Papers.arxiv_2404_13758.cyclicLeftZeroMap m n`
is left-zero. -/
@[grind =]
theorem mul_cyclicLeftZeroMap (m n : ℕ) (u v : Fin m × ZMod n) :
    mul (cyclicLeftZeroMap m n) u v = u := rfl

/-- Second component map `Pentagon.theta` of `Papers.arxiv_2404_13758.cyclicLeftZeroMap m n`. -/
@[grind =]
theorem theta_cyclicLeftZeroMap (m n : ℕ) (u v : Fin m × ZMod n) :
    theta (cyclicLeftZeroMap m n) u v = (v.1, v.2 - u.2) := rfl

/-- `Papers.arxiv_2404_13758.cyclicLeftZeroMap m n` is a pentagon solution. -/
theorem isSolution_cyclicLeftZeroMap (m n : ℕ) :
    IsSolution (cyclicLeftZeroMap m n) := by
  rw [isSolution_iff_equations]
  refine ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun ⟨i, j⟩ ⟨k, l⟩ ⟨p, q⟩ ↦ ?_⟩
  simp only [mul_cyclicLeftZeroMap, theta_cyclicLeftZeroMap]
  refine Prod.ext rfl (by ring)

/-- `Papers.arxiv_2404_13758.cyclicLeftZeroMap m n` is commutative. -/
theorem isCommutative_cyclicLeftZeroMap (m n : ℕ) :
    YangBaxter.IsCommutative (cyclicLeftZeroMap m n) :=
  isCommutative_of_mul_eq_fst fun _ _ ↦ rfl

/-- `Papers.arxiv_2404_13758.cyclicLeftZeroMap m n` is non-degenerate. -/
theorem isNondegenerate_cyclicLeftZeroMap (m n : ℕ) :
    IsNondegenerate (cyclicLeftZeroMap m n) := fun ⟨_, j⟩ ↦ by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun ⟨k, l⟩ ↦ (k, l + j), fun ⟨k, l⟩ ↦ ?_, fun ⟨k, l⟩ ↦ ?_⟩ <;>
    simp only [theta_cyclicLeftZeroMap, sub_add_cancel, add_sub_cancel_right]

/-- `Papers.arxiv_2404_13758.cyclicLeftZeroMap m n` is bijective. -/
theorem bijective_cyclicLeftZeroMap (m n : ℕ) :
    Function.Bijective (cyclicLeftZeroMap m n) :=
  (bijective_iff_isNondegenerate_of_mul_eq_fst fun _ _ ↦ rfl).mpr
    (isNondegenerate_cyclicLeftZeroMap m n)

/-- The underlying semigroup of `Papers.arxiv_2404_13758.cyclicLeftZeroMap m n` is a left-zero
semigroup. -/
theorem isLeftZeroSemigroup_toSemigroup_cyclicLeftZeroMap (m n : ℕ) :
    let _ := toSemigroup (isSolution_cyclicLeftZeroMap m n)
    Semigroup.IsLeftZeroSemigroup (Fin m × ZMod n) :=
  fun _ _ ↦ rfl

private lemma natCard_carrier_cyclicLeftZeroMap (m n : ℕ) :
    Nat.card (Fin m × ZMod n) = m * n := by
  rw [Nat.card_prod, Nat.card_fin, Nat.card_zmod]

/-- Explicit group isomorphism
`Multiplicative (ZMod n) ≃* assocPermGroup (isNondegenerate_cyclicLeftZeroMap m n)` for `m > 0`.
-/
noncomputable def cyclicLeftZeroAssocPermEquiv (m n : ℕ) [NeZero m] :
    Multiplicative (ZMod n) ≃* assocPermGroup (isNondegenerate_cyclicLeftZeroMap m n) := by
  let hnd := isNondegenerate_cyclicLeftZeroMap m n
  have hform : ∀ p ∈ assocPermGroup hnd, ∀ (i : Fin m) (j : ZMod n),
      p (i, j) = (i, j + (p (0, 0)).2) := by
    intro p hp
    induction hp using Subgroup.closure_induction with
    | mem q hq =>
      rcases hq with ⟨⟨a, t⟩, rfl⟩
      intro i j
      simp only [thetaPerm_coe, theta_cyclicLeftZeroMap, zero_sub]
      exact Prod.ext rfl (sub_eq_add_neg j t)
    | one =>
      intro i j
      simp only [Equiv.Perm.one_apply, add_zero]
    | mul f g _ _ ihf ihg =>
      intro i j
      have hfg := ihf (g (0, 0)).1 (g (0, 0)).2
      rw [Prod.mk.eta] at hfg
      rw [Equiv.Perm.mul_apply, ihg i j, ihf i (j + (g (0, 0)).2), Equiv.Perm.mul_apply, hfg,
        add_assoc]
    | inv f _ ihf =>
      intro i j
      have hfinv : ∀ u : Fin m × ZMod n, f (f⁻¹ u) = u := fun u ↦ by
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      have h0 := hfinv (0, 0)
      rw [ihf (f⁻¹ (0, 0)).1 (f⁻¹ (0, 0)).2] at h0
      have h0_snd : (f⁻¹ (0, 0)).2 + (f (0, 0)).2 = 0 := congrArg Prod.snd h0
      have hij := hfinv (i, j)
      rw [ihf (f⁻¹ (i, j)).1 (f⁻¹ (i, j)).2] at hij
      have hfst : (f⁻¹ (i, j)).1 = i := congrArg Prod.fst hij
      have hsnd : (f⁻¹ (i, j)).2 + (f (0, 0)).2 = j := congrArg Prod.snd hij
      refine Prod.ext hfst ?_
      calc (f⁻¹ (i, j)).2 = j - (f (0, 0)).2 := eq_sub_of_add_eq hsnd
        _ = j + -(f (0, 0)).2 := sub_eq_add_neg _ _
        _ = j + (f⁻¹ (0, 0)).2 := by rw [← eq_neg_of_add_eq_zero_left h0_snd]
  refine ⟨⟨fun k ↦ ⟨thetaPerm hnd (0, -(Multiplicative.toAdd k)),
      thetaPerm_mem_assocPermGroup hnd (0, -(Multiplicative.toAdd k))⟩,
    fun p ↦ Multiplicative.ofAdd (p.1 (0, 0)).2, fun k ↦ ?_, fun p ↦ ?_⟩, fun k₁ k₂ ↦ ?_⟩
  · apply Multiplicative.toAdd.injective
    change (thetaPerm hnd (0, -(Multiplicative.toAdd k)) (0, 0)).2 = Multiplicative.toAdd k
    simp only [thetaPerm_coe, theta_cyclicLeftZeroMap, zero_sub, neg_neg]
  · refine Subtype.ext (Equiv.ext fun ⟨i, j⟩ ↦ ?_)
    change thetaPerm hnd (0, -(p.1 (0, 0)).2) (i, j) = p.1 (i, j)
    rw [hform p.1 p.2 i j]
    simp only [thetaPerm_coe, theta_cyclicLeftZeroMap, sub_neg_eq_add]
  · refine Subtype.ext (Equiv.ext fun ⟨i, j⟩ ↦ ?_)
    change thetaPerm hnd (0, -(Multiplicative.toAdd (k₁ * k₂))) (i, j) =
      (thetaPerm hnd (0, -(Multiplicative.toAdd k₁)) *
        thetaPerm hnd (0, -(Multiplicative.toAdd k₂))) (i, j)
    simp only [toAdd_mul, Equiv.Perm.mul_apply, thetaPerm_coe, theta_cyclicLeftZeroMap,
      sub_neg_eq_add]
    exact Prod.ext rfl (by ring)

@[simp, grind =]
lemma cyclicLeftZeroAssocPermEquiv_apply (m n : ℕ) [NeZero m]
    (k : Multiplicative (ZMod n)) (i : Fin m) (j : ZMod n) :
    (cyclicLeftZeroAssocPermEquiv m n k : Equiv.Perm (Fin m × ZMod n)) (i, j) =
      (i, j + Multiplicative.toAdd k) := by
  change thetaPerm (isNondegenerate_cyclicLeftZeroMap m n) (0, -(Multiplicative.toAdd k))
    (i, j) = (i, j + Multiplicative.toAdd k)
  simp only [thetaPerm_coe, theta_cyclicLeftZeroMap, sub_neg_eq_add]

/-- For `m > 0`, `assocPermGroup (isNondegenerate_cyclicLeftZeroMap m n)` is cyclic of
cardinality `n`. -/
theorem isCyclic_assocPermGroup_cyclicLeftZeroMap (m n : ℕ) [NeZero m] :
    IsCyclic (assocPermGroup (isNondegenerate_cyclicLeftZeroMap m n)) :=
  isCyclic_of_surjective (cyclicLeftZeroAssocPermEquiv m n)
    (cyclicLeftZeroAssocPermEquiv m n).surjective

/-- For `m > 0`, `Nat.card (assocPermGroup (isNondegenerate_cyclicLeftZeroMap m n)) = n`. -/
theorem natCard_assocPermGroup_cyclicLeftZeroMap (m n : ℕ) [NeZero m] :
    Nat.card (assocPermGroup (isNondegenerate_cyclicLeftZeroMap m n)) = n := by
  rw [← Nat.card_congr (cyclicLeftZeroAssocPermEquiv m n).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private theorem natCard_orbit_of_isSemiregular {G Ω : Type*} [Group G] [MulAction G Ω]
    (hsemi : MulAction.IsSemiregular G Ω) (x : Ω) :
    Nat.card (MulAction.orbit G x) = Nat.card G := by
  refine (Nat.card_congr (Equiv.ofBijective (fun g : G ↦
    (⟨g • x, MulAction.mem_orbit x g⟩ : MulAction.orbit G x))
    ⟨fun g₁ g₂ h ↦ hsemi.smul_left_injective x (congrArg Subtype.val h), fun y ↦ ?_⟩)).symm
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp y.2
  exact ⟨g, Subtype.ext hg⟩

private theorem natCard_quotient_mul_eq_of_isSemiregular {G Ω : Type*} [Group G] [MulAction G Ω]
    (hsemi : MulAction.IsSemiregular G Ω) :
    Nat.card (MulAction.orbitRel.Quotient G Ω) * Nat.card G = Nat.card Ω := by
  have horb : ∀ x : Ω, ∃ g : G, g • (Quotient.mk'' x : MulAction.orbitRel.Quotient G Ω).out = x :=
    fun x ↦ by
      let q : MulAction.orbitRel.Quotient G Ω := Quotient.mk'' x
      obtain ⟨g, hg⟩ := Quotient.exact q.out_eq'.symm
      exact ⟨g, hg⟩
  let e : MulAction.orbitRel.Quotient G Ω × G ≃ Ω :=
    { toFun p := p.2 • p.1.out
      invFun x := ⟨Quotient.mk'' x, (horb x).choose⟩
      left_inv p := by
        rcases p with ⟨q, g⟩
        dsimp only
        have hq : Quotient.mk'' (g • q.out) = q :=
          (Quotient.sound (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩)).trans q.out_eq'
        refine Prod.ext hq ?_
        have hspec : (horb (g • q.out)).choose • q.out = g • q.out := by
          have h := (horb (g • q.out)).choose_spec
          simpa only [hq] using h
        exact hsemi.smul_left_injective q.out hspec
      right_inv x := (horb x).choose_spec }
  rw [← Nat.card_prod, Nat.card_congr e]

/-- Every orbit of `Papers.arxiv_2404_13758.cyclicLeftZeroMap m n` ($m > 0$) has cardinality `n`.
-/
theorem natCard_orbit_cyclicLeftZeroMap (m n : ℕ) [NeZero m] (p : Fin m × ZMod n) :
    Nat.card (MulAction.orbit (assocPermGroup (isNondegenerate_cyclicLeftZeroMap m n)) p) = n := by
  rw [natCard_orbit_of_isSemiregular (isSemiregular_assocPermGroup
      (isSolution_cyclicLeftZeroMap m n) (isCommutative_cyclicLeftZeroMap m n)
      (isNondegenerate_cyclicLeftZeroMap m n)) p,
    natCard_assocPermGroup_cyclicLeftZeroMap m n]

/-- The number of orbits of `Papers.arxiv_2404_13758.cyclicLeftZeroMap m n` ($m, n > 0$) is `m`.
-/
theorem natCard_orbitQuotient_cyclicLeftZeroMap (m n : ℕ) [NeZero m] [NeZero n] :
    Nat.card (MulAction.orbitRel.Quotient
      (assocPermGroup (isNondegenerate_cyclicLeftZeroMap m n)) (Fin m × ZMod n)) = m := by
  have hmul := natCard_quotient_mul_eq_of_isSemiregular (isSemiregular_assocPermGroup
    (isSolution_cyclicLeftZeroMap m n) (isCommutative_cyclicLeftZeroMap m n)
    (isNondegenerate_cyclicLeftZeroMap m n))
  rw [natCard_assocPermGroup_cyclicLeftZeroMap m n, natCard_carrier_cyclicLeftZeroMap m n] at hmul
  exact Nat.mul_right_cancel (NeZero.pos n) hmul

/-- Two canonical cyclic left-zero solutions `cyclicLeftZeroMap m n` and
`cyclicLeftZeroMap m' n'` ($m, n, m', n' > 0$) are isomorphic iff `m = m'` and `n = n'`. -/
theorem nonempty_solEquiv_cyclicLeftZeroMap_iff {m n m' n' : ℕ}
    [NeZero m] [NeZero n] [NeZero m'] [NeZero n'] :
    Nonempty (YangBaxter.SolEquiv (cyclicLeftZeroMap m n) (cyclicLeftZeroMap m' n')) ↔
      m = m' ∧ n = n' := by
  constructor
  · rintro ⟨e⟩
    have hn : n = n' := by
      rw [← natCard_assocPermGroup_cyclicLeftZeroMap m n,
        ← natCard_assocPermGroup_cyclicLeftZeroMap m' n']
      exact Nat.card_congr
        (SolEquiv.assocPermGroupMulEquiv (isNondegenerate_cyclicLeftZeroMap m n)
          (isNondegenerate_cyclicLeftZeroMap m' n') e).toEquiv
    have hmn : m * n = m' * n' := by
      rw [← natCard_carrier_cyclicLeftZeroMap m n, ← natCard_carrier_cyclicLeftZeroMap m' n']
      exact Nat.card_congr e.toEquiv
    rw [← hn] at hmn
    exact ⟨Nat.mul_right_cancel (NeZero.pos n) hmn, hn⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨YangBaxter.SolEquiv.refl _⟩

/-- **Classification of finite left-zero solutions with cyclic permutation group**: any finite
nonempty non-degenerate pentagon solution `(S, s)` on a left-zero semigroup with cyclic
`assocPermGroup hnd` has `m` orbits each of size `n` (`m, n > 0`, `m * n = |S|`), and is
isomorphic to `cyclicLeftZeroMap m n`. -/
theorem cyclicLeftZero_classification {S : Type*} [Finite S] [Nonempty S]
    {s : S × S → S × S} (hs : IsSolution s)
    (hL : let _ := toSemigroup hs; Semigroup.IsLeftZeroSemigroup S)
    (hnd : IsNondegenerate s) (hcyc : IsCyclic (assocPermGroup hnd)) :
    let m := Nat.card (MulAction.orbitRel.Quotient (assocPermGroup hnd) S)
    let n := Nat.card (assocPermGroup hnd)
    0 < m ∧ 0 < n ∧ m * n = Nat.card S ∧
      (∀ x : S, Nat.card (MulAction.orbit (assocPermGroup hnd) x) = n) ∧
      Nonempty (YangBaxter.SolEquiv s (cyclicLeftZeroMap m n)) := by
  intro m n
  have hc : YangBaxter.IsCommutative s := isCommutative_of_toSemigroup_isLeftZero hs hL
  have hsemi := isSemiregular_assocPermGroup hs hc hnd
  have : Nonempty (MulAction.orbitRel.Quotient (assocPermGroup hnd) S) :=
    ⟨Quotient.mk'' (Classical.arbitrary S)⟩
  have hm_pos : 0 < m := Nat.card_pos
  have hn_pos : 0 < n := Nat.card_pos
  have hmul : m * n = Nat.card S := natCard_quotient_mul_eq_of_isSemiregular hsemi
  have horb : ∀ x : S, Nat.card (MulAction.orbit (assocPermGroup hnd) x) = n := fun x ↦
    natCard_orbit_of_isSemiregular hsemi x
  refine ⟨hm_pos, hn_pos, hmul, horb, ?_⟩
  let X := {x : S // thetaPerm hnd x = 1}
  have eXQ : X ≃ MulAction.orbitRel.Quotient (assocPermGroup hnd) S :=
    Equiv.ofBijective (fun x ↦ Quotient.mk'' x.1)
      ⟨fun x₁ x₂ h ↦ by
        obtain ⟨g, hg⟩ := Quotient.exact h
        have hth := thetaPerm_smul_eq hs hc hnd g x₂.1
        change thetaPerm hnd (g • x₂.1) = thetaPerm hnd x₂.1 * (g : Equiv.Perm S)⁻¹ at hth
        rw [show g • x₂.1 = x₁.1 from hg, x₁.2, x₂.2, one_mul] at hth
        have hg1 : g = 1 := Subtype.ext (inv_eq_one.mp hth.symm)
        change g • x₂.1 = x₁.1 at hg
        have hx : x₂.1 = x₁.1 := by rw [← hg, hg1, one_smul]
        exact Subtype.ext hx.symm,
      fun q ↦ by
        obtain ⟨z, hz_orb, hz_one⟩ := exists_thetaPerm_eq_one_of_mem_orbit hs hc hnd q.out
        exact ⟨⟨z, hz_one⟩, (Quotient.sound (MulAction.mem_orbit_iff.mp hz_orb)).trans q.out_eq'⟩⟩
  have hcardX : Nat.card X = m := Nat.card_congr eXQ
  let _ : Fintype X := Fintype.ofFinite X
  let eX : X ≃ Fin m := Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, hcardX])
  let eG : assocPermGroup hnd ≃* Multiplicative (ZMod n) := (zmodCyclicMulEquiv hcyc).symm
  let eMid : YangBaxter.SolEquiv
      (leftZeroExtMap (X := X) (G := assocPermGroup hnd) fun _ _ ↦ 1)
      (cyclicLeftZeroMap m n) :=
    { toEquiv :=
        { toFun p := (eX p.1, Multiplicative.toAdd (eG p.2))
          invFun p := (eX.symm p.1, eG.symm (Multiplicative.ofAdd p.2))
          left_inv p := by
            simp only [Equiv.symm_apply_apply, ofAdd_toAdd, MulEquiv.symm_apply_apply]
          right_inv p := by
            simp only [Equiv.apply_symm_apply, MulEquiv.apply_symm_apply, toAdd_ofAdd] }
      map_sol p₁ p₂ := by
        rcases p₁ with ⟨x, a⟩
        rcases p₂ with ⟨y, b⟩
        simp only [leftZeroExtMap_apply, Equiv.Perm.one_apply, cyclicLeftZeroMap_apply, map_mul,
          map_inv, toAdd_mul, toAdd_inv, Prod.mk.injEq, true_and]
        exact sub_eq_neg_add (Multiplicative.toAdd (eG b)) (Multiplicative.toAdd (eG a)) }
  exact ⟨(solEquivLeftZeroExtMap hs hL hnd).symm.trans eMid⟩

/-- Uniqueness form of `\label{classcic}`: every finite nonempty non-degenerate left-zero
pentagon solution `(S, s)` of size `r` with cyclic `assocPermGroup` determines a unique positive
integer pair `(m, n)` with `m * n = r` and `s ≃ cyclicLeftZeroMap m n`. -/
theorem existsUnique_cyclicLeftZero_params {S : Type*} [Finite S] [Nonempty S]
    {s : S × S → S × S} (hs : IsSolution s)
    (hL : let _ := toSemigroup hs; Semigroup.IsLeftZeroSemigroup S)
    (hnd : IsNondegenerate s) (hcyc : IsCyclic (assocPermGroup hnd)) :
    ∃! p : ℕ × ℕ, 0 < p.1 ∧ 0 < p.2 ∧ p.1 * p.2 = Nat.card S ∧
      Nonempty (YangBaxter.SolEquiv s (cyclicLeftZeroMap p.1 p.2)) := by
  obtain ⟨hm_pos, hn_pos, hmul, _, ⟨e⟩⟩ :=
    cyclicLeftZero_classification hs hL hnd hcyc
  refine ⟨(Nat.card (MulAction.orbitRel.Quotient (assocPermGroup hnd) S),
      Nat.card (assocPermGroup hnd)), ⟨hm_pos, hn_pos, hmul, ⟨e⟩⟩, ?_⟩
  rintro ⟨m', n'⟩ ⟨hm', hn', _, ⟨e'⟩⟩
  have : NeZero (Nat.card (MulAction.orbitRel.Quotient (assocPermGroup hnd) S)) := ⟨hm_pos.ne'⟩
  have : NeZero (Nat.card (assocPermGroup hnd)) := ⟨hn_pos.ne'⟩
  have : NeZero m' := ⟨hm'.ne'⟩
  have : NeZero n' := ⟨hn'.ne'⟩
  obtain ⟨hm_eq, hn_eq⟩ := (nonempty_solEquiv_cyclicLeftZeroMap_iff (m := _) (n := _) (m' := m')
    (n' := n')).mp ⟨e.symm.trans e'⟩
  exact Prod.ext hm_eq.symm hn_eq.symm

end CyclicClassification

/-! ### 5. Concrete Verification Witnesses -/

section Witnesses

/-- Concrete finite cyclic left-zero witness (`m = 3`, `n = 3`, `r = 9`):
`cyclicLeftZeroMap 3 3` is a non-involutive commutative non-degenerate solution with cyclic
associated permutation group of order `3`, `3` orbits of size `3`, and `Ret` isomorphic to
`(ZMod 3, addGroupNegAddMap)`. -/
theorem cyclicLeftZero_fin_three_zmod_three_witness :
    let s := cyclicLeftZeroMap 3 3
    let hnd := isNondegenerate_cyclicLeftZeroMap 3 3
    IsSolution s ∧
      YangBaxter.IsCommutative s ∧
      IsNondegenerate s ∧
      ¬ Function.Involutive s ∧
      IsCyclic (assocPermGroup hnd) ∧
      Nat.card (assocPermGroup hnd) = 3 ∧
      Nat.card (MulAction.orbitRel.Quotient (assocPermGroup hnd) (Fin 3 × ZMod 3)) = 3 ∧
      (∀ p : Fin 3 × ZMod 3, Nat.card (MulAction.orbit (assocPermGroup hnd) p) = 3) ∧
      Nonempty (YangBaxter.SolEquiv
        (retMap (isSolution_cyclicLeftZeroMap 3 3) (isCommutative_cyclicLeftZeroMap 3 3) hnd)
        (addGroupNegAddMap (ZMod 3))) := by
  let s := cyclicLeftZeroMap 3 3
  have hs := isSolution_cyclicLeftZeroMap 3 3
  have hc := isCommutative_cyclicLeftZeroMap 3 3
  have hnd := isNondegenerate_cyclicLeftZeroMap 3 3
  have hnot_inv : ¬ Function.Involutive s := fun h ↦ by
    have hpt := congrArg (fun p ↦ p.2.2) (h ((0, 1), (0, 0)))
    revert hpt
    decide
  have hret : Nonempty (YangBaxter.SolEquiv (retMap hs hc hnd) (addGroupNegAddMap (ZMod 3))) := by
    have hL : let _ := toSemigroup hs; Semigroup.IsLeftZeroSemigroup (Fin 3 × ZMod 3) :=
      isLeftZeroSemigroup_toSemigroup_cyclicLeftZeroMap 3 3
    let eOrb := orbitRestrictSolEquivRet hs hL hnd (0, (0 : ZMod 3))
    have eMod : YangBaxter.SolEquiv
        (isSubsolution_orbit hs hL hnd (0, (0 : ZMod 3))).restrictMap
        (addGroupNegAddMap (ZMod 3)) :=
      { toEquiv :=
          { toFun z := z.1.2
            invFun a := ⟨(0, a), by
              refine ⟨cyclicLeftZeroAssocPermEquiv 3 3 (Multiplicative.ofAdd a), ?_⟩
              change (cyclicLeftZeroAssocPermEquiv 3 3 (Multiplicative.ofAdd a) :
                Equiv.Perm (Fin 3 × ZMod 3)) (0, 0) = (0, a)
              rw [cyclicLeftZeroAssocPermEquiv_apply, zero_add, toAdd_ofAdd]⟩
            left_inv z := by
              obtain ⟨z', ⟨g, rfl⟩⟩ := z
              refine Subtype.ext ?_
              obtain ⟨k, hk⟩ := (cyclicLeftZeroAssocPermEquiv 3 3).surjective g
              rw [← hk]
              change ((0 : Fin 3), ((cyclicLeftZeroAssocPermEquiv 3 3 k : Equiv.Perm _)
                ((0 : Fin 3), (0 : ZMod 3))).2) =
                (cyclicLeftZeroAssocPermEquiv 3 3 k : Equiv.Perm _) ((0 : Fin 3), (0 : ZMod 3))
              rw [cyclicLeftZeroAssocPermEquiv_apply]
            right_inv _ := rfl }
        map_sol z₁ z₂ := Prod.ext rfl (sub_eq_neg_add _ _).symm }
    exact ⟨eOrb.symm.trans eMod⟩
  exact ⟨hs, hc, hnd, hnot_inv, isCyclic_assocPermGroup_cyclicLeftZeroMap 3 3,
    natCard_assocPermGroup_cyclicLeftZeroMap 3 3,
    natCard_orbitQuotient_cyclicLeftZeroMap 3 3,
    natCard_orbit_cyclicLeftZeroMap 3 3, hret⟩

/-- Concrete coboundary separation witness: on `Bool × ZMod 2` with swap permutation,
`leftZeroCoboundaryMap` is involutive, whereas on `Bool × ZMod 3` it is non-involutive (and
both have `Ret` isomorphic to `(ZMod k, s_{ZMod k})`). -/
theorem leftZeroCoboundary_involutive_witness :
    let σ₂ : Multiplicative (ZMod 2) → Equiv.Perm Bool :=
      fun a ↦ if a = Multiplicative.ofAdd 0 then 1 else Equiv.swap false true
    let σ₃ : Multiplicative (ZMod 3) → Equiv.Perm Bool :=
      fun a ↦ if a = Multiplicative.ofAdd 0 then 1 else Equiv.swap false true
    IsSolution (leftZeroCoboundaryMap σ₂) ∧
      Function.Involutive (leftZeroCoboundaryMap σ₂) ∧
      IsSolution (leftZeroCoboundaryMap σ₃) ∧
      ¬ Function.Involutive (leftZeroCoboundaryMap σ₃) ∧
      Nonempty (YangBaxter.SolEquiv
        (retMap (isSolution_leftZeroCoboundaryMap σ₂)
          (isCommutative_leftZeroCoboundaryMap σ₂)
          (isNondegenerate_leftZeroCoboundaryMap σ₂))
        (groupIrretractableMap (Multiplicative (ZMod 2)))) := by
  let σ₂ : Multiplicative (ZMod 2) → Equiv.Perm Bool :=
    fun a ↦ if a = Multiplicative.ofAdd 0 then 1 else Equiv.swap false true
  let σ₃ : Multiplicative (ZMod 3) → Equiv.Perm Bool :=
    fun a ↦ if a = Multiplicative.ofAdd 0 then 1 else Equiv.swap false true
  have hE₂ : (⊤ : Subgroup (Multiplicative (ZMod 2))).IsElemAbelian 2 := by
    refine ⟨inferInstance, fun x _ ↦ ?_⟩
    apply Multiplicative.toAdd.injective
    have hx : Multiplicative.toAdd x = 0 ∨ Multiplicative.toAdd x = 1 := by
      fin_cases x <;> [left; right] <;> rfl
    rcases hx with h | h <;> rw [toAdd_pow, h] <;> decide
  have hnot_E₃ : ¬ (⊤ : Subgroup (Multiplicative (ZMod 3))).IsElemAbelian 2 := fun h ↦ by
    have hsq : (Multiplicative.ofAdd (1 : ZMod 3)) ^ 2 = 1 := h.pow_eq_one trivial
    have hadd := congrArg Multiplicative.toAdd hsq
    revert hadd
    decide
  exact ⟨isSolution_leftZeroCoboundaryMap σ₂,
    (involutive_leftZeroCoboundaryMap_iff σ₂).mpr hE₂,
    isSolution_leftZeroCoboundaryMap σ₃,
    fun hinv ↦ hnot_E₃ ((involutive_leftZeroCoboundaryMap_iff σ₃).mp hinv),
    ⟨retSolEquivLeftZeroCoboundaryMap σ₂⟩⟩

/-- Concrete infinite witness for Section 5: on `ℤ × ℤ`, `leftZeroExtMap (fun _ _ ↦ 1)` is a
commutative non-degenerate left-zero solution on an infinite carrier whose retraction is isomorphic
to `(ℤ, s_ℤ)` and whose `assocPermGroup`-orbit on `(0, 1)` is a subsolution isomorphic to
`Ret`. -/
theorem infinite_leftZeroExt_int_witness :
    let π : Multiplicative ℤ → Multiplicative ℤ → Equiv.Perm ℤ := fun _ _ ↦ 1
    let s := leftZeroExtMap π
    Infinite (ℤ × Multiplicative ℤ) ∧
      IsSolution s ∧
      YangBaxter.IsCommutative s ∧
      IsNondegenerate s ∧
      ∃ (hs : IsSolution s) (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s),
        Nonempty (YangBaxter.SolEquiv (retMap hs hc hnd)
          (groupIrretractableMap (Multiplicative ℤ))) ∧
        ∃ hsub : IsSubsolution s (MulAction.orbit (assocPermGroup hnd) (0, 1)),
          Nonempty (YangBaxter.SolEquiv hsub.restrictMap (retMap hs hc hnd)) := by
  let π : Multiplicative ℤ → Multiplicative ℤ → Equiv.Perm ℤ := fun _ _ ↦ 1
  have hcoc : ∀ a b c : Multiplicative ℤ, π (a⁻¹ * b) (a⁻¹ * c) * π a c = π b c :=
    fun _ _ _ ↦ mul_one 1
  have hs := isSolution_leftZeroExtMap π hcoc
  have hc := isCommutative_leftZeroExtMap π
  have hnd := isNondegenerate_leftZeroExtMap π
  exact ⟨inferInstance, hs, hc, hnd, hs, hc, hnd,
    ⟨retSolEquivLeftZeroExtMap π hcoc⟩,
    isSubsolution_orbit hs (isLeftZeroSemigroup_toSemigroup_leftZeroExtMap π hcoc) hnd (0, 1),
    ⟨orbitRestrictSolEquivRet hs (isLeftZeroSemigroup_toSemigroup_leftZeroExtMap π hcoc) hnd
      (0, 1)⟩⟩

end Witnesses

end Papers.arxiv_2404_13758
