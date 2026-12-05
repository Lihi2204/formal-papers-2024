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

public import Papers.arxiv_2405_19105.GeneralReflections
public import Papers.arxiv_2405_19105.MatchedSemilattice
public import Papers.arxiv_2405_19105.TwistedUnion

/-!
# Source Discrepancy Counterexamples

This module provides finite, non-degenerate counterexamples on canonical carriers for the eight
statement discrepancies documented in `README.md#formalization-notes` for Andrea Albano,
Marzia Mazzotta, and Paola Stefanelli, *Reflections to set-theoretic solutions of the Yang-Baxter
equation* (`arXiv:2405.19105`), proved under standard Lean axioms.

## Main declarations

1. `errataRackTwist_backward_counterexample`, `errataRackTwist_forward_counterexample`:
   both directions of the commutation equivalence in `\label{soluzione_assoc_rack}` fail without
   relating $\omega$ to $\mathcal{K}(X, r_\triangleright)$.
2. `ErrataRightQuandle`, `errataPropReflRnd_and_BijNondeg_counterexample`:
   four-element right quandle showing that the converse directions of `\label{prop:refl-rnd}`,
   `\label{cor_right-bij}` (parts 1 and 2), `\label{prop:refl-bnsol}` (part 2), and
   `\label{rem:maps-lambda-rho-cent-inv}` require the derived `(T)` compatibility.
3. `ErrataCompRightShelf`, `errataRightNondegenerate_comp_counterexample`:
   five-element non-bijective right shelf showing that the composition of two $\rho$-invariant
   reflections of a right non-degenerate solution need not be a reflection.
4. `errataIdempRightSol`, `errataIdempotentRightNondegenerate_counterexample`:
   four-element idempotent right non-degenerate solution admitting a non-identity bijective
   $\lambda$-centralizing reflection.
5. `errataEx8Phi_kappa4_ne`:
   in the eight-element Section 4 example, $\varphi \circ \kappa_4 \circ \varphi = \kappa' \neq
   \kappa_4$.
6. `errataStrongSemilattice_printed_ge_counterexample`,
   `errataStrongSemilattice_forward_counterexample`:
   two-component semilattice counterexamples for both the printed $\alpha \geq \beta$ condition and
   the necessity (`\to`) of the repaired $\alpha \leq \beta$ condition `(S)` in Section 5.2.
7. `errataExTwi_not_bijective_or_nondegenerate`,
   `errataTwistedUnion_solEquiv_noninvolutive_counterexample`:
   counterexamples for `\label{ex_twi}` when $\kappa$ is not an automorphism and for the first
   closing example after `\label{teo_twi}` when the self-equivalences are not involutive.
-/

@[expose] public section

namespace Papers.arxiv_2405_19105

open YangBaxter
open scoped Quandles
open scoped Papers.arxiv_2405_19105

/-! ### 1. Proposition `\label{soluzione_assoc_rack}` (Section 2) -/

section ErrataRackTwist

/-- Backward counterexample to `\label{soluzione_assoc_rack}`: on `CyclicRack 3` with $\kappa =
\mathrm{id}$ and constant map $\omega \equiv 0$, $\kappa \circ \omega = \omega \circ \kappa$ holds
while $\omega \notin \mathcal{K}(\mathrm{CyclicRack}\ 3, r_\kappa)$. -/
theorem errataRackTwist_backward_counterexample :
    let hκ : (id : CyclicRack 3 → CyclicRack 3) ∈
      bijReflectionSet (leftShelfSol (CyclicRack 3)) :=
      ⟨isReflection_id _, Function.bijective_id⟩
    let ω : CyclicRack 3 → CyclicRack 3 := fun _ ↦ .ofZMod 0
    (id ∘ ω = ω ∘ id) ∧ ¬ IsReflection (rackTwistSol (CyclicRack 3) hκ) ω := by
  intro hκ ω
  refine ⟨rfl, fun hr ↦ ?_⟩
  have h00 := (isReflection_iff_forall _ ω).mp hr (.ofZMod 0) (.ofZMod 0)
  have hid : ∀ z : CyclicRack 3,
      (Equiv.ofBijective (id : CyclicRack 3 → CyclicRack 3)
        ((mem_bijReflectionSet_iff (leftShelfSol (CyclicRack 3)) id).mp hκ).2).symm z = z :=
    fun z ↦ (Equiv.ofBijective id _).symm_apply_eq.mpr rfl
  simp only [ω, rackTwistSol_apply, Prod.map_apply, id_eq, hid, CyclicRack.ofZMod_act,
    zero_add, Prod.mk.injEq] at h00
  have hval := congrArg CyclicRack.toZMod h00.2
  exact absurd hval (by decide)

/-- Involutive swap map $(0\ 1)$ on `PermRack (Fin 3) 1`. -/
def errataPermRackSwap (x : PermRack (Fin 3) 1) : PermRack (Fin 3) 1 :=
  .ofVal (Equiv.swap 0 1 x.val)

lemma errataPermRackSwap_def (x : PermRack (Fin 3) 1) :
    errataPermRackSwap x = .ofVal (Equiv.swap 0 1 x.val) := rfl

@[simp, grind =] lemma errataPermRackSwap_val (x : PermRack (Fin 3) 1) :
    (errataPermRackSwap x).val = Equiv.swap 0 1 x.val := rfl

/-- Forward counterexample to `\label{soluzione_assoc_rack}`: on the trivial three-element quandle
`PermRack (Fin 3) 1` with $\kappa = (0\ 1) \in \mathcal{K}_{\mathrm{bij}}(X, r_\triangleright)$ and
constant map $\omega \equiv 0$, $\omega$ is a reflection for $r_\kappa$ even though
$\kappa \circ \omega \neq \omega \circ \kappa$. -/
theorem errataRackTwist_forward_counterexample :
    ∃ hκ : errataPermRackSwap ∈ bijReflectionSet (leftShelfSol (PermRack (Fin 3) 1)),
      let ω : PermRack (Fin 3) 1 → PermRack (Fin 3) 1 := fun _ ↦ .ofVal 0
      IsReflection (rackTwistSol (PermRack (Fin 3) 1) hκ) ω ∧
        errataPermRackSwap ∘ ω ≠ ω ∘ errataPermRackSwap := by
  have hinv : Function.Involutive errataPermRackSwap := fun x ↦
    PermRack.ext <| by simp only [errataPermRackSwap_val, Equiv.swap_apply_self]
  have hκ : errataPermRackSwap ∈ bijReflectionSet (leftShelfSol (PermRack (Fin 3) 1)) := by
    refine ⟨(isReflection_leftShelfSol_rack_iff_pointwise _).mpr ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
      hinv.bijective⟩
  refine ⟨hκ, ?_⟩
  intro ω
  have hsymm : ∀ z : PermRack (Fin 3) 1,
      (Equiv.ofBijective errataPermRackSwap
        ((mem_bijReflectionSet_iff _ _).mp hκ).2).symm z = errataPermRackSwap z := fun z ↦
    (Equiv.ofBijective errataPermRackSwap _).symm_apply_eq.mpr (hinv z).symm
  refine ⟨(isReflection_iff_forall _ ω).mpr fun x y ↦ ?_, fun hcomm ↦ ?_⟩
  · simp only [ω, rackTwistSol_apply, Prod.map_apply, id_eq, hsymm, PermRack.act_eq,
      Prod.mk.injEq]
    exact ⟨trivial, PermRack.ext (by decide)⟩
  · have h0 := congrArg PermRack.val (congrFun hcomm (.ofVal 0))
    simp only [ω, Function.comp_apply, errataPermRackSwap_val] at h0
    exact absurd h0 (by decide)

end ErrataRackTwist

/-! ### 2. Remark `\label{red-contrex}` on `Quandle.Dihedral 3` (Section 2) -/

section ErrataDihedralThree

/-- In Remark `\label{red-contrex}` (`Accepted_Manuscript.tex`, line 845), the unique *bijective*
reflection of `leftShelfSol (Quandle.Dihedral 3)` is `id`
(`bijReflectionSet_leftShelfSol_dihedral_three`), whereas constant maps such as
`fun _ ↦ .ofZMod 0` are non-identity reflections in
`reflectionSet (leftShelfSol (Quandle.Dihedral 3))`. -/
theorem errataDihedralThree_nonunique_reflection :
    (fun _ : Quandle.Dihedral 3 ↦ (.ofZMod 0 : Quandle.Dihedral 3)) ∈
      reflectionSet (leftShelfSol (Quandle.Dihedral 3)) ∧
    (fun _ : Quandle.Dihedral 3 ↦ (.ofZMod 0 : Quandle.Dihedral 3)) ≠ id ∧
    reflectionSet (leftShelfSol (Quandle.Dihedral 3)) ≠ {id} := by
  have hmem : (fun _ : Quandle.Dihedral 3 ↦ (.ofZMod 0 : Quandle.Dihedral 3)) ∈
      reflectionSet (leftShelfSol (Quandle.Dihedral 3)) :=
    mem_reflectionSet_leftShelfSol_const (Quandle.Dihedral.ofZMod 0)
  have hne : (fun _ : Quandle.Dihedral 3 ↦ (.ofZMod 0 : Quandle.Dihedral 3)) ≠ id := fun h ↦ by
    have h1 := congrArg Quandle.Dihedral.toZMod (congrFun h (.ofZMod 1))
    exact absurd h1 (by decide)
  refine ⟨hmem, hne, fun hset ↦ hne ?_⟩
  exact Set.mem_singleton_iff.mp (hset ▸ hmem)

end ErrataDihedralThree

/-! ### 3 & 6. Right Non-Degenerate and Bijective Converse Counterexamples (Sections 3 & 4) -/

section ErrataRightQuandle

/-- Four-element right quandle carrier on `Fin 4` with $R_0 = R_1 = R_2 = \mathrm{id}$ and
$R_3 = (1\ 2)$. -/
@[ext]
structure ErrataRightQuandle where
  /-- Wraps an element of `Fin 4`. -/
  ofVal ::
  /-- Underlying index in `Fin 4`. -/
  val : Fin 4
  deriving DecidableEq

/-- Right multiplication permutations on `Fin 4` for `ErrataRightQuandle`. -/
def errataRightQuandleOp (y x : Fin 4) : Fin 4 :=
  if x = 3 then Equiv.swap 1 2 y else y

lemma errataRightQuandleOp_def (y x : Fin 4) :
    errataRightQuandleOp y x = if x = 3 then Equiv.swap 1 2 y else y := rfl

/-- Four-element right quandle instance on `ErrataRightQuandle`. -/
instance instRightQuandleErrata : RightQuandle ErrataRightQuandle where
  actR y x := ⟨errataRightQuandleOp y.val x.val⟩
  self_distribR {x y z} := ErrataRightQuandle.ext <| by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩
    change errataRightQuandleOp (errataRightQuandleOp x y) z =
      errataRightQuandleOp (errataRightQuandleOp x z) (errataRightQuandleOp y z)
    revert x y z; decide
  invActR y x := ⟨errataRightQuandleOp y.val x.val⟩
  left_invR x y := ErrataRightQuandle.ext <| by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    change errataRightQuandleOp (errataRightQuandleOp y x) x = y
    revert x y; decide
  right_invR x y := ErrataRightQuandle.ext <| by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    change errataRightQuandleOp (errataRightQuandleOp y x) x = y
    revert x y; decide
  fixR {x} := ErrataRightQuandle.ext <| by
    rcases x with ⟨x⟩
    change errataRightQuandleOp x x = x
    revert x; decide

@[simp, grind =] lemma ErrataRightQuandle.actR_val (y x : ErrataRightQuandle) :
    (y ◁ x).val = errataRightQuandleOp y.val x.val := rfl

/-- Transposition $\kappa = (0\ 3)$ on `ErrataRightQuandle`. -/
def errataRightQuandleSwap : Equiv.Perm ErrataRightQuandle where
  toFun x := ⟨Equiv.swap 0 3 x.val⟩
  invFun x := ⟨Equiv.swap 0 3 x.val⟩
  left_inv x := ErrataRightQuandle.ext (Equiv.swap_apply_self 0 3 x.val)
  right_inv x := ErrataRightQuandle.ext (Equiv.swap_apply_self 0 3 x.val)

lemma errataRightQuandleSwap_def (x : ErrataRightQuandle) :
    errataRightQuandleSwap x = ⟨Equiv.swap 0 3 x.val⟩ := rfl

@[simp, grind =] lemma errataRightQuandleSwap_val (x : ErrataRightQuandle) :
    (errataRightQuandleSwap x).val = Equiv.swap 0 3 x.val := rfl

/-- Counterexample simultaneously disproving the converses (`\leftarrow`) of
`\label{prop:refl-rnd}`, `\label{cor_right-bij}` (parts 1 and 2), `\label{prop:refl-bnsol}`
(part 2), and `\label{rem:maps-lambda-rho-cent-inv}` without the derived `(T)` condition: on the
bijective non-degenerate right-quandle solution `r = rightShelfSol ErrataRightQuandle`, the
permutation `κ = (0 3)` is $\rho$-invariant, $\rho$-centralizing, and $\lambda$-centralizing,
commutes with all right derived multiplications (so lies in both `RMlt` centralizers and its
anti-isomorphic conjugate $\bar{\omega}$ commutes with all $L_x$), yet `¬ IsReflection r κ`. -/
theorem errataPropReflRnd_and_BijNondeg_counterexample :
    let r := rightShelfSol ErrataRightQuandle
    let hnd : IsNondegenerateYBESolution r := isNondegenerateYBESolution_rightShelfSol _
    let hsol : IsRightNondegenerateYBESolution r := isRightNondegenerateYBESolution_rightShelfSol _
    let hbij : Function.Bijective r := bijective_rightShelfSol _
    let κ : Equiv.Perm ErrataRightQuandle := errataRightQuandleSwap
    IsRhoInvariant r κ ∧
      IsRhoCentralizing r κ ∧
      IsLambdaCentralizing r κ ∧
      (∀ x y : ErrataRightQuandle, κ (rightDerivedOp hsol.2 y x) = rightDerivedOp hsol.2 (κ y) x) ∧
      ((RightDerivedRack.equiv hsol hbij).symm ∘ (κ : ErrataRightQuandle → ErrataRightQuandle) ∘
          RightDerivedRack.equiv hsol hbij :
          Function.End (RightDerivedRack hsol hbij)) ∈
        Set.centralizer (Set.range fun g : RightRack.rmltSubgroup (RightDerivedRack hsol hbij) ↦
          RightShelfEquiv.toEndHom (RightDerivedRack hsol hbij) g.1) ∧
      Equiv.permCongr (RightDerivedRack.equiv hsol hbij).symm κ ∈
        Set.centralizer (Set.range fun g : RightRack.rmltSubgroup (RightDerivedRack hsol hbij) ↦
          RightShelfEquiv.toPermHom (RightDerivedRack hsol hbij) g.1) ∧
      (∀ F : ShelfAntiEquiv (LeftDerivedRack (isLeftNondegenerateYBESolution_of_nondeg hnd) hbij)
          (RightDerivedRack (isRightNondegenerateYBESolution_of_nondeg hnd) hbij),
        let ωbar := fun x ↦ (F.toEquiv.symm (RightDerivedRack.ofVal
          (κ (F (LeftDerivedRack.ofVal x)).val))).val
        ∀ x y : ErrataRightQuandle,
          ωbar (leftDerivedOp hnd.2.1 x y) = leftDerivedOp hnd.2.1 x (ωbar y)) ∧
      ¬ IsReflection r κ := by
  intro r hnd hsol hbij κ
  have hcomm_op : ∀ x y : ErrataRightQuandle, κ (y ◁ x) = κ y ◁ x := fun ⟨x⟩ ⟨y⟩ ↦
    ErrataRightQuandle.ext <| by
      change Equiv.swap 0 3 (errataRightQuandleOp y x) =
        errataRightQuandleOp (Equiv.swap 0 3 y) x
      revert x y; decide
  have hcomm : ∀ x y : ErrataRightQuandle,
      κ (rightDerivedOp hsol.2 y x) = rightDerivedOp hsol.2 (κ y) x := fun x y ↦ by
    simpa only [rightDerivedOp_rightShelfSol] using hcomm_op x y
  have hrho : IsRhoInvariant r κ := isRhoInvariant_rightShelfSol κ
  have hrc : IsRhoCentralizing r κ := fun _ _ ↦ rfl
  have hlc : IsLambdaCentralizing r κ := fun x y ↦ (hcomm_op x y).symm
  have hend : ((RightDerivedRack.equiv hsol hbij).symm ∘
      (κ : ErrataRightQuandle → ErrataRightQuandle) ∘ RightDerivedRack.equiv hsol hbij :
        Function.End (RightDerivedRack hsol hbij)) ∈
      Set.centralizer (Set.range fun g : RightRack.rmltSubgroup (RightDerivedRack hsol hbij) ↦
        RightShelfEquiv.toEndHom (RightDerivedRack hsol hbij) g.1) := by
    let fEnd : Function.End (RightDerivedRack hsol hbij) :=
      (RightDerivedRack.equiv hsol hbij).symm ∘ κ ∘ RightDerivedRack.equiv hsol hbij
    change fEnd ∈ _
    rw [RightRack.mem_centralizer_rmlt_end_iff]
    exact fun x ↦ funext fun y ↦ RightDerivedRack.ext (hcomm x.val y.val)
  have hperm : Equiv.permCongr (RightDerivedRack.equiv hsol hbij).symm κ ∈
      Set.centralizer (Set.range fun g : RightRack.rmltSubgroup (RightDerivedRack hsol hbij) ↦
        RightShelfEquiv.toPermHom (RightDerivedRack hsol hbij) g.1) := by
    rw [RightRack.mem_centralizer_rmlt_perm_iff]
    exact fun x ↦ funext fun y ↦ RightDerivedRack.ext (hcomm x.val y.val)
  have hanti : ∀ F : ShelfAntiEquiv
      (LeftDerivedRack (isLeftNondegenerateYBESolution_of_nondeg hnd) hbij)
      (RightDerivedRack (isRightNondegenerateYBESolution_of_nondeg hnd) hbij),
      let ωbar := fun x ↦ (F.toEquiv.symm (RightDerivedRack.ofVal
        (κ (F (LeftDerivedRack.ofVal x)).val))).val
      ∀ x y : ErrataRightQuandle,
        ωbar (leftDerivedOp hnd.2.1 x y) = leftDerivedOp hnd.2.1 x (ωbar y) := fun F ↦
    (comm_rightDerivedOp_iff_comm_antiEquiv_leftDerivedOp hnd hbij F κ).mp hcomm
  have hnrefl : ¬ IsReflection r κ := by
    rw [isReflection_rightShelfSol_iff]
    rintro ⟨_, hT⟩
    have h10 := congrArg ErrataRightQuandle.val (hT ⟨1⟩ ⟨0⟩)
    exact absurd h10 (by decide)
  exact ⟨hrho, hrc, hlc, hcomm, hend, hperm, hanti, hnrefl⟩

end ErrataRightQuandle

/-! ### 3. Composition Corollary after `\label{prop:refl-rnd}` (Section 3) -/

section ErrataComposition

/-- Five-element nilpotent right shelf carrier on `Fin 5`. -/
@[ext]
structure ErrataCompRightShelf where
  /-- Wraps an element of `Fin 5`. -/
  ofVal ::
  /-- Underlying index in `Fin 5`. -/
  val : Fin 5
  deriving DecidableEq

/-- Right shelf binary operation on `Fin 5`: `0, 1, 2` act trivially on the left into `0`, while
`3 ◁ x = 1` and `4 ◁ x = 2` for `x ∈ {1, 2, 3}` (and `0` otherwise). -/
def errataCompOp (y x : Fin 5) : Fin 5 :=
  if y = 3 ∧ (x = 1 ∨ x = 2 ∨ x = 3) then 1
  else if y = 4 ∧ (x = 1 ∨ x = 2 ∨ x = 3) then 2
  else 0

lemma errataCompOp_def (y x : Fin 5) :
    errataCompOp y x =
      if y = 3 ∧ (x = 1 ∨ x = 2 ∨ x = 3) then 1
      else if y = 4 ∧ (x = 1 ∨ x = 2 ∨ x = 3) then 2
      else 0 := rfl

/-- Five-element right shelf instance on `ErrataCompRightShelf`. -/
instance instRightShelfErrataComp : RightShelf ErrataCompRightShelf where
  actR y x := ⟨errataCompOp y.val x.val⟩
  self_distribR {x y z} := ErrataCompRightShelf.ext <| by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩
    change errataCompOp (errataCompOp x y) z =
      errataCompOp (errataCompOp x z) (errataCompOp y z)
    revert x y z; decide

@[simp, grind =] lemma ErrataCompRightShelf.actR_val (y x : ErrataCompRightShelf) :
    (y ◁ x).val = errataCompOp y.val x.val := rfl

/-- First $\rho$-invariant reflection $\kappa = (0, 0, 1, 0, 3)$ on `ErrataCompRightShelf`. -/
def errataCompKappa (x : ErrataCompRightShelf) : ErrataCompRightShelf :=
  ⟨![0, 0, 1, 0, 3] x.val⟩

lemma errataCompKappa_def (x : ErrataCompRightShelf) :
    errataCompKappa x = ⟨![0, 0, 1, 0, 3] x.val⟩ := rfl

/-- Second $\rho$-invariant reflection $\omega = (0, 2, 1, 4, 3)$ on `ErrataCompRightShelf`. -/
def errataCompOmega (x : ErrataCompRightShelf) : ErrataCompRightShelf :=
  ⟨![0, 2, 1, 4, 3] x.val⟩

lemma errataCompOmega_def (x : ErrataCompRightShelf) :
    errataCompOmega x = ⟨![0, 2, 1, 4, 3] x.val⟩ := rfl

/-- Counterexample to the Section 3 composition corollary when $r$ is not bijective: on the
five-element right non-degenerate solution `rightShelfSol ErrataCompRightShelf`, both
`errataCompKappa` and `errataCompOmega` are $\rho$-invariant reflections, yet their composition
`errataCompKappa ∘ errataCompOmega` is not a reflection. -/
theorem errataRightNondegenerate_comp_counterexample :
    let r := rightShelfSol ErrataCompRightShelf
    IsRightNondegenerateYBESolution r ∧
      IsRhoInvariant r errataCompKappa ∧
      IsReflection r errataCompKappa ∧
      IsRhoInvariant r errataCompOmega ∧
      IsReflection r errataCompOmega ∧
      ¬ IsReflection r (errataCompKappa ∘ errataCompOmega) := by
  intro r
  refine ⟨isRightNondegenerateYBESolution_rightShelfSol _,
    isRhoInvariant_rightShelfSol _, ?_,
    isRhoInvariant_rightShelfSol _, ?_, ?_⟩
  · rw [isReflection_rightShelfSol_iff]
    refine ⟨fun ⟨x⟩ ⟨y⟩ ↦ ErrataCompRightShelf.ext ?_, fun ⟨u⟩ ⟨v⟩ ↦ ErrataCompRightShelf.ext ?_⟩
    · change (![0, 0, 1, 0, 3] : Fin 5 → Fin 5) (errataCompOp y x) =
        errataCompOp ((![0, 0, 1, 0, 3] : Fin 5 → Fin 5) y) x
      revert x y; decide
    · change errataCompOp ((![0, 0, 1, 0, 3] : Fin 5 → Fin 5) u)
          ((![0, 0, 1, 0, 3] : Fin 5 → Fin 5) (errataCompOp v u)) =
        errataCompOp ((![0, 0, 1, 0, 3] : Fin 5 → Fin 5) u) (errataCompOp v u)
      revert u v; decide
  · rw [isReflection_rightShelfSol_iff]
    refine ⟨fun ⟨x⟩ ⟨y⟩ ↦ ErrataCompRightShelf.ext ?_, fun ⟨u⟩ ⟨v⟩ ↦ ErrataCompRightShelf.ext ?_⟩
    · change (![0, 2, 1, 4, 3] : Fin 5 → Fin 5) (errataCompOp y x) =
        errataCompOp ((![0, 2, 1, 4, 3] : Fin 5 → Fin 5) y) x
      revert x y; decide
    · change errataCompOp ((![0, 2, 1, 4, 3] : Fin 5 → Fin 5) u)
          ((![0, 2, 1, 4, 3] : Fin 5 → Fin 5) (errataCompOp v u)) =
        errataCompOp ((![0, 2, 1, 4, 3] : Fin 5 → Fin 5) u) (errataCompOp v u)
      revert u v; decide
  · rw [isReflection_rightShelfSol_iff]
    rintro ⟨_, hT⟩
    have h34 := congrArg ErrataCompRightShelf.val (hT ⟨3⟩ ⟨4⟩)
    exact absurd h34 (by decide)

end ErrataComposition

/-! ### 4. Closing Idempotent Remark (Section 3, Second Claim) -/

section ErrataIdempotentRight

/-- Four-element idempotent right non-degenerate map on `Fin 4 × Fin 4` with
$\lambda_0 = \lambda_1 \equiv 0$, $\lambda_2 = \lambda_3 \equiv 3$,
$\rho_0 = \rho_2 = (2\ 3)$, and $\rho_1 = \rho_3 = (0\ 1)$. -/
def errataIdempRightSol (p : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  (if p.1 = 0 ∨ p.1 = 1 then 0 else 3,
   if p.2 = 0 ∨ p.2 = 2 then (![0, 1, 3, 2] : Fin 4 → Fin 4) p.1
   else (![1, 0, 2, 3] : Fin 4 → Fin 4) p.1)

lemma errataIdempRightSol_def (p : Fin 4 × Fin 4) :
    errataIdempRightSol p =
      (if p.1 = 0 ∨ p.1 = 1 then 0 else 3,
       if p.2 = 0 ∨ p.2 = 2 then (![0, 1, 3, 2] : Fin 4 → Fin 4) p.1
       else (![1, 0, 2, 3] : Fin 4 → Fin 4) p.1) := rfl

/-- Non-identity bijective map $\kappa = (1\ 2)$ on `Fin 4`. -/
def errataIdempKappa : Fin 4 → Fin 4 := ![0, 2, 1, 3]

lemma errataIdempKappa_def : errataIdempKappa = ![0, 2, 1, 3] := rfl

/-- Counterexample to the second claim of the Section 3 closing remark: `errataIdempRightSol` is an
idempotent right non-degenerate Yang--Baxter solution on `Fin 4`, and `errataIdempKappa = (1 2)` is
a non-identity bijective $\lambda$-centralizing reflection for it. -/
theorem errataIdempotentRightNondegenerate_counterexample :
    IsIdempotentYBESolution errataIdempRightSol ∧
      IsRightNondegenerate errataIdempRightSol ∧
      Function.Bijective errataIdempKappa ∧
      IsLambdaCentralizing errataIdempRightSol errataIdempKappa ∧
      IsReflection errataIdempRightSol errataIdempKappa ∧
      errataIdempKappa ≠ id := by
  refine ⟨⟨(isYBESolution_iff_forall _).mpr (by decide), fun p ↦ by revert p; decide⟩,
    fun y ↦ ?_, ?_,
    (isLambdaCentralizing_iff _ _).mpr (by decide),
    (isReflection_iff_forall _ _).mpr (by decide),
    by decide⟩
  · rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨by revert y; decide, rfl⟩
  · rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨by decide, rfl⟩

end ErrataIdempotentRight

/-! ### 6. Eight-Element `GAP` Example Recovery Formula (Section 4) -/

section ErrataEx8

/-- In the Section 4 eight-element example, $\varphi \circ \kappa_4 \circ \varphi$ equals
$\kappa' = 12665522$ (`ex8KappaPrime`) rather than $\kappa_4 = 12556611$ (`ex8Kappa4`). -/
theorem errataEx8Phi_kappa4_ne :
    ex8Phi ∘ ex8Kappa4 ∘ ex8Phi = ex8KappaPrime ∧
      ex8Phi ∘ ex8Kappa4 ∘ ex8Phi ≠ ex8Kappa4 :=
  ⟨by decide, by decide⟩

end ErrataEx8

/-! ### 8. Matched Product First-Component Formula in `\label{lemma2}`(2) (Section 5.1) -/

section ErrataMatchedProductLemma2

/-- In Lemma `\label{lemma2}` item 2 (`Accepted_Manuscript.tex`, line 1364; repeated at lines 1457
and 1495), the printed first-component expression
$\alpha_{\overline{\mathcal{U}''}}^{-1} \kappa \rho_{\kappa \alpha_{\bar{u}}(b)} \lambda_a
\alpha_{\bar{u}}(b)$ omits the inner right translation $\rho_{\alpha_{\bar{u}}(b)}(a)$ in the
subscript of $\rho$: on `S = Quandle.Dihedral 3` (`rS = leftShelfSol S`) and `T = Bool`
(`rT = Prod.swap`) with trivial actions $\alpha \equiv 1$, $\beta \equiv 1$ and $\kappa = \omega =
\mathrm{id}$, evaluating at $a = 0$, $b = 1$, $u = \mathrm{false}$, $v = \mathrm{true}$ gives
first component `0` on the LHS versus `1` on the printed RHS. -/
theorem errataMatchedProductLemma2_printed_fst_counterexample :
    let S := Quandle.Dihedral 3
    let T := Bool
    let rS : S × S → S × S := leftShelfSol S
    let rT : T × T → T × T := Prod.swap
    let α : T → Equiv.Perm S := fun _ ↦ 1
    let β : S → Equiv.Perm T := fun _ ↦ 1
    let κ : S → S := id
    let ω : T → T := id
    let a : S := .ofZMod 0
    let b : S := .ofZMod 1
    let u : T := false
    let v : T := true
    let uBar := (β a).symm u
    let aBar := (α u).symm a
    let A := α u (ybeLeft rS aBar b)
    let U := β a (ybeLeft rT uBar v)
    let A'' := α U (ybeLeft rS ((α U).symm A) (κ ((α ((β A).symm U)).symm
      (ybeRight rS (α uBar b) a))))
    let U'' := β A (ybeLeft rT ((β A).symm U) (ω ((β ((α U).symm A)).symm
      (ybeRight rT (β aBar v) u))))
    IsYBESolution rS ∧
      IsYBESolution rT ∧
      IsMatchedProduct rS rT α β ∧
      (∀ t : T, α t ∘ κ = κ ∘ α t) ∧
      (∀ s : S, β s ∘ ω = ω ∘ β s) ∧
      (Prod.map κ ω (reflQ (matchedProductSol rS rT α β) (Prod.map κ ω) (a, u) (b, v))).1 ≠
        (α ((β A'').symm U'')).symm
          (κ (ybeRight rS (κ (α uBar b)) (ybeLeft rS a (α uBar b)))) := by
  intro S T rS rT α β κ ω a b u v uBar aBar A U A'' U''
  refine ⟨(isLeftNondegenerateYBESolution_leftShelfSol S).1, isYBESolution_swap,
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
      fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩,
    fun _ ↦ rfl, fun _ ↦ rfl, fun h ↦ ?_⟩
  have hz := congrArg Quandle.Dihedral.toZMod h
  exact absurd hz (by decide)

end ErrataMatchedProductLemma2

/-! ### 9. Strong Semilattice Reflection Theorem and Corollary (Section 5.2) -/

section ErrataStrongSemilattice

/-- Two-element meet-semilattice carrier `⟨false⟩ ≤ ⟨true⟩` for Section 5.2 counterexamples. -/
@[ext]
structure ErrataTwoChain where
  /-- Wraps a `Bool` level (`false` below `true`). -/
  ofVal ::
  /-- Underlying `Bool` level. -/
  val : Bool
  deriving DecidableEq

/-- Meet-semilattice instance on `ErrataTwoChain` given by boolean conjunction
(`⟨false⟩ ≤ ⟨true⟩`). -/
instance instSemilatticeInfErrataTwoChain : SemilatticeInf ErrataTwoChain :=
  @SemilatticeInf.mk' ErrataTwoChain ⟨fun a b ↦ ⟨a.val && b.val⟩⟩
    (fun a b ↦ ErrataTwoChain.ext (Bool.and_comm a.val b.val))
    (fun a b c ↦ ErrataTwoChain.ext (Bool.and_assoc a.val b.val c.val))
    (fun a ↦ ErrataTwoChain.ext (Bool.and_self a.val))

/-- Under the literal printed quantifier $\alpha \geq \beta$ in `\eqref{cond_strong}`, we have
$\alpha \wedge \beta = \beta$ so $\varphi_{\beta, \alpha\beta} = \mathrm{id}$ commutes with every
$\kappa_\beta$ trivially; consequently both the backward direction of the Section 5.2 Theorem and
part 1 of the Section 5.2 Corollary fail on `ErrataTwoChain` with twist solutions `Prod.swap`,
$\varphi = \mathrm{id}$, $\kappa_{\langle\mathrm{true}\rangle} = \mathrm{id}$, and
$\kappa_{\langle\mathrm{false}\rangle} = \mathrm{not}$. -/
theorem errataStrongSemilattice_printed_ge_counterexample :
    let X : ErrataTwoChain → Type := fun _ ↦ Bool
    let r : ∀ α : ErrataTwoChain, X α × X α → X α × X α := fun _ ↦ Prod.swap
    let φ : ∀ {α β : ErrataTwoChain}, β ≤ α → X α → X β := fun _ x ↦ x
    let κ : ∀ α : ErrataTwoChain, X α → X α := fun α ↦ if α.val then id else not
    IsStrongSemilattice ErrataTwoChain X r φ ∧
      (∀ α : ErrataTwoChain, IsYBESolution (r α)) ∧
      (∀ α : ErrataTwoChain, IsReflection (r α) (κ α)) ∧
      (∀ α : ErrataTwoChain, IsLambdaCentralizing (r α) (κ α)) ∧
      (∀ (α β : ErrataTwoChain) (_ : β ≤ α) (x : X β),
        φ (inf_le_right : α ⊓ β ≤ β) (κ β x) =
          κ (α ⊓ β) (φ (inf_le_right : α ⊓ β ≤ β) x)) ∧
      ¬ IsReflection (strongSemilatticeSol r φ) (Sigma.map id κ) ∧
      ¬ IsLambdaCentralizing (strongSemilatticeSol r φ) (Sigma.map id κ) := by
  intro X r φ κ
  have hs : IsStrongSemilattice ErrataTwoChain X r φ :=
    ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hr : ∀ α : ErrataTwoChain, IsYBESolution (r α) := fun _ ↦ isYBESolution_swap
  have hκ : ∀ α : ErrataTwoChain, IsReflection (r α) (κ α) := fun α ↦ by
    rw [isReflection_iff_forall]; intro _ _; rfl
  have hlam : ∀ α : ErrataTwoChain, IsLambdaCentralizing (r α) (κ α) := fun _ _ _ ↦ rfl
  have hprinted : ∀ (α β : ErrataTwoChain) (_ : β ≤ α) (x : X β),
      φ (inf_le_right : α ⊓ β ≤ β) (κ β x) =
        κ (α ⊓ β) (φ (inf_le_right : α ⊓ β ≤ β) x) := by
    rintro ⟨a⟩ ⟨b⟩ h x
    cases a <;> cases b
    · rfl
    · have hval : (true && false) = true := congrArg ErrataTwoChain.val h
      exact False.elim (Bool.noConfusion hval)
    · rfl
    · rfl
  have hnrefl : ¬ IsReflection (strongSemilatticeSol r φ) (Sigma.map id κ) := fun hrefl ↦ by
    have hft := (isReflection_iff_forall _ _).mp hrefl ⟨⟨false⟩, false⟩ ⟨⟨true⟩, false⟩
    have h2 := congrArg (fun p ↦ p.2.2) hft
    exact Bool.noConfusion h2
  have hnlam : ¬ IsLambdaCentralizing (strongSemilatticeSol r φ) (Sigma.map id κ) := fun hlc ↦ by
    have hft := hlc ⟨⟨false⟩, false⟩ ⟨⟨true⟩, false⟩
    have h2 := congrArg (fun p ↦ match p with | ⟨⟨false⟩, b⟩ => b | ⟨⟨true⟩, _⟩ => false) hft
    exact Bool.noConfusion h2
  exact ⟨hs, hr, hκ, hlam, hprinted, hnrefl, hnlam⟩

/-- Under the literal printed quantifier $\alpha \geq \beta$ in `\eqref{cond_strong}`, part 2 of
the Section 5.2 Corollary (`IsRhoInvariant` preservation) also fails: on `ErrataTwoChain` with
uniform fiber `ErrataRightQuandle`, `r ⟨true⟩ = Prod.swap`,
`r ⟨false⟩ = flipSol (rightShelfSol ErrataRightQuandle)`, transition map projecting `{0, 1, 2}` to
`0` and fixing `3`, `κ ⟨true⟩ = errataRightQuandleSwap`, and `κ ⟨false⟩ = id`, every component map
is a $\rho$-invariant reflection satisfying printed `\eqref{cond_strong}`, yet `Sigma.map id κ` is
not $\rho$-invariant. -/
theorem errataStrongSemilattice_printed_ge_not_rhoInvariant_counterexample :
    let X : ErrataTwoChain → Type := fun _ ↦ ErrataRightQuandle
    let r : ∀ α : ErrataTwoChain, X α × X α → X α × X α := fun α ↦
      if α.val then Prod.swap else flipSol (rightShelfSol ErrataRightQuandle)
    let φ : ∀ {α β : ErrataTwoChain}, β ≤ α → X α → X β := fun {α β} _ x ↦
      if α.val == β.val then x else if x.val = 3 then ⟨3⟩ else ⟨0⟩
    let κ : ∀ α : ErrataTwoChain, X α → X α := fun α ↦
      if α.val then errataRightQuandleSwap else id
    IsStrongSemilattice ErrataTwoChain X r φ ∧
      (∀ α : ErrataTwoChain, IsYBESolution (r α)) ∧
      (∀ α : ErrataTwoChain, IsReflection (r α) (κ α)) ∧
      (∀ α : ErrataTwoChain, IsRhoInvariant (r α) (κ α)) ∧
      (∀ (α β : ErrataTwoChain) (_ : β ≤ α) (x : X β),
        φ (inf_le_right : α ⊓ β ≤ β) (κ β x) =
          κ (α ⊓ β) (φ (inf_le_right : α ⊓ β ≤ β) x)) ∧
      ¬ IsRhoInvariant (strongSemilatticeSol r φ) (Sigma.map id κ) := by
  intro X r φ κ
  have hs : IsStrongSemilattice ErrataTwoChain X r φ := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a⟩ x; cases a <;> rfl
    · rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ h1 h2 ⟨x⟩
      cases a <;> cases b <;> cases c
      · rfl
      · exact False.elim (Bool.noConfusion (congrArg ErrataTwoChain.val h1))
      · exact False.elim (Bool.noConfusion (congrArg ErrataTwoChain.val h2))
      · exact False.elim (Bool.noConfusion (congrArg ErrataTwoChain.val h2))
      · rfl
      · exact False.elim (Bool.noConfusion (congrArg ErrataTwoChain.val h1))
      · rfl
      · rfl
    · rintro ⟨a⟩ ⟨b⟩ h ⟨⟨x⟩, ⟨y⟩⟩
      cases a <;> cases b
      · rfl
      · exact False.elim (Bool.noConfusion (congrArg ErrataTwoChain.val h))
      · exact Prod.ext
          (ErrataRightQuandle.ext (by dsimp only [X, r, φ]; clear h X r φ κ; revert x y; decide))
          (ErrataRightQuandle.ext (by dsimp only [X, r, φ]; clear h X r φ κ; revert x y; decide))
      · rfl
  have hr : ∀ α : ErrataTwoChain, IsYBESolution (r α) := by
    rintro ⟨a⟩
    cases a
    · exact (isYBESolution_flipSol_iff _).mpr (isRightNondegenerateYBESolution_rightShelfSol _).1
    · exact isYBESolution_swap
  have hκ : ∀ α : ErrataTwoChain, IsReflection (r α) (κ α) := by
    rintro ⟨a⟩
    cases a
    · exact isReflection_id _
    · rw [isReflection_iff_forall]; intro _ _; rfl
  have hrho : ∀ α : ErrataTwoChain, IsRhoInvariant (r α) (κ α) := by
    rintro ⟨a⟩ y x
    cases a <;> rfl
  have hprinted : ∀ (α β : ErrataTwoChain) (_ : β ≤ α) (x : X β),
      φ (inf_le_right : α ⊓ β ≤ β) (κ β x) =
        κ (α ⊓ β) (φ (inf_le_right : α ⊓ β ≤ β) x) := by
    rintro ⟨a⟩ ⟨b⟩ h x
    cases a <;> cases b
    · rfl
    · exact False.elim (Bool.noConfusion (congrArg ErrataTwoChain.val h))
    · rfl
    · rfl
  have hnrho : ¬ IsRhoInvariant (strongSemilatticeSol r φ) (Sigma.map id κ) := fun hri ↦ by
    have hft := hri ⟨⟨true⟩, ⟨0⟩⟩ ⟨⟨false⟩, ⟨1⟩⟩
    have hval := congrArg
      (fun p : Σ α : ErrataTwoChain, X α ↦ p.2.val) hft
    exact absurd hval (by decide)
  exact ⟨hs, hr, hκ, hrho, hprinted, hnrho⟩

/-- Even with the repaired quantifier $\alpha \leq \beta$ on `(S)`
(`φ_{β, α} ∘ κ_β = κ_α ∘ φ_{β, α}`), the forward (`\to`) implication fails: on `ErrataTwoChain`
with `r α = constSol false`, `φ = id`, `κ ⟨true⟩ = fun _ ↦ false`, and `κ ⟨false⟩ = id`,
`Sigma.map id κ` is a reflection of `strongSemilatticeSol r φ` while `(S)` fails for
`⟨false⟩ ≤ ⟨true⟩` at `x = true`. -/
theorem errataStrongSemilattice_forward_counterexample :
    let X : ErrataTwoChain → Type := fun _ ↦ Bool
    let r : ∀ α : ErrataTwoChain, X α × X α → X α × X α := fun _ ↦ constSol false
    let φ : ∀ {α β : ErrataTwoChain}, β ≤ α → X α → X β := fun _ x ↦ x
    let κ : ∀ α : ErrataTwoChain, X α → X α := fun α ↦ if α.val then (fun _ ↦ false) else id
    IsStrongSemilattice ErrataTwoChain X r φ ∧
      (∀ α : ErrataTwoChain, IsYBESolution (r α)) ∧
      (∀ α : ErrataTwoChain, IsReflection (r α) (κ α)) ∧
      IsReflection (strongSemilatticeSol r φ) (Sigma.map id κ) ∧
      ¬ (∀ {α β : ErrataTwoChain} (h : α ≤ β) (x : X β), φ h (κ β x) = κ α (φ h x)) := by
  intro X r φ κ
  have hs : IsStrongSemilattice ErrataTwoChain X r φ :=
    ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hr : ∀ α : ErrataTwoChain, IsYBESolution (r α) :=
    fun _ ↦ (isIdempotentYBESolution_constSol false).1
  have hκ : ∀ α : ErrataTwoChain, IsReflection (r α) (κ α) := fun ⟨a⟩ ↦ by
    cases a <;> exact (isReflection_constSol_iff false _).mpr rfl
  have hrefl : IsReflection (strongSemilatticeSol r φ) (Sigma.map id κ) := by
    rw [isReflection_iff_forall]
    rintro ⟨⟨a⟩, x⟩ ⟨⟨b⟩, y⟩
    cases a <;> cases b <;> rfl
  have hnS : ¬ (∀ {α β : ErrataTwoChain} (h : α ≤ β) (x : X β), φ h (κ β x) = κ α (φ h x)) :=
    fun hS ↦ by
      have hle : (⟨false⟩ : ErrataTwoChain) ≤ ⟨true⟩ := ErrataTwoChain.ext rfl
      exact Bool.noConfusion (hS hle true)
  exact ⟨hs, hr, hκ, hrefl, hnS⟩

end ErrataStrongSemilattice

/-! ### 10. Twisted Union Examples `\label{ex_twi}` and Closing Example 1 (Section 5.3) -/

section ErrataTwistedUnion

/-- Constant shelf endomorphism `x ↦ .ofVal false` on `PermRack Bool 1`. -/
def errataPermRackConstFalse : PermRack Bool 1 →◃ PermRack Bool 1 where
  toFun _ := .ofVal false
  map_act' := rfl

lemma errataPermRackConstFalse_def (x : PermRack Bool 1) :
    errataPermRackConstFalse x = .ofVal false := rfl

@[simp, grind =] lemma errataPermRackConstFalse_apply (x : PermRack Bool 1) :
    errataPermRackConstFalse x = .ofVal false := rfl

/-- Counterexample for `\label{ex_twi}` when $\kappa$ is only in
$C_{\mathrm{End}(R, \triangleright)}(\mathrm{LMlt}(R))$ rather than
$C_{\mathrm{Aut}(R, \triangleright)}(\mathrm{LMlt}(R))$: for `R = PermRack Bool 1`,
`S = RightCyclicRack 2`, `κ = const false`, and `y = 0`, the twisted union is a YBE solution, but
is neither bijective, left non-degenerate, nor right non-degenerate. -/
theorem errataExTwi_not_bijective_or_nondegenerate :
    let R := PermRack Bool 1
    let S := RightCyclicRack 2
    let κ : R →◃ R := errataPermRackConstFalse
    let y : S := .ofZMod 0
    let r := twistedUnionSol (leftShelfSol R) (rightShelfSol S) κ κ (rightMul y) (rightMul y)
    κ ∈ Set.centralizer (Set.range fun g : Rack.innerAutSubgroup R ↦ g.1.toShelfHom) ∧
      IsReflection (rightShelfSol S) (rightMul y) ∧
      IsYBESolution r ∧
      ¬ Function.Bijective r ∧
      ¬ IsLeftNondegenerate r ∧
      ¬ IsRightNondegenerate r := by
  intro R S κ y r
  have hcent : κ ∈ Set.centralizer (Set.range fun g : Rack.innerAutSubgroup R ↦ g.1.toShelfHom) :=
    by
      rw [mem_centralizer_lmlt_end_iff]
      intro _
      ext _
      rfl
  have hy : IsReflection (rightShelfSol S) (rightMul y) :=
    rightMul_mem_reflectionSet_rightCyclicRack 2 y
  have hybe : IsYBESolution r :=
    isYBESolution_twistedUnionSol_leftShelfSol_rightShelfSol κ hcent y hy
  have hpair : r (Sum.inl (.ofVal false), Sum.inr y) = r (Sum.inl (.ofVal true), Sum.inr y) := rfl
  have hnbij : ¬ Function.Bijective r := fun hb ↦ by
    have hinj := hb.1 hpair
    have hval := congrArg (fun p ↦ match p.1 with | Sum.inl x => x.val | Sum.inr _ => false) hinj
    exact Bool.noConfusion hval
  have hnlnd : ¬ IsLeftNondegenerate r := fun hl ↦ by
    have hinj : ybeLeft r (Sum.inr y) (Sum.inl (.ofVal false)) =
        ybeLeft r (Sum.inr y) (Sum.inl (.ofVal true)) := rfl
    have heq := (hl (Sum.inr y)).1 hinj
    have hval := congrArg (fun s ↦ match s with | Sum.inl x => x.val | Sum.inr _ => false) heq
    exact Bool.noConfusion hval
  have hnrnd : ¬ IsRightNondegenerate r := fun hrnd ↦ by
    have hinj : ybeRight r (Sum.inr y) (Sum.inl (.ofVal false)) =
        ybeRight r (Sum.inr y) (Sum.inl (.ofVal true)) := rfl
    have heq := (hrnd (Sum.inr y)).1 hinj
    have hval := congrArg (fun s ↦ match s with | Sum.inl x => x.val | Sum.inr _ => false) heq
    exact Bool.noConfusion hval
  exact ⟨hcent, hy, hybe, hnbij, hnlnd, hnrnd⟩

/-- Three-cycle `(0 1 2)` as a `SolEquiv` of `Prod.swap` on `Fin 3`. -/
def errataSwapThreeCycle : SolEquiv (@Prod.swap (Fin 3) (Fin 3)) (@Prod.swap (Fin 3) (Fin 3)) where
  toEquiv := ⟨![1, 2, 0], ![2, 0, 1], fun x ↦ by revert x; decide, fun x ↦ by revert x; decide⟩
  map_sol _ _ := rfl

/-- Counterexample for the first closing example after `\label{teo_twi}` when the self-equivalences
$\alpha = f$ and $\beta = g$ are not involutive:
1. Even when the twisted union is a YBE solution (taking $u = v = \mathrm{swap}$ on `Fin 3`,
   $\varphi = \mathrm{id}$, and $\alpha = \beta = (0\ 1\ 2)$), $\kappa \equiv 0 \in
   \mathcal{K}(X, u)$ yields $\omega = \kappa \oplus \kappa_\varphi \notin \mathcal{K}(Z, r)$
   because $\kappa$ does not commute with $\alpha^2 = (0\ 2\ 1)$.
2. For `u' = leftShelfSol (Quandle.Dihedral 3)` and non-involutive self-equivalence
   `x ↦ x + 1` (`dihedralShiftAut 3`), the twisted union itself fails `IsTwistedUnionCompat` and
   `IsYBESolution`. -/
theorem errataTwistedUnion_solEquiv_noninvolutive_counterexample :
    (let u : Fin 3 × Fin 3 → Fin 3 × Fin 3 := Prod.swap
     let φ : SolEquiv u u := SolEquiv.refl u
     let e : SolEquiv u u := errataSwapThreeCycle
     let κ : Fin 3 → Fin 3 := fun _ ↦ 0
     IsYBESolution u ∧
       IsTwistedUnionCompat u u e e e e ∧
       IsYBESolution (twistedUnionSol u u e e e e) ∧
       IsReflection u κ ∧
       ¬ IsReflection (twistedUnionSol u u e e e e)
           (Sum.map κ (fun y ↦ φ (κ (SolEquiv.symm φ y))))) ∧
    (let u' := leftShelfSol (Quandle.Dihedral 3)
     let e' : SolEquiv u' u' :=
       (solAutLeftShelfSolMulEquiv (Quandle.Dihedral 3)).symm (dihedralShiftAut 3)
     ¬ IsTwistedUnionCompat u' u' e' e' e' e' ∧
       ¬ IsYBESolution (twistedUnionSol u' u' e' e' e' e')) := by
  refine ⟨?_, ?_⟩
  · intro u φ e κ
    have hcomp : IsTwistedUnionCompat u u e e e e := by
      rw [isTwistedUnionCompat_iff]
      refine ⟨rfl, rfl, funext fun p ↦ by revert p; decide, funext fun p ↦ by revert p; decide,
        funext fun p ↦ by revert p; decide, funext fun p ↦ by revert p; decide,
        fun a ↦ funext fun z ↦ by revert a z; decide,
        fun b ↦ funext fun z ↦ by revert b z; decide,
        fun a ↦ funext fun z ↦ by revert a z; decide,
        fun b ↦ funext fun z ↦ by revert b z; decide⟩
    have hybe : IsYBESolution (twistedUnionSol u u e e e e) :=
      isYBESolution_twistedUnionSol isYBESolution_swap isYBESolution_swap hcomp
    have hκ : IsReflection u κ := (isReflection_iff_forall u κ).mpr fun _ _ ↦ rfl
    have hnrefl : ¬ IsReflection (twistedUnionSol u u e e e e)
        (Sum.map κ (fun y ↦ φ (κ (SolEquiv.symm φ y)))) := fun hrefl ↦ by
      have hcomm := ((isReflection_twistedUnionSol_iff (X := Fin 3) (Y := Fin 3) rfl κ
        (fun y ↦ φ (κ (SolEquiv.symm φ y)))).mp hrefl).2.2.1
      have h0 := congrFun hcomm 0
      exact absurd h0 (by decide)
    exact ⟨isYBESolution_swap, hcomp, hybe, hκ, hnrefl⟩
  · intro u' e'
    have hu' : IsYBESolution u' := (isLeftNondegenerateYBESolution_leftShelfSol _).1
    have hncomp : ¬ IsTwistedUnionCompat u' u' e' e' e' e' := fun hc ↦ by
      have hv3 := congrFun
        (((isTwistedUnionCompat_iff _ _ _ _ _ _).mp hc).2.2.2.2.2.2.2.2.1 (.ofZMod 0)) (.ofZMod 0)
      have hz := congrArg Quandle.Dihedral.toZMod hv3
      exact absurd hz (by decide)
    have hnybe : ¬ IsYBESolution (twistedUnionSol u' u' e' e' e' e') := fun hybe ↦
      hncomp ((isYBESolution_twistedUnionSol_iff hu' hu' e' e' e' e').mp hybe)
    exact ⟨hncomp, hnybe⟩

end ErrataTwistedUnion

end Papers.arxiv_2405_19105
