module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Levin, Alexander Zuevsky, "The
   hierarchies of identities and closed products for multiple complexes", arXiv:2405.16271,
   https://arxiv.org/abs/2405.16271. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_16271/README.md.
-/

public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Papers.arxiv_2405_16271.Defs
public import TauCeti.Algebra.Lie.Derivation.Quotient
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Differential Conditions, Word Normalization, and Differential Ideals

This module formalizes differential and orthogonality conditions (`\eqref{groby}`, `\eqref{mordo}`),
commutation-relation normalization of iterated differential words (`\eqref{roda}`),
differential-closed homogeneous two-sided ideals, and descended derivations via
`TauCeti.derivationQuotientHom` from Levin and Zuevsky, *The hierarchies of identities and closed
products for multiple complexes* (`arXiv:2405.16271`, Section 6, lines 3497–3740).

## Main declarations

* `Papers.arxiv_2405_16271.DiffCondition` and its API (`lhs`, `rhs`, `rel`, `Holds`,
  `IsOrthogonality`, `IsCoherent`, `map`, `rel_mem_grade`, `isHomogeneousElem_rel`).
* `Papers.arxiv_2405_16271.DiffWord.orderIn`, `evalDiffWord_normalize_of_satisfiesCommRel`,
  `evalDiffWord_normalize_vert_horiz`, `evalDiffWord_eq_zero_of_hasMaxDiffOrder`.
* `Papers.arxiv_2405_16271.diffClosure`, `diffTwoSidedIdeal`, `map_mem_diffTwoSidedIdeal`,
  `diffTwoSidedIdeal_le_iff`, `isHomogeneous_asIdeal_twoSidedIdeal_span`,
  `isHomogeneous_asIdeal_diffTwoSidedIdeal`.
* `Papers.arxiv_2405_16271.derivQuotient`, `quotientDiff`, `isHomogeneousDiff_quotientDiff`,
  `multiProd_mem_ideal_of_homogeneous`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_16271

open scoped BigOperators DirectSum
open TauCeti (derivationLieAlgebra)

/-! ### Differential and orthogonality conditions -/

section DiffCondition

/-- A differential condition `\eqref{groby}` over an associative `R`-algebra `A`, representing
`\mathcal{D}_{\bm{J}_s} \gamma_s = \cdot_l (\mathcal{D}_{\bm{J}_{s, 1}} \phi_{s, 1}, …,
\mathcal{D}_{\bm{J}_{s, l}} \phi_{s, l})`. -/
structure DiffCondition (R A : Type*) [CommRing R] [Ring A] [Algebra R A] where
  /-- Iterated differential word `\bm{J}_s` acting on the left-hand side. -/
  lhsWord : DiffWord
  /-- Algebra element `\gamma_s` on the left-hand side. -/
  lhsElem : A
  /-- Arity `l` of the right-hand multiple product. -/
  arity : ℕ
  /-- Right-hand factors `(J_{s, i}, φ_{s, i})` indexed by `Fin arity`. -/
  rhsFactors : Fin arity → DiffWord × A

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- Evaluation of the left-hand side `\mathcal{D}_{\bm{J}_s} \gamma_s`. -/
def DiffCondition.lhs (c : DiffCondition R A) (d : DiffDir → derivationLieAlgebra R A) : A :=
  evalDiffWord d c.lhsWord c.lhsElem

/-- Defining equation of `DiffCondition.lhs`. -/
theorem DiffCondition.lhs_def (c : DiffCondition R A) (d : DiffDir → derivationLieAlgebra R A) :
    c.lhs d = evalDiffWord d c.lhsWord c.lhsElem := (rfl)

/-- Evaluation of the right-hand multiple product of a differential condition. -/
noncomputable def DiffCondition.rhs (c : DiffCondition R A)
    (d : DiffDir → derivationLieAlgebra R A) : A :=
  multiProd R c.arity fun i ↦ evalDiffWord d (c.rhsFactors i).1 (c.rhsFactors i).2

/-- Defining equation of `DiffCondition.rhs`. -/
theorem DiffCondition.rhs_def (c : DiffCondition R A) (d : DiffDir → derivationLieAlgebra R A) :
    c.rhs d = multiProd R c.arity fun i ↦ evalDiffWord d (c.rhsFactors i).1 (c.rhsFactors i).2 :=
  (rfl)

/-- The defining relation element `c.lhs d - c.rhs d` whose vanishing expresses `c.Holds d`. -/
noncomputable def DiffCondition.rel (c : DiffCondition R A)
    (d : DiffDir → derivationLieAlgebra R A) : A :=
  c.lhs d - c.rhs d

/-- Defining equation of `DiffCondition.rel`. -/
theorem DiffCondition.rel_def (c : DiffCondition R A) (d : DiffDir → derivationLieAlgebra R A) :
    c.rel d = c.lhs d - c.rhs d := (rfl)

/-- Predicate stating that the differential condition `c` holds for `d`. -/
def DiffCondition.Holds (c : DiffCondition R A) (d : DiffDir → derivationLieAlgebra R A) : Prop :=
  c.lhs d = c.rhs d

/-- Characterization of `DiffCondition.Holds`. -/
theorem DiffCondition.holds_iff (c : DiffCondition R A) (d : DiffDir → derivationLieAlgebra R A) :
    c.Holds d ↔ c.lhs d = c.rhs d := Iff.rfl

/-- Predicate stating that `c` satisfies the orthogonality condition obtained by setting
`\mathcal{D}_{\bm{J}_s} \gamma_s = 0` in `\eqref{mordo}`: both sides vanish
(`c.lhs d = 0 ∧ c.rhs d = 0`). -/
def DiffCondition.IsOrthogonality (c : DiffCondition R A)
    (d : DiffDir → derivationLieAlgebra R A) : Prop :=
  c.lhs d = 0 ∧ c.rhs d = 0

/-- Characterization of `DiffCondition.IsOrthogonality`. -/
theorem DiffCondition.isOrthogonality_iff (c : DiffCondition R A)
    (d : DiffDir → derivationLieAlgebra R A) :
    c.IsOrthogonality d ↔ c.lhs d = 0 ∧ c.rhs d = 0 := Iff.rfl

/-- An orthogonality condition implies the corresponding differential condition `c.Holds d`. -/
theorem DiffCondition.IsOrthogonality.holds {c : DiffCondition R A}
    {d : DiffDir → derivationLieAlgebra R A} (hc : c.IsOrthogonality d) : c.Holds d := by
  rw [DiffCondition.holds_iff, hc.1, hc.2]

/-- Multi-grading coherence of a differential condition: the left-hand element and right-hand
factors are homogeneous and the shifted left-hand degree equals the sum of shifted right-hand
degrees. -/
def DiffCondition.IsCoherent {ι : Type*} [AddCommGroup ι] (c : DiffCondition R A)
    (𝒜 : ι → Submodule R A) (shift : DiffDir → ι) (degLhs : ι) (degRhs : Fin c.arity → ι) :
    Prop :=
  c.lhsElem ∈ 𝒜 degLhs ∧
    (∀ i, (c.rhsFactors i).2 ∈ 𝒜 (degRhs i)) ∧
    degLhs + (c.lhsWord.map fun ar ↦ ar.2 • shift ar.1).sum =
      ∑ i, (degRhs i + ((c.rhsFactors i).1.map fun ar ↦ ar.2 • shift ar.1).sum)

/-- Characterization of `DiffCondition.IsCoherent`. -/
theorem DiffCondition.isCoherent_iff {ι : Type*} [AddCommGroup ι] (c : DiffCondition R A)
    (𝒜 : ι → Submodule R A) (shift : DiffDir → ι) (degLhs : ι) (degRhs : Fin c.arity → ι) :
    c.IsCoherent 𝒜 shift degLhs degRhs ↔
      c.lhsElem ∈ 𝒜 degLhs ∧
        (∀ i, (c.rhsFactors i).2 ∈ 𝒜 (degRhs i)) ∧
        degLhs + (c.lhsWord.map fun ar ↦ ar.2 • shift ar.1).sum =
          ∑ i, (degRhs i + ((c.rhsFactors i).1.map fun ar ↦ ar.2 • shift ar.1).sum) := Iff.rfl

/-- Transport of a differential condition along an `R`-algebra homomorphism. -/
@[expose]
def DiffCondition.map (f : A →ₐ[R] B) (c : DiffCondition R A) : DiffCondition R B where
  lhsWord := c.lhsWord
  lhsElem := f c.lhsElem
  arity := c.arity
  rhsFactors i := ((c.rhsFactors i).1, f (c.rhsFactors i).2)

@[simp] theorem DiffCondition.map_lhsWord (f : A →ₐ[R] B) (c : DiffCondition R A) :
    (c.map f).lhsWord = c.lhsWord := (rfl)

@[simp] theorem DiffCondition.map_lhsElem (f : A →ₐ[R] B) (c : DiffCondition R A) :
    (c.map f).lhsElem = f c.lhsElem := (rfl)

@[simp] theorem DiffCondition.map_arity (f : A →ₐ[R] B) (c : DiffCondition R A) :
    (c.map f).arity = c.arity := (rfl)

@[simp] theorem DiffCondition.map_rhsFactors (f : A →ₐ[R] B) (c : DiffCondition R A)
    (i : Fin c.arity) : (c.map f).rhsFactors i = ((c.rhsFactors i).1, f (c.rhsFactors i).2) :=
  (rfl)

@[simp] theorem DiffCondition.rel_eq_zero_iff (c : DiffCondition R A)
    (d : DiffDir → derivationLieAlgebra R A) : c.rel d = 0 ↔ c.Holds d := sub_eq_zero

/-- The relation element of a coherent differential condition is homogeneous of the common shifted
degree. -/
theorem DiffCondition.rel_mem_grade {ι : Type*} [AddCommGroup ι] {𝒜 : ι → Submodule R A}
    [SetLike.GradedMonoid 𝒜] {d : DiffDir → derivationLieAlgebra R A} {shift : DiffDir → ι}
    (hd : ∀ a, IsHomogeneousDiff 𝒜 (shift a) (d a)) {c : DiffCondition R A} {degLhs : ι}
    {degRhs : Fin c.arity → ι} (hc : c.IsCoherent 𝒜 shift degLhs degRhs) :
    c.rel d ∈ 𝒜 (degLhs + (c.lhsWord.map fun ar ↦ ar.2 • shift ar.1).sum) := by
  have hlhs := evalDiffWord_mem_grade 𝒜 hd c.lhsWord hc.1
  have hrhs := multiProd_mem_grade R 𝒜 fun i ↦
    evalDiffWord_mem_grade 𝒜 hd (c.rhsFactors i).1 (hc.2.1 i)
  exact Submodule.sub_mem _ hlhs (hc.2.2.symm ▸ hrhs)

/-- A coherent differential condition produces a homogeneous relation element. -/
theorem DiffCondition.isHomogeneousElem_rel {ι : Type*} [AddCommGroup ι] {𝒜 : ι → Submodule R A}
    [SetLike.GradedMonoid 𝒜] {d : DiffDir → derivationLieAlgebra R A} {shift : DiffDir → ι}
    (hd : ∀ a, IsHomogeneousDiff 𝒜 (shift a) (d a)) {c : DiffCondition R A} {degLhs : ι}
    {degRhs : Fin c.arity → ι} (hc : c.IsCoherent 𝒜 shift degLhs degRhs) :
    SetLike.IsHomogeneousElem 𝒜 (c.rel d) := ⟨_, c.rel_mem_grade hd hc⟩

/-- An `R`-algebra homomorphism intertwines `multiProd`. -/
theorem multiProd_algHom (f : A →ₐ[R] B) {l : ℕ} (g : Fin l → A) :
    f (multiProd R l g) = multiProd R l (fun i ↦ f (g i)) := by
  rw [multiProd_apply, multiProd_apply, map_list_prod, List.map_ofFn]; rfl

/-- An `R`-algebra homomorphism intertwining derivations intertwines their iterates. -/
theorem pow_algHom_of_comm_diff (f : A →ₐ[R] B) {D : derivationLieAlgebra R A}
    {D' : derivationLieAlgebra R B}
    (hD : ∀ x, (D' : Module.End R B) (f x) = f ((D : Module.End R A) x)) (r : ℕ) (x : A) :
    ((D' : Module.End R B) ^ r) (f x) = f (((D : Module.End R A) ^ r) x) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ih]; exact hD _

/-- An `R`-algebra homomorphism intertwining directional differentials intertwines `evalDiffWord`.
-/
theorem evalDiffWord_algHom (f : A →ₐ[R] B) {d : DiffDir → derivationLieAlgebra R A}
    {d' : DiffDir → derivationLieAlgebra R B}
    (hd : ∀ a x, (d' a : Module.End R B) (f x) = f ((d a : Module.End R A) x)) (J : DiffWord)
    (x : A) : evalDiffWord d' J (f x) = f (evalDiffWord d J x) := by
  induction J with
  | nil => simp
  | cons ar J' ih =>
    rcases ar with ⟨a, r⟩
    simp only [evalDiffWord_cons, LinearMap.comp_apply, ih]
    exact pow_algHom_of_comm_diff f (hd a) r _

/-- Transport of `DiffCondition.lhs` along a differential algebra homomorphism. -/
theorem DiffCondition.map_lhs (f : A →ₐ[R] B) {d : DiffDir → derivationLieAlgebra R A}
    {d' : DiffDir → derivationLieAlgebra R B}
    (hd : ∀ a x, (d' a : Module.End R B) (f x) = f ((d a : Module.End R A) x))
    (c : DiffCondition R A) : (c.map f).lhs d' = f (c.lhs d) :=
  evalDiffWord_algHom f hd c.lhsWord c.lhsElem

/-- Transport of `DiffCondition.rhs` along a differential algebra homomorphism. -/
theorem DiffCondition.map_rhs (f : A →ₐ[R] B) {d : DiffDir → derivationLieAlgebra R A}
    {d' : DiffDir → derivationLieAlgebra R B}
    (hd : ∀ a x, (d' a : Module.End R B) (f x) = f ((d a : Module.End R A) x))
    (c : DiffCondition R A) : (c.map f).rhs d' = f (c.rhs d) := by
  rw [DiffCondition.rhs_def, DiffCondition.rhs_def, multiProd_algHom]
  exact congrArg (multiProd R c.arity) (funext fun i ↦
    evalDiffWord_algHom f hd (c.rhsFactors i).1 (c.rhsFactors i).2)

/-- Transport of `DiffCondition.rel` along a differential algebra homomorphism. -/
theorem DiffCondition.map_rel (f : A →ₐ[R] B) {d : DiffDir → derivationLieAlgebra R A}
    {d' : DiffDir → derivationLieAlgebra R B}
    (hd : ∀ a x, (d' a : Module.End R B) (f x) = f ((d a : Module.End R A) x))
    (c : DiffCondition R A) : (c.map f).rel d' = f (c.rel d) := by
  rw [DiffCondition.rel_def, DiffCondition.rel_def, map_sub, c.map_lhs f hd, c.map_rhs f hd]

/-- A differential algebra homomorphism annihilating `c.rel d` makes `c.map f` hold. -/
theorem DiffCondition.map_holds_of_rel_eq_zero (f : A →ₐ[R] B)
    {d : DiffDir → derivationLieAlgebra R A} {d' : DiffDir → derivationLieAlgebra R B}
    (hd : ∀ a x, (d' a : Module.End R B) (f x) = f ((d a : Module.End R A) x))
    {c : DiffCondition R A} (hc : f (c.rel d) = 0) : (c.map f).Holds d' := by
  rw [← DiffCondition.rel_eq_zero_iff, c.map_rel f hd, hc]

/-- A differential algebra homomorphism annihilating both `c.lhs d` and `c.rhs d` makes `c.map f`
satisfy the orthogonality condition. -/
theorem DiffCondition.map_isOrthogonality_of_eq_zero (f : A →ₐ[R] B)
    {d : DiffDir → derivationLieAlgebra R A} {d' : DiffDir → derivationLieAlgebra R B}
    (hd : ∀ a x, (d' a : Module.End R B) (f x) = f ((d a : Module.End R A) x))
    {c : DiffCondition R A} (hlhs : f (c.lhs d) = 0) (hrhs : f (c.rhs d) = 0) :
    (c.map f).IsOrthogonality d' := by
  rw [DiffCondition.isOrthogonality_iff, c.map_lhs f hd, c.map_rhs f hd]
  exact ⟨hlhs, hrhs⟩

end DiffCondition

/-! ### Commutation-relation normalization of differential words -/

section Normalization

/-- Total order of a differential word `J` in direction `b : DiffDir`. -/
def DiffWord.orderIn : DiffWord → DiffDir → ℕ
  | [], _ => 0
  | (a, r) :: J', b => (if a = b then r else 0) + DiffWord.orderIn J' b

@[simp] theorem DiffWord.orderIn_nil (b : DiffDir) : DiffWord.orderIn [] b = 0 := (rfl)

@[simp] theorem DiffWord.orderIn_cons (a : DiffDir) (r : ℕ) (J' : DiffWord) (b : DiffDir) :
    DiffWord.orderIn ((a, r) :: J') b = (if a = b then r else 0) + DiffWord.orderIn J' b := (rfl)

/-- Additivity of `DiffWord.orderIn` under word concatenation. -/
theorem DiffWord.orderIn_append (J₁ J₂ : DiffWord) (b : DiffDir) :
    DiffWord.orderIn (J₁ ++ J₂) b = DiffWord.orderIn J₁ b + DiffWord.orderIn J₂ b := by
  induction J₁ with
  | nil => simp
  | cons ar J' ih => rcases ar with ⟨a, r⟩; simp [ih, add_assoc]

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

private lemma comm_single_pow {d : DiffDir → derivationLieAlgebra R A}
    {coeff : DiffDir → DiffDir → R} (hcomm : SatisfiesCommRel d coeff) (a : DiffDir) (m : ℕ)
    (x : A) :
    (d a : Module.End R A) (((d a.opp : Module.End R A) ^ m) x) =
      coeff a a.opp ^ m • ((d a.opp : Module.End R A) ^ m) ((d a : Module.End R A) x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, hcomm.apply a a.opp, ih, map_smul, smul_smul, ← pow_succ',
      mul_apply_eq_comp]

private lemma comm_pow_pow {d : DiffDir → derivationLieAlgebra R A}
    {coeff : DiffDir → DiffDir → R} (hcomm : SatisfiesCommRel d coeff) (a : DiffDir) (r m : ℕ)
    (x : A) :
    ((d a : Module.End R A) ^ r) (((d a.opp : Module.End R A) ^ m) x) =
      coeff a a.opp ^ (r * m) •
        ((d a.opp : Module.End R A) ^ m) (((d a : Module.End R A) ^ r) x) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, comm_single_pow hcomm a m, smul_smul,
      ← pow_add, mul_apply_eq_comp]
    congr 2; rw [Nat.succ_mul, add_comm]

/-- Normalization of iterated differential words under scalar commutation rules `\eqref{roda}`:
every `evalDiffWord d J` equals a scalar power of `coeff a a.opp` times
`d_{a.opp}^{J.orderIn a.opp} ∘ d_a^{J.orderIn a}`. -/
theorem evalDiffWord_normalize_of_satisfiesCommRel {d : DiffDir → derivationLieAlgebra R A}
    {coeff : DiffDir → DiffDir → R} (hcomm : SatisfiesCommRel d coeff) (a : DiffDir)
    (J : DiffWord) :
    ∃ k : ℕ, ∀ x : A,
      evalDiffWord d J x =
        coeff a a.opp ^ k •
          ((d a.opp : Module.End R A) ^ DiffWord.orderIn J a.opp)
            (((d a : Module.End R A) ^ DiffWord.orderIn J a) x) := by
  induction J with
  | nil => exact ⟨0, fun x ↦ by simp⟩
  | cons ar J' ih =>
    rcases ar with ⟨b, r⟩
    obtain ⟨k, hk⟩ := ih
    have hb : b = a ∨ b = a.opp := by cases a <;> cases b <;> simp
    rcases hb with hba | hba
    · subst hba
      refine ⟨k + r * DiffWord.orderIn J' b.opp, fun x ↦ ?_⟩
      simp only [evalDiffWord_cons, LinearMap.comp_apply, hk x, map_smul, DiffWord.orderIn_cons,
        ↓reduceIte, DiffDir.ne_opp, zero_add]
      rw [comm_pow_pow hcomm b r (DiffWord.orderIn J' b.opp), smul_smul, ← pow_add]
      congr 2; rw [pow_add, mul_apply_eq_comp]
    · subst hba
      refine ⟨k, fun x ↦ ?_⟩
      simp only [evalDiffWord_cons, LinearMap.comp_apply, hk x, map_smul, DiffWord.orderIn_cons,
        ↓reduceIte, DiffDir.opp_ne, zero_add]
      congr 1; rw [pow_add, mul_apply_eq_comp]

/-- Normalization sending all vertical differentials to the left of horizontal differentials. -/
theorem evalDiffWord_normalize_vert_horiz {d : DiffDir → derivationLieAlgebra R A}
    {coeff : DiffDir → DiffDir → R} (hcomm : SatisfiesCommRel d coeff) (J : DiffWord) :
    ∃ k : ℕ, ∀ x : A,
      evalDiffWord d J x =
        coeff .horiz .vert ^ k •
          ((d .vert : Module.End R A) ^ DiffWord.orderIn J .vert)
            (((d .horiz : Module.End R A) ^ DiffWord.orderIn J .horiz) x) := by
  simpa [DiffDir.opp_horiz] using evalDiffWord_normalize_of_satisfiesCommRel hcomm .horiz J

/-- Vanishing of a normalized differential word when the accumulated order in direction `a` reaches
a maximal differential order of `x`. -/
theorem evalDiffWord_eq_zero_of_hasMaxDiffOrder {d : DiffDir → derivationLieAlgebra R A}
    {coeff : DiffDir → DiffDir → R} (hcomm : SatisfiesCommRel d coeff) {a : DiffDir} {x : A}
    {p : ℕ} (hp : HasMaxDiffOrder (d a) x p) {J : DiffWord} (hord : p ≤ DiffWord.orderIn J a) :
    evalDiffWord d J x = 0 := by
  obtain ⟨k, hk⟩ := evalDiffWord_normalize_of_satisfiesCommRel hcomm a J
  have hzero : ((d a : Module.End R A) ^ DiffWord.orderIn J a) x = 0 :=
    Module.End.pow_map_zero_of_le hord ((hasMaxDiffOrder_iff (d a) x p).mp hp)
  rw [hk x, hzero, map_zero, smul_zero]

end Normalization

/-! ### Differential-closed homogeneous two-sided ideals and descended differentials -/

section DiffIdeal

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Multi-differential closure of a subset `S : Set A` under all `evalDiffWord d J`. -/
def diffClosure (d : DiffDir → derivationLieAlgebra R A) (S : Set A) : Set A :=
  { y : A | ∃ (J : DiffWord) (x : A), x ∈ S ∧ evalDiffWord d J x = y }

/-- Membership characterization of `diffClosure`. -/
theorem mem_diffClosure {d : DiffDir → derivationLieAlgebra R A} {S : Set A} {y : A} :
    y ∈ diffClosure d S ↔ ∃ (J : DiffWord) (x : A), x ∈ S ∧ evalDiffWord d J x = y := Iff.rfl

/-- Every element of `S` lies in `diffClosure d S`. -/
theorem subset_diffClosure (d : DiffDir → derivationLieAlgebra R A) (S : Set A) :
    S ⊆ diffClosure d S := fun x hx ↦ ⟨[], x, hx, by simp⟩

/-- Monotonicity of `diffClosure` in the generating set. -/
theorem diffClosure_mono (d : DiffDir → derivationLieAlgebra R A) {S₁ S₂ : Set A} (h : S₁ ⊆ S₂) :
    diffClosure d S₁ ⊆ diffClosure d S₂ := by
  rintro y ⟨J, x, hx, rfl⟩; exact ⟨J, x, h hx, rfl⟩

/-- `diffClosure d S` is closed under each directional differential `d a`. -/
theorem apply_mem_diffClosure (d : DiffDir → derivationLieAlgebra R A) {S : Set A} {y : A}
    (hy : y ∈ diffClosure d S) (a : DiffDir) : (d a : Module.End R A) y ∈ diffClosure d S := by
  rcases hy with ⟨J, x, hx, rfl⟩; exact ⟨(a, 1) :: J, x, hx, by simp⟩

/-- `diffClosure d S` is closed under every iterated differential word `evalDiffWord d J`. -/
theorem evalDiffWord_mem_diffClosure (d : DiffDir → derivationLieAlgebra R A) {S : Set A} {y : A}
    (hy : y ∈ diffClosure d S) (J : DiffWord) : evalDiffWord d J y ∈ diffClosure d S := by
  rcases hy with ⟨J', x, hx, rfl⟩
  exact ⟨J ++ J', x, hx, by rw [evalDiffWord_append, LinearMap.comp_apply]⟩

/-- The minimal differential-closed two-sided ideal of `A` generated by `S`. -/
def diffTwoSidedIdeal (d : DiffDir → derivationLieAlgebra R A) (S : Set A) : TwoSidedIdeal A :=
  TwoSidedIdeal.span (diffClosure d S)

/-- Defining equation of `diffTwoSidedIdeal`. -/
theorem diffTwoSidedIdeal_def (d : DiffDir → derivationLieAlgebra R A) (S : Set A) :
    diffTwoSidedIdeal d S = TwoSidedIdeal.span (diffClosure d S) := (rfl)

/-- Every generator in `S` belongs to `diffTwoSidedIdeal d S`. -/
theorem subset_diffTwoSidedIdeal (d : DiffDir → derivationLieAlgebra R A) (S : Set A) :
    S ⊆ (diffTwoSidedIdeal d S : Set A) := (subset_diffClosure d S).trans TwoSidedIdeal.subset_span

/-- Elementwise inclusion of `S` into `diffTwoSidedIdeal d S`. -/
theorem mem_diffTwoSidedIdeal_of_mem (d : DiffDir → derivationLieAlgebra R A) {S : Set A} {x : A}
    (hx : x ∈ S) : x ∈ diffTwoSidedIdeal d S := subset_diffTwoSidedIdeal d S hx

/-- Monotonicity of `diffTwoSidedIdeal` in the relation set. -/
theorem diffTwoSidedIdeal_mono (d : DiffDir → derivationLieAlgebra R A) {S₁ S₂ : Set A}
    (h : S₁ ⊆ S₂) : diffTwoSidedIdeal d S₁ ≤ diffTwoSidedIdeal d S₂ :=
  TwoSidedIdeal.span_mono (diffClosure_mono d h)

/-- Monotonicity of `(diffTwoSidedIdeal d S).asIdeal` in the relation set. -/
theorem asIdeal_diffTwoSidedIdeal_mono (d : DiffDir → derivationLieAlgebra R A) {S₁ S₂ : Set A}
    (h : S₁ ⊆ S₂) : (diffTwoSidedIdeal d S₁).asIdeal ≤ (diffTwoSidedIdeal d S₂).asIdeal :=
  TwoSidedIdeal.asIdeal.monotone (diffTwoSidedIdeal_mono d h)

/-- `diffTwoSidedIdeal d S` is stable under every directional derivation `d a`. -/
theorem map_mem_diffTwoSidedIdeal (d : DiffDir → derivationLieAlgebra R A) (S : Set A) (a : DiffDir)
    {x : A} (hx : x ∈ diffTwoSidedIdeal d S) :
    (d a : Module.End R A) x ∈ diffTwoSidedIdeal d S := by
  induction hx using TwoSidedIdeal.span_induction with
  | mem y hy => exact TwoSidedIdeal.subset_span (apply_mem_diffClosure d hy a)
  | zero => rw [map_zero]; exact TwoSidedIdeal.zero_mem _
  | add _ _ _ _ ihx ihy => rw [map_add]; exact TwoSidedIdeal.add_mem _ ihx ihy
  | neg _ _ ihx => rw [map_neg]; exact TwoSidedIdeal.neg_mem _ ihx
  | left_absorb _ _ hx ihx =>
    rw [TauCeti.derivationLieAlgebra.leibniz]
    exact TwoSidedIdeal.add_mem _ (TwoSidedIdeal.mul_mem_left _ _ _ hx)
      (TwoSidedIdeal.mul_mem_left _ _ _ ihx)
  | right_absorb _ _ hx ihx =>
    rw [TauCeti.derivationLieAlgebra.leibniz]
    exact TwoSidedIdeal.add_mem _ (TwoSidedIdeal.mul_mem_right _ _ _ ihx)
      (TwoSidedIdeal.mul_mem_right _ _ _ hx)

private lemma evalDiffWord_mem_of_stable (d : DiffDir → derivationLieAlgebra R A)
    {I : TwoSidedIdeal A} (hI : ∀ a x, x ∈ I → (d a : Module.End R A) x ∈ I) (J : DiffWord)
    {x : A} (hx : x ∈ I) : evalDiffWord d J x ∈ I := by
  induction J with
  | nil => simpa using hx
  | cons ar J' ih =>
    rcases ar with ⟨a, r⟩
    simp only [evalDiffWord_cons, LinearMap.comp_apply]
    induction r with
    | zero => simpa using ih
    | succ _ ihn => rw [pow_succ', mul_apply_eq_comp]; exact hI a _ ihn

/-- `diffTwoSidedIdeal d S` is stable under every iterated differential word. -/
theorem evalDiffWord_mem_diffTwoSidedIdeal (d : DiffDir → derivationLieAlgebra R A) (S : Set A)
    (J : DiffWord) {x : A} (hx : x ∈ diffTwoSidedIdeal d S) :
    evalDiffWord d J x ∈ diffTwoSidedIdeal d S :=
  evalDiffWord_mem_of_stable d (fun a _ h ↦ map_mem_diffTwoSidedIdeal d S a h) J hx

/-- Minimality: `diffTwoSidedIdeal d S` is the least `d`-stable two-sided ideal containing `S`. -/
theorem diffTwoSidedIdeal_le_iff (d : DiffDir → derivationLieAlgebra R A) {S : Set A}
    {I : TwoSidedIdeal A} (hI : ∀ a x, x ∈ I → (d a : Module.End R A) x ∈ I) :
    diffTwoSidedIdeal d S ≤ I ↔ S ⊆ (I : Set A) := by
  refine ⟨fun hle ↦ (subset_diffTwoSidedIdeal d S).trans hle, fun hS ↦ ?_⟩
  rw [diffTwoSidedIdeal_def, TwoSidedIdeal.span_le]
  rintro y ⟨J, x, hx, rfl⟩
  exact evalDiffWord_mem_of_stable d hI J (hS hx)

/-- If every generator in `S` and every `d a` is homogeneous, then every element of
`diffClosure d S` is homogeneous. -/
theorem isHomogeneousElem_of_mem_diffClosure {ι : Type*} [AddCommGroup ι] (𝒜 : ι → Submodule R A)
    {d : DiffDir → derivationLieAlgebra R A} {shift : DiffDir → ι}
    (hd : ∀ a, IsHomogeneousDiff 𝒜 (shift a) (d a)) {S : Set A}
    (hS : ∀ x ∈ S, SetLike.IsHomogeneousElem 𝒜 x) {y : A} (hy : y ∈ diffClosure d S) :
    SetLike.IsHomogeneousElem 𝒜 y := by
  rcases hy with ⟨J, x, hx, rfl⟩
  obtain ⟨_, hg⟩ := hS x hx
  exact ⟨_, evalDiffWord_mem_grade 𝒜 hd J hg⟩

/-- In any internally graded associative `R`-algebra `A`, the two-sided ideal spanned by a set of
homogeneous elements is homogeneous. -/
theorem isHomogeneous_asIdeal_twoSidedIdeal_span {ι : Type*} [AddMonoid ι] [DecidableEq ι]
    (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜] {s : Set A}
    (hs : ∀ x ∈ s, SetLike.IsHomogeneousElem 𝒜 x) :
    (TwoSidedIdeal.span s).asIdeal.IsHomogeneous 𝒜 := by
  classical
  let J := (TwoSidedIdeal.span s).asIdeal
  have hmul_mem : ∀ (u v : A) (j : ι),
      (∀ k l : ι, (DirectSum.decompose 𝒜 u k : A) * (DirectSum.decompose 𝒜 v l : A) ∈ J) →
      GradedRing.proj 𝒜 j (u * v) ∈ J := by
    intro u v j huv
    rw [← DirectSum.sum_support_decompose 𝒜 u, ← DirectSum.sum_support_decompose 𝒜 v,
      Finset.sum_mul, map_sum]
    refine J.sum_mem fun k _ ↦ ?_
    rw [Finset.mul_sum, map_sum]
    refine J.sum_mem fun l _ ↦ ?_
    have hmul : (DirectSum.decompose 𝒜 u k : A) * (DirectSum.decompose 𝒜 v l : A) ∈ 𝒜 (k + l) :=
      SetLike.GradedMul.mul_mem (SetLike.coe_mem _) (SetLike.coe_mem _)
    rw [GradedRing.proj_apply, DirectSum.decompose_of_mem 𝒜 hmul, DirectSum.coe_of_apply]
    split_ifs
    · exact huv k l
    · exact J.zero_mem
  intro i x hx
  have hmain : ∀ j : ι, GradedRing.proj 𝒜 j x ∈ J := by
    induction hx using TwoSidedIdeal.span_induction with
    | mem y hy =>
      intro j; obtain ⟨_, hg⟩ := hs y hy
      rw [GradedRing.proj_apply, DirectSum.decompose_of_mem 𝒜 hg, DirectSum.coe_of_apply]
      split_ifs
      · exact TwoSidedIdeal.subset_span hy
      · exact J.zero_mem
    | zero => intro j; rw [map_zero]; exact J.zero_mem
    | add _ _ _ _ ihy ihz => intro j; rw [map_add]; exact J.add_mem (ihy j) (ihz j)
    | neg _ _ ihy => intro j; rw [map_neg]; exact J.neg_mem (ihy j)
    | left_absorb r y _ ihy =>
      intro j; exact hmul_mem r y j fun _ l ↦ TwoSidedIdeal.mul_mem_left _ _ _ (ihy l)
    | right_absorb r y _ ihy =>
      intro j; exact hmul_mem y r j fun l _ ↦ TwoSidedIdeal.mul_mem_right _ _ _ (ihy l)
  exact hmain i

/-- Homogeneity of `(diffTwoSidedIdeal d S).asIdeal` for homogeneous generators and derivations. -/
theorem isHomogeneous_asIdeal_diffTwoSidedIdeal {ι : Type*} [AddCommGroup ι] [DecidableEq ι]
    (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜] {d : DiffDir → derivationLieAlgebra R A}
    {shift : DiffDir → ι} (hd : ∀ a, IsHomogeneousDiff 𝒜 (shift a) (d a)) {S : Set A}
    (hS : ∀ x ∈ S, SetLike.IsHomogeneousElem 𝒜 x) :
    (diffTwoSidedIdeal d S).asIdeal.IsHomogeneous 𝒜 :=
  isHomogeneous_asIdeal_twoSidedIdeal_span 𝒜 fun _ hy ↦
    isHomogeneousElem_of_mem_diffClosure 𝒜 hd hS hy

/-- Descent of a derivation `D : TauCeti.derivationLieAlgebra R A` to `A ⧸ I` by a `D`-stable
two-sided ideal `I`, via `TauCeti.derivationQuotientHom`. -/
def derivQuotient (I : Ideal A) [I.IsTwoSided] (D : derivationLieAlgebra R A)
    (hD : ∀ x ∈ I, (D : Module.End R A) x ∈ I) : derivationLieAlgebra R (A ⧸ I) :=
  TauCeti.derivationQuotientHom R I
    ⟨D, (TauCeti.mem_stableDerivations R (I.restrictScalars R) D).mpr hD⟩

@[simp] theorem derivQuotient_mk (I : Ideal A) [I.IsTwoSided] (D : derivationLieAlgebra R A)
    (hD : ∀ x ∈ I, (D : Module.End R A) x ∈ I) (x : A) :
    (derivQuotient I D hD : Module.End R (A ⧸ I)) (Ideal.Quotient.mk I x) =
      Ideal.Quotient.mk I ((D : Module.End R A) x) :=
  TauCeti.derivationQuotientHom_apply_mk R I
    ⟨D, (TauCeti.mem_stableDerivations R (I.restrictScalars R) D).mpr hD⟩ x

/-- Compatibility of `derivQuotient` with `Ideal.Quotient.mkₐ`. -/
theorem derivQuotient_mkₐ (I : Ideal A) [I.IsTwoSided] (D : derivationLieAlgebra R A)
    (hD : ∀ x ∈ I, (D : Module.End R A) x ∈ I) (x : A) :
    (derivQuotient I D hD : Module.End R (A ⧸ I)) (Ideal.Quotient.mkₐ R I x) =
      Ideal.Quotient.mkₐ R I ((D : Module.End R A) x) := by
  rw [Ideal.Quotient.mkₐ_eq_mk, derivQuotient_mk]

/-- Homogeneity of a descended derivation on `TauCeti.GradedAlgebra.quotientPiece`. -/
theorem isHomogeneousDiff_derivQuotient {ι : Type*} [AddCommGroup ι] {𝒜 : ι → Submodule R A}
    (I : Ideal A) [I.IsTwoSided] {shift : ι} {D : derivationLieAlgebra R A}
    (hD : ∀ x ∈ I, (D : Module.End R A) x ∈ I) (hHom : IsHomogeneousDiff 𝒜 shift D) :
    IsHomogeneousDiff (TauCeti.GradedAlgebra.quotientPiece 𝒜 I) shift (derivQuotient I D hD) := by
  rw [isHomogeneousDiff_iff]
  intro g q hq
  obtain ⟨x, hx, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mp hq
  rw [derivQuotient_mk]
  exact TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 I (hHom.apply hx)

/-- Descended directional differential on `A ⧸ (diffTwoSidedIdeal d S).asIdeal`. -/
def quotientDiff (d : DiffDir → derivationLieAlgebra R A) (S : Set A) (a : DiffDir) :
    derivationLieAlgebra R (A ⧸ (diffTwoSidedIdeal d S).asIdeal) :=
  derivQuotient (diffTwoSidedIdeal d S).asIdeal (d a) fun _ hx ↦
    map_mem_diffTwoSidedIdeal d S a hx

@[simp] theorem quotientDiff_mk (d : DiffDir → derivationLieAlgebra R A) (S : Set A) (a : DiffDir)
    (x : A) :
    (quotientDiff d S a : Module.End R (A ⧸ (diffTwoSidedIdeal d S).asIdeal))
        (Ideal.Quotient.mk (diffTwoSidedIdeal d S).asIdeal x) =
      Ideal.Quotient.mk (diffTwoSidedIdeal d S).asIdeal ((d a : Module.End R A) x) :=
  TauCeti.derivationQuotientHom_apply_mk R (diffTwoSidedIdeal d S).asIdeal
    ⟨d a, (TauCeti.mem_stableDerivations R _ (d a)).mpr fun _ hx ↦
      map_mem_diffTwoSidedIdeal d S a hx⟩ x

/-- Evaluation of differential words commutes with the quotient projection. -/
theorem quotientDiff_evalDiffWord (d : DiffDir → derivationLieAlgebra R A) (S : Set A)
    (J : DiffWord) (x : A) :
    evalDiffWord (quotientDiff d S) J (Ideal.Quotient.mk (diffTwoSidedIdeal d S).asIdeal x) =
      Ideal.Quotient.mk (diffTwoSidedIdeal d S).asIdeal (evalDiffWord d J x) :=
  evalDiffWord_algHom (Ideal.Quotient.mkₐ R (diffTwoSidedIdeal d S).asIdeal)
    (fun a y ↦ quotientDiff_mk d S a y) J x

/-- Each descended differential `quotientDiff d S a` is homogeneous of shift `shift a`. -/
theorem isHomogeneousDiff_quotientDiff {ι : Type*} [AddCommGroup ι] (𝒜 : ι → Submodule R A)
    {d : DiffDir → derivationLieAlgebra R A} {shift : DiffDir → ι} (S : Set A) (a : DiffDir)
    (hd : IsHomogeneousDiff 𝒜 (shift a) (d a)) :
    IsHomogeneousDiff (TauCeti.GradedAlgebra.quotientPiece 𝒜 (diffTwoSidedIdeal d S).asIdeal)
      (shift a) (quotientDiff d S a) :=
  isHomogeneousDiff_derivQuotient (diffTwoSidedIdeal d S).asIdeal
    (fun _ hx ↦ map_mem_diffTwoSidedIdeal d S a hx) hd

/-- The `l`-ary Leibniz formula holds in the differential quotient for every `l ≥ 0`. -/
theorem quotientDiff_map_multiProd (d : DiffDir → derivationLieAlgebra R A) (S : Set A)
    (a : DiffDir) {l : ℕ} (f : Fin l → A ⧸ (diffTwoSidedIdeal d S).asIdeal) :
    (quotientDiff d S a : Module.End R (A ⧸ (diffTwoSidedIdeal d S).asIdeal)) (multiProd R l f) =
      ∑ i : Fin l, multiProd R l (Function.update f i
        ((quotientDiff d S a : Module.End R (A ⧸ (diffTwoSidedIdeal d S).asIdeal)) (f i))) :=
  deriv_map_multiProd (quotientDiff d S a) f

/-- Multilinear lifting from homogeneous inputs: if `multiProd R l g ∈ I` whenever `g` agrees with
`f` on `s` and takes homogeneous values at every slot, and `f` is homogeneous on `s`, then
`multiProd R l f ∈ I`. -/
theorem multiProd_mem_ideal_of_homogeneous {ι : Type*} [AddMonoid ι] [DecidableEq ι]
    (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜] (I : Ideal A) {l : ℕ} {s : Finset (Fin l)}
    {f : Fin l → A} (hfs : ∀ i ∈ s, SetLike.IsHomogeneousElem 𝒜 (f i))
    (hgen : ∀ g : Fin l → A, (∀ i ∈ s, g i = f i) →
      (∀ i, SetLike.IsHomogeneousElem 𝒜 (g i)) → multiProd R l g ∈ I) :
    multiProd R l f ∈ I := by
  classical
  have haux : ∀ (t : Finset (Fin l)), Disjoint t s →
      ∀ f' : Fin l → A, (∀ i ∈ s, f' i = f i) →
        (∀ i, i ∉ t → SetLike.IsHomogeneousElem 𝒜 (f' i)) → multiProd R l f' ∈ I := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _ f' hf's hf'hom; exact hgen f' hf's fun i ↦ hf'hom i (Finset.notMem_empty i)
    | insert j t' _ ih =>
      intro hdisj f' hf's hf'hom
      have hj_not_s : j ∉ s := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self j t')
      have hdisj' := Finset.disjoint_of_subset_left (Finset.subset_insert j t') hdisj
      rw [← Function.update_eq_self j f', ← DirectSum.sum_support_decompose 𝒜 (f' j),
        (multiProd R l).map_update_sum]
      refine I.sum_mem fun k _ ↦
        ih hdisj' (Function.update f' j (DirectSum.decompose 𝒜 (f' j) k))
          (fun i hi ↦ by
            have hij : i ≠ j := fun h ↦ hj_not_s (h ▸ hi)
            rw [Function.update_of_ne hij]; exact hf's i hi)
          fun i hi ↦ ?_
      by_cases hij : i = j
      · subst hij; rw [Function.update_self]; exact SetLike.isHomogeneousElem_coe _
      · rw [Function.update_of_ne hij]
        exact hf'hom i fun hmem ↦ (Finset.mem_insert.mp hmem).elim hij hi
  exact haux sᶜ disjoint_compl_left f (fun _ _ ↦ rfl) fun i hi ↦ hfs i (by simpa using hi)

/-- A differential condition whose relation lies in `S` holds in the quotient. -/
theorem quotientDiff_holds_of_mem (d : DiffDir → derivationLieAlgebra R A) {S : Set A}
    {c : DiffCondition R A} (hc : c.rel d ∈ S) :
    (c.map (Ideal.Quotient.mkₐ R (diffTwoSidedIdeal d S).asIdeal)).Holds (quotientDiff d S) := by
  refine c.map_holds_of_rel_eq_zero (Ideal.Quotient.mkₐ R (diffTwoSidedIdeal d S).asIdeal)
    (fun a x ↦ quotientDiff_mk d S a x) ?_
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact mem_diffTwoSidedIdeal_of_mem d hc

/-- An orthogonality condition whose left-hand and right-hand sides lie in `S` holds in the
quotient. -/
theorem quotientDiff_isOrthogonality_of_mem (d : DiffDir → derivationLieAlgebra R A) {S : Set A}
    {c : DiffCondition R A} (hlhs : c.lhs d ∈ S) (hrhs : c.rhs d ∈ S) :
    (c.map (Ideal.Quotient.mkₐ R (diffTwoSidedIdeal d S).asIdeal)).IsOrthogonality
      (quotientDiff d S) := by
  refine c.map_isOrthogonality_of_eq_zero
    (Ideal.Quotient.mkₐ R (diffTwoSidedIdeal d S).asIdeal) (fun a x ↦ quotientDiff_mk d S a x) ?_ ?_
  · rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact mem_diffTwoSidedIdeal_of_mem d hlhs
  · rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact mem_diffTwoSidedIdeal_of_mem d hrhs

/-- A maximal differential order generator in `S` yields `HasMaxDiffOrder` in the quotient. -/
theorem quotientDiff_hasMaxDiffOrder_of_mem (d : DiffDir → derivationLieAlgebra R A) {S : Set A}
    {a : DiffDir} {x : A} {p : ℕ} (hp : ((d a : Module.End R A) ^ p) x ∈ S) :
    HasMaxDiffOrder (quotientDiff d S a)
      (Ideal.Quotient.mk (diffTwoSidedIdeal d S).asIdeal x) p := by
  rw [hasMaxDiffOrder_iff]
  have hpow := pow_algHom_of_comm_diff (Ideal.Quotient.mkₐ R (diffTwoSidedIdeal d S).asIdeal)
    (fun y ↦ quotientDiff_mk d S a y) p x
  rw [Ideal.Quotient.mkₐ_eq_mk] at hpow
  rw [hpow, Ideal.Quotient.eq_zero_iff_mem]
  exact mem_diffTwoSidedIdeal_of_mem d hp

private lemma multiProd_eq_mk_of_lift {I : Ideal A} [I.IsTwoSided] {l : ℕ}
    {qf : Fin l → A ⧸ I} {lift : Fin l → A} (hlift : ∀ i, Ideal.Quotient.mk I (lift i) = qf i) :
    multiProd R l qf = Ideal.Quotient.mk I (multiProd R l lift) := by
  have hm := multiProd_algHom (Ideal.Quotient.mkₐ R I) lift
  rw [Ideal.Quotient.mkₐ_eq_mk] at hm
  rw [hm]
  exact congrArg (multiProd R l) (funext fun i ↦ (hlift i).symm)

/-- If every `l`-ary product with `q` entries equal to `x` lies in `diffTwoSidedIdeal d S`, then
the quotient class of `x` has distributed maximal power `q`. -/
theorem quotientDiff_hasDistributedMaxPower_of_mem_ideal (d : DiffDir → derivationLieAlgebra R A)
    {S : Set A} {x : A} {q : ℕ}
    (hx : ∀ (l : ℕ) (f : Fin l → A) (s : Finset (Fin l)),
      s.card = q → (∀ i ∈ s, f i = x) → multiProd R l f ∈ diffTwoSidedIdeal d S) :
    HasDistributedMaxPower R (Ideal.Quotient.mk (diffTwoSidedIdeal d S).asIdeal x) q := by
  rw [hasDistributedMaxPower_iff]
  intro l qf s hs hqfs
  let I := (diffTwoSidedIdeal d S).asIdeal
  let lift : Fin l → A := fun i ↦ if i ∈ s then x else Quotient.out (qf i)
  rw [multiProd_eq_mk_of_lift (I := I) (lift := lift) fun i ↦ by
    by_cases hi : i ∈ s <;> simp [lift, hi, hqfs, I]]
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact hx l lift s hs fun i hi ↦ by simp [lift, hi]

/-- If every `l`-ary product containing `q` entries from `M` lies in `diffTwoSidedIdeal d S`, then
the image of `M` in the quotient is a distributed ideal of order `q`. -/
theorem quotientDiff_isDistributedIdeal_of_mem_ideal (d : DiffDir → derivationLieAlgebra R A)
    {S M : Set A} {q : ℕ}
    (hM : ∀ (l : ℕ) (f : Fin l → A) (s : Finset (Fin l)),
      s.card = q → (∀ i ∈ s, f i ∈ M) → multiProd R l f ∈ diffTwoSidedIdeal d S) :
    IsDistributedIdeal R q (Ideal.Quotient.mk (diffTwoSidedIdeal d S).asIdeal '' M) := by
  rw [isDistributedIdeal_iff]
  intro l qf s hs hqfs
  classical
  let I := (diffTwoSidedIdeal d S).asIdeal
  let lift : Fin l → A := fun i ↦ if h : i ∈ s then (hqfs i h).choose else Quotient.out (qf i)
  rw [multiProd_eq_mk_of_lift (I := I) (lift := lift) fun i ↦ by
    by_cases hi : i ∈ s
    · simp only [lift, hi, ↓reduceDIte]; exact (hqfs i hi).choose_spec.2
    · simp only [lift, hi, ↓reduceDIte, Ideal.Quotient.mk_out]]
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact hM l lift s hs fun i hi ↦ by
    simp only [lift, hi, ↓reduceDIte]; exact (hqfs i hi).choose_spec.1

end DiffIdeal

end Papers.arxiv_2405_16271
