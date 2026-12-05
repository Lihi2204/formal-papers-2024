module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu, "Generalizations of
   quantum-Wajsberg algebras", arXiv:2401.04140, https://arxiv.org/abs/2401.04140. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_04140/README.md.
-/

public import Papers.arxiv_2401_04140.Commutative

/-!
# Effect Algebras and Variety Closure

This module formalizes Section 6 (`\ref{liom-10}`–`\ref{liom-40}` and Section 6 §2) of
Lavinia Corina Ciungu, *Generalizations of quantum-Wajsberg algebras* (`arXiv:2401.04140`):

- Effect algebras (`Definition \ref{liom-10}`), the canonical effect algebra structure on every
  implicative-orthomodular algebra (`Proposition \ref{liom-20}`), and the counterexample on
  `ExamplePreW` showing that pre-Wajsberg and meta-Wajsberg algebras do not in general induce
  effect algebras via $x \oplus y = x^* \to y$ for $x \le_Q y^*$ (`Remark \ref{liom-30}`,
  `Corollary \ref{liom-40}`).
- Closure of quantum-Wajsberg, pre-Wajsberg, implicative-orthomodular, and meta-Wajsberg
  algebras under homomorphic images (`H`), subalgebras (`S`), and arbitrary products (`P`)
  (Section 6 §2).

## Formalization Notes

None.
-/

@[expose] public section

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra QuantumWajsbergAlgebra

namespace Papers.arxiv_2401_04140

section EffectAlgebrasAndLogic

/-- `Definition \ref{liom-10}`: an *effect algebra* $(E, \oplus, 0, 1)$ is a carrier `E` with
constants `0, 1 : E`, a compatibility relation `Orthogonal : E → E → Prop` (when `x ⊕ y` is
defined), and partial addition `eAdd : E → E → E` satisfying `(E1)`–`(E4)`. -/
class EffectAlgebra (E : Type*) extends Zero E, One E where
  /-- Domain of definition of the partial sum $x \oplus y$. -/
  Orthogonal : E → E → Prop
  /-- Partial addition $x \oplus y$ (evaluated when `Orthogonal x y` holds). -/
  eAdd : E → E → E
  /-- `(E1)` Commutative law: if $x \oplus y$ is defined, then $y \oplus x$ is defined and
  $x \oplus y = y \oplus x$. -/
  orthogonal_comm {x y : E} (h : Orthogonal x y) : Orthogonal y x ∧ eAdd x y = eAdd y x
  /-- `(E2)` Associative law: if $y \oplus z$ and $x \oplus (y \oplus z)$ are defined, then
  $x \oplus y$ and $(x \oplus y) \oplus z$ are defined and
  $(x \oplus y) \oplus z = x \oplus (y \oplus z)$. -/
  orthogonal_assoc {x y z : E} (hyz : Orthogonal y z) (hxyz : Orthogonal x (eAdd y z)) :
    Orthogonal x y ∧ Orthogonal (eAdd x y) z ∧ eAdd (eAdd x y) z = eAdd x (eAdd y z)
  /-- `(E3)` Orthosupplement law: for each $x \in E$ there exists a unique $y \in E$ such that
  $x \oplus y$ is defined and $x \oplus y = 1$. -/
  existsUnique_orthosupplement (x : E) : ∃! y : E, Orthogonal x y ∧ eAdd x y = 1
  /-- `(E4)` Zero-one law: if $x \oplus 1$ is defined, then $x = 0$. -/
  eq_zero_of_orthogonal_one {x : E} (h : Orthogonal x 1) : x = 0

/-- `Proposition \ref{liom-20}`: every implicative-orthomodular algebra $(X, \to, *, 0, 1)$
carries a canonical effect algebra structure with $x \oplus y := x^* \to y$ defined whenever
$x \le_Q y^*$. -/
@[instance_reducible]
def ImplicativeOrthomodularAlgebra.toEffectAlgebra (X : Type*)
    [A : ImplicativeOrthomodularAlgebra X] : EffectAlgebra X where
  Orthogonal x y := leQ x (bCompl y)
  eAdd x y := imp (bCompl x) y
  orthogonal_comm {x y} h := by
    have h1 := (cup_eq_left_and_bCompl_leQ_of_leQ (A.satisfiesIOM X) h).2
    rw [bCompl_bCompl] at h1
    exact ⟨h1, bCompl_imp_comm x y⟩
  orthogonal_assoc {x y z} hyz hxyz := by
    have h1 : leQ (bCompl (imp (bCompl y) z)) (bCompl y) := by
      have hcup : cup (bCompl z) y = bCompl z :=
        (cup_eq_left_and_bCompl_leQ_of_leQ (A.satisfiesIOM X) hyz).1
      rw [leQ_iff, cap_def, bCompl_bCompl, bCompl_bCompl, bCompl_imp_comm y z,
        ← cup_def (bCompl z) y, hcup]
    have hxy : leQ x (bCompl y) := A.leQ_trans hxyz h1
    have h2 : leQ (imp (bCompl y) z) (bCompl x) := by
      have h := (cup_eq_left_and_bCompl_leQ_of_leQ (A.satisfiesIOM X) hxyz).2
      rwa [bCompl_bCompl] at h
    have h3 : leQ (imp (bCompl x) y) (imp (imp (bCompl y) z) y) :=
      (imp_anti_left_and_mono_right_leQ (A.satisfiesIOM X) h2 y).1
    have h4 : imp (imp (bCompl y) z) y = cup (bCompl z) y := by
      rw [bCompl_imp_comm y z, cup_def]
    have h5 : cup (bCompl z) y = bCompl z :=
      (cup_eq_left_and_bCompl_leQ_of_leQ (A.satisfiesIOM X) hyz).1
    rw [h4, h5] at h3
    refine ⟨hxy, h3, ?_⟩
    exact bCompl_imp_imp (bCompl x) y z
  existsUnique_orthosupplement x := by
    refine ⟨bCompl x, ⟨?_, BEAlgebra.imp_self (bCompl x)⟩, ?_⟩
    · rw [bCompl_bCompl]
      exact leQ_refl x
    · rintro y ⟨hy, heq⟩
      have hy' : leQ y (bCompl x) := by
        have h := (cup_eq_left_and_bCompl_leQ_of_leQ (A.satisfiesIOM X) hy).2
        rwa [bCompl_bCompl] at h
      have himp : imp (bCompl x) y = imp (bCompl x) (bCompl x) :=
        heq.trans (BEAlgebra.imp_self (bCompl x)).symm
      exact eq_of_leQ_of_imp_eq hy' (leQ_refl (bCompl x)) himp
  eq_zero_of_orthogonal_one {x} h := by
    rw [bCompl_one] at h
    exact leQ_antisymm h (zero_leQ x)

/-- `Remark \ref{liom-30}` & `Corollary \ref{liom-40}`: in the 6-element pre-Wajsberg (and hence
meta-Wajsberg) algebra `ExamplePreW` (`Example \ref{gqw-180}`), $b \le_Q d^*$ holds while
$d \not\le_Q b^*$, so compatibility $x \le_Q y^*$ is not symmetric and the partial operation
$x \oplus y = x^* \to y$ fails effect-algebra axiom `(E1)`. -/
theorem ExamplePreW.not_leQ_bCompl_symm :
    leQ (⟨.b⟩ : ExamplePreW) (bCompl ⟨.d⟩) ∧
      ¬ leQ (⟨.d⟩ : ExamplePreW) (bCompl ⟨.b⟩) := by
  simp only [leQ_iff, cap_def, bCompl_def]
  decide

end EffectAlgebrasAndLogic

section VarietyHSPClosure

/-- Bundled homomorphism between involutive BE algebras preserving `1`, `0`, and `→`. -/
structure InvolutiveBEHom (X Y : Type*) [InvolutiveBEAlgebra X] [InvolutiveBEAlgebra Y] where
  /-- Underlying map. -/
  toFun : X → Y
  /-- Preservation of `1`. -/
  map_one' : toFun 1 = 1
  /-- Preservation of `0`. -/
  map_zero' : toFun 0 = 0
  /-- Preservation of `imp`. -/
  map_imp' (x y : X) : toFun (imp x y) = imp (toFun x) (toFun y)

instance {X Y : Type*} [InvolutiveBEAlgebra X] [InvolutiveBEAlgebra Y] :
    CoeFun (InvolutiveBEHom X Y) (fun _ ↦ X → Y) :=
  ⟨InvolutiveBEHom.toFun⟩

lemma InvolutiveBEHom.map_bCompl {X Y : Type*} [InvolutiveBEAlgebra X] [InvolutiveBEAlgebra Y]
    (f : InvolutiveBEHom X Y) (x : X) : f (bCompl x) = bCompl (f x) := by
  rw [bCompl_def, f.map_imp', f.map_zero', bCompl_def]

lemma InvolutiveBEHom.map_cap {X Y : Type*} [InvolutiveBEAlgebra X] [InvolutiveBEAlgebra Y]
    (f : InvolutiveBEHom X Y) (x y : X) : f (cap x y) = cap (f x) (f y) := by
  rw [cap_def x y, f.map_bCompl, f.map_imp', f.map_imp', f.map_bCompl, f.map_bCompl,
    ← cap_def (f x) (f y)]

/-- Section 6 §2 (`H`): surjective homomorphic image of a `PreWajsbergAlgebra`. -/
@[instance_reducible]
def PreWajsbergAlgebra.ofSurjectiveHom {X Y : Type*}
    [A : PreWajsbergAlgebra X] [B : InvolutiveBEAlgebra Y]
    (f : InvolutiveBEHom X Y) (hf : Function.Surjective f) : PreWajsbergAlgebra Y where
  toInvolutiveBEAlgebra := B
  imp_cap_left y₁ y₂ := by
    rcases hf y₁ with ⟨x₁, rfl⟩
    rcases hf y₂ with ⟨x₂, rfl⟩
    rw [← f.map_cap, ← f.map_imp', ← f.map_imp', A.imp_cap_left]

/-- Section 6 §2 (`H`): surjective homomorphic image of an `ImplicativeOrthomodularAlgebra`. -/
@[instance_reducible]
def ImplicativeOrthomodularAlgebra.ofSurjectiveHom {X Y : Type*}
    [A : ImplicativeOrthomodularAlgebra X] [B : InvolutiveBEAlgebra Y]
    (f : InvolutiveBEHom X Y) (hf : Function.Surjective f) :
    ImplicativeOrthomodularAlgebra Y where
  toInvolutiveBEAlgebra := B
  imp_cap_cap_right y₁ y₂ y₃ := by
    rcases hf y₁ with ⟨x₁, rfl⟩
    rcases hf y₂ with ⟨x₂, rfl⟩
    rcases hf y₃ with ⟨x₃, rfl⟩
    rw [← f.map_cap, ← f.map_cap, ← f.map_imp', ← f.map_imp', ← f.map_imp', ← f.map_cap,
      A.imp_cap_cap_right]

/-- Section 6 §2 (`H`): surjective homomorphic image of a `MetaWajsbergAlgebra`. -/
@[instance_reducible]
def MetaWajsbergAlgebra.ofSurjectiveHom {X Y : Type*}
    [A : MetaWajsbergAlgebra X] [B : InvolutiveBEAlgebra Y]
    (f : InvolutiveBEHom X Y) (hf : Function.Surjective f) : MetaWajsbergAlgebra Y where
  toInvolutiveBEAlgebra := B
  cap_imp_cap_comm y₁ y₂ := by
    rcases hf y₁ with ⟨x₁, rfl⟩
    rcases hf y₂ with ⟨x₂, rfl⟩
    rw [← f.map_cap, ← f.map_cap, ← f.map_imp', A.cap_imp_cap_comm, f.map_one']

/-- Section 6 §2 (`H`): surjective homomorphic image of a `QuantumWajsbergAlgebra`. -/
@[instance_reducible]
def QuantumWajsbergAlgebra.ofSurjectiveHom {X Y : Type*}
    [A : QuantumWajsbergAlgebra X] [B : InvolutiveBEAlgebra Y]
    (f : InvolutiveBEHom X Y) (hf : Function.Surjective f) : QuantumWajsbergAlgebra Y where
  toInvolutiveBEAlgebra := B
  imp_cap_cap y₁ y₂ y₃ := by
    rcases hf y₁ with ⟨x₁, rfl⟩
    rcases hf y₂ with ⟨x₂, rfl⟩
    rcases hf y₃ with ⟨x₃, rfl⟩
    rw [← f.map_cap, ← f.map_cap, ← f.map_cap, ← f.map_imp', ← f.map_imp', ← f.map_imp',
      ← f.map_cap, A.imp_cap_cap]

/-- Subalgebra of an involutive BE algebra: a subset containing `1` and `0` and closed under `→`. -/
structure InvolutiveBESubalgebra (X : Type*) [InvolutiveBEAlgebra X] where
  /-- Underlying carrier subset. -/
  carrier : Set X
  /-- Closure under `1`. -/
  one_mem' : (1 : X) ∈ carrier
  /-- Closure under `0`. -/
  zero_mem' : (0 : X) ∈ carrier
  /-- Closure under `imp`. -/
  imp_mem' {x y : X} : x ∈ carrier → y ∈ carrier → imp x y ∈ carrier

namespace InvolutiveBESubalgebra

variable {X : Type*} [InvolutiveBEAlgebra X] (S : InvolutiveBESubalgebra X)

lemma bCompl_mem {x : X} (hx : x ∈ S.carrier) : bCompl x ∈ S.carrier := by
  rw [bCompl_def]
  exact S.imp_mem' hx S.zero_mem'

lemma cap_mem {x y : X} (hx : x ∈ S.carrier) (hy : y ∈ S.carrier) : cap x y ∈ S.carrier := by
  rw [cap_def]
  exact S.bCompl_mem (S.imp_mem' (S.imp_mem' (S.bCompl_mem hx) (S.bCompl_mem hy)) (S.bCompl_mem hy))

/-- Induced `BoundedBEAlgebra` structure on a subalgebra `S.carrier`. -/
@[instance_reducible]
def toBoundedBEAlgebra : BoundedBEAlgebra S.carrier where
  one := ⟨1, S.one_mem'⟩
  zero := ⟨0, S.zero_mem'⟩
  le x y := x.1 ≤ y.1
  imp x y := ⟨imp x.1 y.1, S.imp_mem' x.2 y.2⟩
  imp_self x := Subtype.ext (BEAlgebra.imp_self x.1)
  imp_one x := Subtype.ext (BEAlgebra.imp_one x.1)
  one_imp x := Subtype.ext (BEAlgebra.one_imp x.1)
  imp_left_comm x y z := Subtype.ext (imp_left_comm x.1 y.1 z.1)
  le_iff_imp_eq_one x y :=
    ⟨fun h ↦ Subtype.ext ((le_iff_imp_eq_one x.1 y.1).mp h),
     fun h ↦ (le_iff_imp_eq_one x.1 y.1).mpr (congrArg Subtype.val h)⟩
  zero_le x := BoundedBEAlgebra.zero_le x.1

/-- Induced `InvolutiveBEAlgebra` structure on a subalgebra `S.carrier`. -/
@[instance_reducible]
def toInvolutiveBEAlgebra : InvolutiveBEAlgebra S.carrier where
  toBoundedBEAlgebra := S.toBoundedBEAlgebra
  bCompl_bCompl x := by
    let : BoundedBEAlgebra S.carrier := S.toBoundedBEAlgebra
    apply Subtype.ext
    have hx := bCompl_bCompl x.1
    rw [bCompl_def (bCompl x), bCompl_def x]
    rw [bCompl_def (bCompl x.1), bCompl_def x.1] at hx
    exact hx

lemma coe_cap (x y : S.carrier) :
    (@cap S.carrier S.toInvolutiveBEAlgebra x y).1 = cap x.1 y.1 := by
  let : InvolutiveBEAlgebra S.carrier := S.toInvolutiveBEAlgebra
  rw [cap_def x y, cap_def x.1 y.1,
    bCompl_def (imp (imp (bCompl x) (bCompl y)) (bCompl y)),
    bCompl_def x, bCompl_def y,
    bCompl_def (imp (imp (bCompl x.1) (bCompl y.1)) (bCompl y.1)),
    bCompl_def x.1, bCompl_def y.1]
  rfl

end InvolutiveBESubalgebra

/-- Section 6 §2 (`S`): subalgebra of a `PreWajsbergAlgebra`. -/
@[instance_reducible]
def PreWajsbergAlgebra.subalgebra {X : Type*} [A : PreWajsbergAlgebra X]
    (S : InvolutiveBESubalgebra X) : PreWajsbergAlgebra S.carrier where
  toInvolutiveBEAlgebra := S.toInvolutiveBEAlgebra
  imp_cap_left x y := by
    let : InvolutiveBEAlgebra S.carrier := S.toInvolutiveBEAlgebra
    exact Subtype.ext ((congrArg (imp x.1) (S.coe_cap x y)).trans (A.imp_cap_left x.1 y.1))

/-- Section 6 §2 (`S`): subalgebra of an `ImplicativeOrthomodularAlgebra`. -/
@[instance_reducible]
def ImplicativeOrthomodularAlgebra.subalgebra {X : Type*} [A : ImplicativeOrthomodularAlgebra X]
    (S : InvolutiveBESubalgebra X) : ImplicativeOrthomodularAlgebra S.carrier where
  toInvolutiveBEAlgebra := S.toInvolutiveBEAlgebra
  imp_cap_cap_right x y z := by
    let : InvolutiveBEAlgebra S.carrier := S.toInvolutiveBEAlgebra
    apply Subtype.ext
    have hL : (imp x (cap y (cap z x))).1 = imp x.1 (cap y.1 (cap z.1 x.1)) :=
      congrArg (imp x.1) ((S.coe_cap y (cap z x)).trans (congrArg (cap y.1) (S.coe_cap z x)))
    have hR : (cap (imp x y) (imp x z)).1 = cap (imp x.1 y.1) (imp x.1 z.1) :=
      S.coe_cap (imp x y) (imp x z)
    exact hL.trans ((A.imp_cap_cap_right x.1 y.1 z.1).trans hR.symm)

/-- Section 6 §2 (`S`): subalgebra of a `MetaWajsbergAlgebra`. -/
@[instance_reducible]
def MetaWajsbergAlgebra.subalgebra {X : Type*} [A : MetaWajsbergAlgebra X]
    (S : InvolutiveBESubalgebra X) : MetaWajsbergAlgebra S.carrier where
  toInvolutiveBEAlgebra := S.toInvolutiveBEAlgebra
  cap_imp_cap_comm x y := by
    let : InvolutiveBEAlgebra S.carrier := S.toInvolutiveBEAlgebra
    apply Subtype.ext
    have hL : (imp (cap x y) (cap y x)).1 = imp (cap x.1 y.1) (cap y.1 x.1) :=
      congrArg₂ imp (S.coe_cap x y) (S.coe_cap y x)
    exact hL.trans (A.cap_imp_cap_comm x.1 y.1)

/-- Section 6 §2 (`S`): subalgebra of a `QuantumWajsbergAlgebra`. -/
@[instance_reducible]
def QuantumWajsbergAlgebra.subalgebra {X : Type*} [A : QuantumWajsbergAlgebra X]
    (S : InvolutiveBESubalgebra X) : QuantumWajsbergAlgebra S.carrier where
  toInvolutiveBEAlgebra := S.toInvolutiveBEAlgebra
  imp_cap_cap x y z := by
    let : InvolutiveBEAlgebra S.carrier := S.toInvolutiveBEAlgebra
    apply Subtype.ext
    have hL : (imp x (cap (cap x y) (cap z x))).1 =
        imp x.1 (cap (cap x.1 y.1) (cap z.1 x.1)) :=
      congrArg (imp x.1) ((S.coe_cap (cap x y) (cap z x)).trans
        (congrArg₂ cap (S.coe_cap x y) (S.coe_cap z x)))
    have hR : (cap (imp x y) (imp x z)).1 = cap (imp x.1 y.1) (imp x.1 z.1) :=
      S.coe_cap (imp x y) (imp x z)
    exact hL.trans ((A.imp_cap_cap x.1 y.1 z.1).trans hR.symm)

/-- Product of bounded BE algebras on `∀ i, X i`. -/
@[instance_reducible]
def BoundedBEAlgebra.pi {ι : Type*} (X : ι → Type*) [∀ i, BoundedBEAlgebra (X i)] :
    BoundedBEAlgebra (∀ i, X i) where
  one _ := 1
  zero _ := 0
  le f g := ∀ i, f i ≤ g i
  imp f g i := imp (f i) (g i)
  imp_self _ := funext fun _ ↦ BEAlgebra.imp_self _
  imp_one _ := funext fun _ ↦ BEAlgebra.imp_one _
  one_imp _ := funext fun _ ↦ BEAlgebra.one_imp _
  imp_left_comm _ _ _ := funext fun _ ↦ imp_left_comm _ _ _
  le_iff_imp_eq_one _ _ :=
    ⟨fun h ↦ funext fun i ↦ (le_iff_imp_eq_one _ _).mp (h i),
     fun h i ↦ (le_iff_imp_eq_one _ _).mpr (congrFun h i)⟩
  zero_le _ _ := BoundedBEAlgebra.zero_le _

/-- Product of involutive BE algebras on `∀ i, X i`. -/
@[instance_reducible]
def InvolutiveBEAlgebra.pi {ι : Type*} (X : ι → Type*) [∀ i, InvolutiveBEAlgebra (X i)] :
    InvolutiveBEAlgebra (∀ i, X i) where
  toBoundedBEAlgebra := BoundedBEAlgebra.pi X
  bCompl_bCompl f := by
    let : BoundedBEAlgebra (∀ i, X i) := BoundedBEAlgebra.pi X
    funext i
    have hi := bCompl_bCompl (f i)
    rw [bCompl_def (bCompl f), bCompl_def f]
    rw [bCompl_def (bCompl (f i)), bCompl_def (f i)] at hi
    exact hi

lemma InvolutiveBEAlgebra.pi_cap {ι : Type*} (X : ι → Type*) [∀ i, InvolutiveBEAlgebra (X i)]
    (f g : ∀ i, X i) (i : ι) :
    (@cap (∀ i, X i) (InvolutiveBEAlgebra.pi X) f g) i = cap (f i) (g i) := by
  let : InvolutiveBEAlgebra (∀ i, X i) := InvolutiveBEAlgebra.pi X
  rw [cap_def f g, cap_def (f i) (g i),
    bCompl_def (imp (imp (bCompl f) (bCompl g)) (bCompl g)),
    bCompl_def f, bCompl_def g,
    bCompl_def (imp (imp (bCompl (f i)) (bCompl (g i))) (bCompl (g i))),
    bCompl_def (f i), bCompl_def (g i)]
  rfl

/-- Section 6 §2 (`P`): product of `PreWajsbergAlgebra`s. -/
@[instance_reducible]
def PreWajsbergAlgebra.pi {ι : Type*} (X : ι → Type*) [∀ i, PreWajsbergAlgebra (X i)] :
    PreWajsbergAlgebra (∀ i, X i) where
  toInvolutiveBEAlgebra := InvolutiveBEAlgebra.pi X
  imp_cap_left f g := by
    let : InvolutiveBEAlgebra (∀ i, X i) := InvolutiveBEAlgebra.pi X
    funext i
    exact (congrArg (imp (f i)) (InvolutiveBEAlgebra.pi_cap X f g i)).trans
      (PreWajsbergAlgebra.imp_cap_left (f i) (g i))

/-- Section 6 §2 (`P`): product of `ImplicativeOrthomodularAlgebra`s. -/
@[instance_reducible]
def ImplicativeOrthomodularAlgebra.pi {ι : Type*} (X : ι → Type*)
    [∀ i, ImplicativeOrthomodularAlgebra (X i)] :
    ImplicativeOrthomodularAlgebra (∀ i, X i) where
  toInvolutiveBEAlgebra := InvolutiveBEAlgebra.pi X
  imp_cap_cap_right f g h := by
    let : InvolutiveBEAlgebra (∀ i, X i) := InvolutiveBEAlgebra.pi X
    funext i
    have hL : (imp f (cap g (cap h f))) i = imp (f i) (cap (g i) (cap (h i) (f i))) :=
      congrArg (imp (f i)) ((InvolutiveBEAlgebra.pi_cap X g (cap h f) i).trans
        (congrArg (cap (g i)) (InvolutiveBEAlgebra.pi_cap X h f i)))
    have hR : (cap (imp f g) (imp f h)) i = cap (imp (f i) (g i)) (imp (f i) (h i)) :=
      InvolutiveBEAlgebra.pi_cap X (imp f g) (imp f h) i
    exact hL.trans ((ImplicativeOrthomodularAlgebra.imp_cap_cap_right (f i) (g i) (h i)).trans
      hR.symm)

/-- Section 6 §2 (`P`): product of `MetaWajsbergAlgebra`s. -/
@[instance_reducible]
def MetaWajsbergAlgebra.pi {ι : Type*} (X : ι → Type*) [∀ i, MetaWajsbergAlgebra (X i)] :
    MetaWajsbergAlgebra (∀ i, X i) where
  toInvolutiveBEAlgebra := InvolutiveBEAlgebra.pi X
  cap_imp_cap_comm f g := by
    let : InvolutiveBEAlgebra (∀ i, X i) := InvolutiveBEAlgebra.pi X
    funext i
    have hL : (imp (cap f g) (cap g f)) i = imp (cap (f i) (g i)) (cap (g i) (f i)) :=
      congrArg₂ imp (InvolutiveBEAlgebra.pi_cap X f g i) (InvolutiveBEAlgebra.pi_cap X g f i)
    exact hL.trans (MetaWajsbergAlgebra.cap_imp_cap_comm (f i) (g i))

/-- Section 6 §2 (`P`): product of `QuantumWajsbergAlgebra`s. -/
@[instance_reducible]
def QuantumWajsbergAlgebra.pi {ι : Type*} (X : ι → Type*) [∀ i, QuantumWajsbergAlgebra (X i)] :
    QuantumWajsbergAlgebra (∀ i, X i) where
  toInvolutiveBEAlgebra := InvolutiveBEAlgebra.pi X
  imp_cap_cap f g h := by
    let : InvolutiveBEAlgebra (∀ i, X i) := InvolutiveBEAlgebra.pi X
    funext i
    have hL : (imp f (cap (cap f g) (cap h f))) i =
        imp (f i) (cap (cap (f i) (g i)) (cap (h i) (f i))) :=
      congrArg (imp (f i)) ((InvolutiveBEAlgebra.pi_cap X (cap f g) (cap h f) i).trans
        (congrArg₂ cap (InvolutiveBEAlgebra.pi_cap X f g i) (InvolutiveBEAlgebra.pi_cap X h f i)))
    have hR : (cap (imp f g) (imp f h)) i = cap (imp (f i) (g i)) (imp (f i) (h i)) :=
      InvolutiveBEAlgebra.pi_cap X (imp f g) (imp f h) i
    exact hL.trans ((QuantumWajsbergAlgebra.imp_cap_cap (f i) (g i) (h i)).trans hR.symm)

end VarietyHSPClosure

end Papers.arxiv_2401_04140
