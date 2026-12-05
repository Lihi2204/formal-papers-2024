module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, Martín Hötzel Escardó,
   "Continuous and algebraic domains in univalent foundations", arXiv:2407.06956,
   https://arxiv.org/abs/2407.06956, DOI: https://doi.org/10.1016/j.jpaa.2025.108072. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06956.Foundations

/-!
# Inductive Dyadic Rationals and Their Strict Order (Section 8.2)

Formalization of the inductive dyadic rationals `Dyadic` in `(-1, 1)` and their strict order
`Dyadic.ltRel` / `Dyadic.lt` with all order properties from Section 8.2 (`\label{sec:dyadics}`,
lines 3639–3744) of Tom de Jong and Martín Hötzel Escardó, *Continuous and algebraic domains in
univalent foundations* (`submission.tex`, `arXiv:2407.06956`).

## Main declarations

- **Inductive dyadics and decidable equality / sethood** (Sec. 8.2, ll. 3659–3692): `Dyadic`,
  `instDecidableEqDyadic`, `dyadic_isSet`.
- **Strict order on `Dyadic`** (Sec. 8.2, ll. 3667–3680): `Dyadic.ltRel` (`Type 0`-valued),
  `Dyadic.lt` (`Prop`-valued), `Dyadic.lt_def`, `Dyadic.ltRelOfLt`, `Dyadic.lt_of_ltRel`,
  `Dyadic.ltRelTrans`, `instDecidableRelDyadicLt`.
- **Order-theoretic properties** (Sec. 8.2, ll. 3694–3704): `IsTrichotomous`, `IsDense`,
  `IsDenseUnrestricted`, `HasNoEndpoints`, with `_iff` and dot-notation API lemmas.
- **Properties of `(Dyadic, ≺)`** (`\label{dyadics-order-properties}`, ll. 3706–3743):
  `Dyadic.ltRel_isProp`, `dyadics_trans`, `dyadics_irrefl`, `dyadics_asym`, `dyadics_trichotomy_or`,
  `dyadics_trichotomous`, `dyadics_left_lt_self`, `dyadics_self_lt_right`,
  `dyadics_left_lt_self_lt_right` (`(\dagger)` l. 3718), `dyadics_noEndpoints`, `dyadics_dense`,
  `dyadics_not_dense_unrestricted`, `dyadics_order_properties`, `dyadics_benchmark_examples`.

## Source correspondence

- Section 8.2 (`\label{sec:dyadics}`, ll. 3639–3744):
  - Definition (`Dyadics`, `\dyadics`, `\prec`, ll. 3659–3681) -> `Dyadic`, `Dyadic.ltRel`,
    `Dyadic.lt`.
  - Lemma (ll. 3683–3692) -> `instDecidableEqDyadic`, `dyadic_isSet`.
  - Definition (ll. 3694–3704) -> `IsTrichotomous`, `IsDense`, `IsDenseUnrestricted`,
    `HasNoEndpoints`.
  - Lemma `\label{dyadics-order-properties}` (ll. 3706–3743) -> `Dyadic.ltRel_isProp`,
    `dyadics_trans`, `dyadics_irrefl`, `dyadics_trichotomous`, `dyadics_left_lt_self_lt_right`
    (`\label{left-and-right-in-order}`), `dyadics_noEndpoints`, `dyadics_dense`,
    `dyadics_order_properties`.
-/

namespace Papers.arxiv_2407_06956

@[expose] public section

/-! ### Inductive dyadics, decidable equality, and sethood (Sec. 8.2, ll. 3659–3692) -/

/-- Inductive type of dyadic rationals in `(-1, 1)` (Sec. 8.2, ll. 3659–3665):
`middle` represents `0`, `left x` represents `(x - 1) / 2`, and `right x` represents
`(x + 1) / 2`. -/
inductive Dyadic : Type where
  | middle : Dyadic
  | left (x : Dyadic) : Dyadic
  | right (x : Dyadic) : Dyadic

/-- Standard inductive decision procedure for equality on `Dyadic` (Sec. 8.2, ll. 3690–3692). -/
instance instDecidableEqDyadic : DecidableEq Dyadic
  | .middle, .middle => isTrue rfl
  | .middle, .left _ => isFalse (by intro h; injection h)
  | .middle, .right _ => isFalse (by intro h; injection h)
  | .left _, .middle => isFalse (by intro h; injection h)
  | .left x, .left y =>
      match instDecidableEqDyadic x y with
      | isTrue h => isTrue (congrArg Dyadic.left h)
      | isFalse h => isFalse (by intro heq; injection heq with hxy; exact h hxy)
  | .left _, .right _ => isFalse (by intro h; injection h)
  | .right _, .middle => isFalse (by intro h; injection h)
  | .right _, .left _ => isFalse (by intro h; injection h)
  | .right x, .right y =>
      match instDecidableEqDyadic x y with
      | isTrue h => isTrue (congrArg Dyadic.right h)
      | isFalse h => isFalse (by intro heq; injection heq with hxy; exact h hxy)

/-- Lemma (Sec. 8.2, ll. 3683–3692): `Dyadic` is a set (`IsSet Dyadic`), proven via Hedberg's
constant-endomorphism argument using `instDecidableEqDyadic`. -/
theorem dyadic_isSet : IsSet Dyadic := by
  intro x y p q
  let f : x = y → x = y := fun h ↦
    match decEq x y with
    | isTrue hxy => hxy
    | isFalse hne => False.elim (hne h)
  have hf : ∀ a b : x = y, f a = f b := fun a b ↦ by
    cases decEq x y with
    | isTrue _ => rfl
    | isFalse hne => exact False.elim (hne a)
  exact (hf p q).trans rfl

/-! ### Strict order on `Dyadic` (Sec. 8.2, ll. 3667–3680) -/

/-- Strict order relation `x ≺ y` on `Dyadic` valued in `Type 0` (`\mathcal{U}_0`), matching the
3-by-3 inductive definition in `submission.tex` (Sec. 8.2, ll. 3667–3680). -/
def Dyadic.ltRel : Dyadic → Dyadic → Type
  | .middle, .middle => ZeroU.{0}
  | .left _, .middle => OneU.{0}
  | .right _, .middle => ZeroU.{0}
  | .middle, .left _ => ZeroU.{0}
  | .left x, .left y => Dyadic.ltRel x y
  | .right _, .left _ => ZeroU.{0}
  | .middle, .right _ => OneU.{0}
  | .left _, .right _ => OneU.{0}
  | .right x, .right y => Dyadic.ltRel x y

/-- `Prop`-valued strict order `x ≺ y` on `Dyadic`, equivalent to `Nonempty (Dyadic.ltRel x y)`. -/
def Dyadic.lt (x y : Dyadic) : Prop :=
  Nonempty (Dyadic.ltRel x y)

theorem Dyadic.lt_def (x y : Dyadic) :
    Dyadic.lt x y ↔ Nonempty (Dyadic.ltRel x y) :=
  Iff.rfl

theorem Dyadic.lt_of_ltRel {x y : Dyadic} (h : Dyadic.ltRel x y) : Dyadic.lt x y :=
  ⟨h⟩

@[simp] theorem Dyadic.not_lt_middle_middle : ¬ Dyadic.lt .middle .middle := by
  rintro ⟨z⟩
  exact ZeroU.elim z

@[simp] theorem Dyadic.lt_left_middle (x : Dyadic) : Dyadic.lt (.left x) .middle :=
  ⟨OneU.star⟩

@[simp] theorem Dyadic.not_lt_right_middle (x : Dyadic) : ¬ Dyadic.lt (.right x) .middle := by
  rintro ⟨z⟩
  exact ZeroU.elim z

@[simp] theorem Dyadic.not_lt_middle_left (y : Dyadic) : ¬ Dyadic.lt .middle (.left y) := by
  rintro ⟨z⟩
  exact ZeroU.elim z

@[simp] theorem Dyadic.lt_left_left (x y : Dyadic) :
    Dyadic.lt (.left x) (.left y) ↔ Dyadic.lt x y :=
  Iff.rfl

@[simp] theorem Dyadic.not_lt_right_left (x y : Dyadic) : ¬ Dyadic.lt (.right x) (.left y) := by
  rintro ⟨z⟩
  exact ZeroU.elim z

@[simp] theorem Dyadic.lt_middle_right (y : Dyadic) : Dyadic.lt .middle (.right y) :=
  ⟨OneU.star⟩

@[simp] theorem Dyadic.lt_left_right (x y : Dyadic) : Dyadic.lt (.left x) (.right y) :=
  ⟨OneU.star⟩

@[simp] theorem Dyadic.lt_right_right (x y : Dyadic) :
    Dyadic.lt (.right x) (.right y) ↔ Dyadic.lt x y :=
  Iff.rfl

/-- Constructive extraction of a `Dyadic.ltRel x y` witness from `Dyadic.lt x y`. -/
def Dyadic.ltRelOfLt : (x y : Dyadic) → Dyadic.lt x y → Dyadic.ltRel x y
  | .middle, .middle => fun h ↦ False.elim (Dyadic.not_lt_middle_middle h)
  | .left _, .middle => fun _ ↦ OneU.star
  | .right x, .middle => fun h ↦ False.elim (Dyadic.not_lt_right_middle x h)
  | .middle, .left y => fun h ↦ False.elim (Dyadic.not_lt_middle_left y h)
  | .left x, .left y => fun h ↦ Dyadic.ltRelOfLt x y ((Dyadic.lt_left_left x y).mp h)
  | .right x, .left y => fun h ↦ False.elim (Dyadic.not_lt_right_left x y h)
  | .middle, .right _ => fun _ ↦ OneU.star
  | .left _, .right _ => fun _ ↦ OneU.star
  | .right x, .right y => fun h ↦ Dyadic.ltRelOfLt x y ((Dyadic.lt_right_right x y).mp h)

/-- Decidability of `Dyadic.lt` by structural recursion on `x, y : Dyadic`. -/
instance instDecidableRelDyadicLt : DecidableRel Dyadic.lt
  | .middle, .middle => isFalse Dyadic.not_lt_middle_middle
  | .left x, .middle => isTrue (Dyadic.lt_left_middle x)
  | .right x, .middle => isFalse (Dyadic.not_lt_right_middle x)
  | .middle, .left y => isFalse (Dyadic.not_lt_middle_left y)
  | .left x, .left y =>
      match instDecidableRelDyadicLt x y with
      | isTrue h => isTrue ((Dyadic.lt_left_left x y).mpr h)
      | isFalse h => isFalse (fun h' ↦ h ((Dyadic.lt_left_left x y).mp h'))
  | .right x, .left y => isFalse (Dyadic.not_lt_right_left x y)
  | .middle, .right y => isTrue (Dyadic.lt_middle_right y)
  | .left x, .right y => isTrue (Dyadic.lt_left_right x y)
  | .right x, .right y =>
      match instDecidableRelDyadicLt x y with
      | isTrue h => isTrue ((Dyadic.lt_right_right x y).mpr h)
      | isFalse h => isFalse (fun h' ↦ h ((Dyadic.lt_right_right x y).mp h'))

/-! ### Order properties: trichotomy, density, no endpoints (Sec. 8.2, ll. 3694–3704) -/

/-- A binary relation `r` on `X` is *trichotomous* if for all `x, y : X`, exactly one of
`r x y`, `x = y`, or `r y x` holds (Sec. 8.2, ll. 3697–3698). -/
def IsTrichotomous {X : Type*} (r : X → X → Prop) : Prop :=
  ∀ x y : X,
    (r x y ∧ x ≠ y ∧ ¬ r y x) ∨
    (¬ r x y ∧ x = y ∧ ¬ r y x) ∨
    (¬ r x y ∧ x ≠ y ∧ r y x)

theorem isTrichotomous_iff {X : Type*} {r : X → X → Prop} :
    IsTrichotomous r ↔
      (∀ x y : X, r x y ∨ x = y ∨ r y x) ∧
      (∀ x : X, ¬ r x x) ∧
      (∀ x y : X, r x y → ¬ r y x) := by
  constructor
  · intro h
    refine ⟨fun x y ↦ ?_, fun x hx ↦ ?_, fun x y hxy hyx ↦ ?_⟩
    · rcases h x y with ⟨h1, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    · rcases h x x with ⟨_, hne, _⟩ | ⟨hnx, _, _⟩ | ⟨_, hne, _⟩
      · exact hne rfl
      · exact hnx hx
      · exact hne rfl
    · rcases h x y with ⟨_, _, hnyx⟩ | ⟨hnxy, _, _⟩ | ⟨hnxy, _, _⟩
      · exact hnyx hyx
      · exact hnxy hxy
      · exact hnxy hxy
  · rintro ⟨htri, hirr, hasym⟩ x y
    rcases htri x y with hxy | rfl | hyx
    · refine Or.inl ⟨hxy, ?_, hasym x y hxy⟩
      intro heq
      subst heq
      exact hirr x hxy
    · exact Or.inr (Or.inl ⟨hirr x, rfl, hirr x⟩)
    · refine Or.inr (Or.inr ⟨hasym y x hyx, ?_, hyx⟩)
      intro heq
      subst heq
      exact hirr x hyx

theorem IsTrichotomous.or {X : Type*} {r : X → X → Prop} (h : IsTrichotomous r) (x y : X) :
    r x y ∨ x = y ∨ r y x :=
  (isTrichotomous_iff.mp h).1 x y

theorem IsTrichotomous.irrefl {X : Type*} {r : X → X → Prop} (h : IsTrichotomous r) (x : X) :
    ¬ r x x :=
  (isTrichotomous_iff.mp h).2.1 x

theorem IsTrichotomous.asym {X : Type*} {r : X → X → Prop} (h : IsTrichotomous r) {x y : X}
    (hxy : r x y) : ¬ r y x :=
  (isTrichotomous_iff.mp h).2.2 x y hxy

/-- A binary relation `r` on `X` is *dense* if for every `x, y : X` with `r x y`, there exists
`z : X` such that `r x z` and `r z y` (the intended definition matching the proof at ll. 3722–3742
of `submission.tex`). -/
def IsDense {X : Type*} (r : X → X → Prop) : Prop :=
  ∀ x y : X, r x y → ∃ z : X, r x z ∧ r z y

theorem isDense_iff {X : Type*} {r : X → X → Prop} :
    IsDense r ↔ ∀ x y : X, r x y → ∃ z : X, r x z ∧ r z y :=
  Iff.rfl

theorem IsDense.exists_between {X : Type*} {r : X → X → Prop} (h : IsDense r) {x y : X}
    (hxy : r x y) : ∃ z : X, r x z ∧ r z y :=
  h x y hxy

/-- Literal wording of density in `submission.tex` (Sec. 8.2, ll. 3699–3700), which omits the
hypothesis `r x y`: for every `x, y : X`, there exists `z : X` with `r x z` and `r z y`. -/
def IsDenseUnrestricted {X : Type*} (r : X → X → Prop) : Prop :=
  ∀ x y : X, ∃ z : X, r x z ∧ r z y

theorem isDenseUnrestricted_iff {X : Type*} {r : X → X → Prop} :
    IsDenseUnrestricted r ↔ ∀ x y : X, ∃ z : X, r x z ∧ r z y :=
  Iff.rfl

/-- A binary relation `r` on `X` is *without endpoints* if for every `x : X`, there exist
`y, z : X` with `r y x` and `r x z` (Sec. 8.2, ll. 3701–3702). -/
def HasNoEndpoints {X : Type*} (r : X → X → Prop) : Prop :=
  ∀ x : X, ∃ y z : X, r y x ∧ r x z

theorem hasNoEndpoints_iff {X : Type*} {r : X → X → Prop} :
    HasNoEndpoints r ↔ ∀ x : X, ∃ y z : X, r y x ∧ r x z :=
  Iff.rfl

theorem HasNoEndpoints.exists_below {X : Type*} {r : X → X → Prop} (h : HasNoEndpoints r)
    (x : X) : ∃ y : X, r y x :=
  let ⟨y, _, hy, _⟩ := h x
  ⟨y, hy⟩

theorem HasNoEndpoints.exists_above {X : Type*} {r : X → X → Prop} (h : HasNoEndpoints r)
    (x : X) : ∃ z : X, r x z :=
  let ⟨_, z, _, hz⟩ := h x
  ⟨z, hz⟩

/-! ### Properties of `(Dyadic, ≺)` (`\label{dyadics-order-properties}`, ll. 3706–3743) -/

/-- `Dyadic.ltRel x y` is a proposition (`IsProp`) for all `x, y : Dyadic` (Sec. 8.2, l. 3707). -/
theorem Dyadic.ltRel_isProp : ∀ x y : Dyadic, IsProp (Dyadic.ltRel x y)
  | .middle, .middle => isProp_iff.mpr fun z _ ↦ ZeroU.elim z
  | .left _, .middle => isProp_iff.mpr fun a b ↦ (OneU.eq_star a).trans (OneU.eq_star b).symm
  | .right _, .middle => isProp_iff.mpr fun z _ ↦ ZeroU.elim z
  | .middle, .left _ => isProp_iff.mpr fun z _ ↦ ZeroU.elim z
  | .left x, .left y => Dyadic.ltRel_isProp x y
  | .right _, .left _ => isProp_iff.mpr fun z _ ↦ ZeroU.elim z
  | .middle, .right _ => isProp_iff.mpr fun a b ↦ (OneU.eq_star a).trans (OneU.eq_star b).symm
  | .left _, .right _ => isProp_iff.mpr fun a b ↦ (OneU.eq_star a).trans (OneU.eq_star b).symm
  | .right x, .right y => Dyadic.ltRel_isProp x y

/-- Transitivity of `Dyadic.lt` (Sec. 8.2, l. 3707). -/
theorem dyadics_trans {x y z : Dyadic} (hxy : Dyadic.lt x y) (hyz : Dyadic.lt y z) :
    Dyadic.lt x z := by
  induction y generalizing x z with
  | middle =>
      cases x with
      | middle => exact False.elim (Dyadic.not_lt_middle_middle hxy)
      | right x' => exact False.elim (Dyadic.not_lt_right_middle x' hxy)
      | left x' =>
          cases z with
          | middle => exact False.elim (Dyadic.not_lt_middle_middle hyz)
          | left z' => exact False.elim (Dyadic.not_lt_middle_left z' hyz)
          | right z' => exact Dyadic.lt_left_right x' z'
  | left y' ih =>
      cases x with
      | middle => exact False.elim (Dyadic.not_lt_middle_left y' hxy)
      | right x' => exact False.elim (Dyadic.not_lt_right_left x' y' hxy)
      | left x' =>
          cases z with
          | middle => exact Dyadic.lt_left_middle x'
          | right z' => exact Dyadic.lt_left_right x' z'
          | left z' =>
              exact (Dyadic.lt_left_left x' z').mpr
                (ih ((Dyadic.lt_left_left x' y').mp hxy)
                  ((Dyadic.lt_left_left y' z').mp hyz))
  | right y' ih =>
      cases z with
      | middle => exact False.elim (Dyadic.not_lt_right_middle y' hyz)
      | left z' => exact False.elim (Dyadic.not_lt_right_left y' z' hyz)
      | right z' =>
          cases x with
          | middle => exact Dyadic.lt_middle_right z'
          | left x' => exact Dyadic.lt_left_right x' z'
          | right x' =>
              exact (Dyadic.lt_right_right x' z').mpr
                (ih ((Dyadic.lt_right_right x' y').mp hxy)
                  ((Dyadic.lt_right_right y' z').mp hyz))

/-- Transitivity of the `Type 0`-valued strict order `Dyadic.ltRel`. -/
def Dyadic.ltRelTrans {x y z : Dyadic} (hxy : Dyadic.ltRel x y) (hyz : Dyadic.ltRel y z) :
    Dyadic.ltRel x z :=
  Dyadic.ltRelOfLt x z (dyadics_trans (Dyadic.lt_of_ltRel hxy) (Dyadic.lt_of_ltRel hyz))

/-- Irreflexivity of `Dyadic.lt` (Sec. 8.2, l. 3708). -/
theorem dyadics_irrefl : ∀ x : Dyadic, ¬ Dyadic.lt x x
  | .middle => Dyadic.not_lt_middle_middle
  | .left x => fun h ↦ dyadics_irrefl x ((Dyadic.lt_left_left x x).mp h)
  | .right x => fun h ↦ dyadics_irrefl x ((Dyadic.lt_right_right x x).mp h)

/-- Asymmetry of `Dyadic.lt`. -/
theorem dyadics_asym {x y : Dyadic} (hxy : Dyadic.lt x y) : ¬ Dyadic.lt y x :=
  fun hyx ↦ dyadics_irrefl x (dyadics_trans hxy hyx)

/-- Weak trichotomy disjunction on `Dyadic.lt`. -/
theorem dyadics_trichotomy_or : ∀ x y : Dyadic, Dyadic.lt x y ∨ x = y ∨ Dyadic.lt y x
  | .middle, .middle => Or.inr (Or.inl rfl)
  | .middle, .left y => Or.inr (Or.inr (Dyadic.lt_left_middle y))
  | .middle, .right y => Or.inl (Dyadic.lt_middle_right y)
  | .left x, .middle => Or.inl (Dyadic.lt_left_middle x)
  | .left x, .left y => by
      rcases dyadics_trichotomy_or x y with h | rfl | h
      · exact Or.inl ((Dyadic.lt_left_left x y).mpr h)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ((Dyadic.lt_left_left y x).mpr h))
  | .left x, .right y => Or.inl (Dyadic.lt_left_right x y)
  | .right x, .middle => Or.inr (Or.inr (Dyadic.lt_middle_right x))
  | .right x, .left y => Or.inr (Or.inr (Dyadic.lt_left_right y x))
  | .right x, .right y => by
      rcases dyadics_trichotomy_or x y with h | rfl | h
      · exact Or.inl ((Dyadic.lt_right_right x y).mpr h)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ((Dyadic.lt_right_right y x).mpr h))

/-- Trichotomy of `Dyadic.lt` (Sec. 8.2, l. 3708). -/
theorem dyadics_trichotomous : IsTrichotomous Dyadic.lt :=
  isTrichotomous_iff.mpr ⟨dyadics_trichotomy_or, dyadics_irrefl, fun _ _ ↦ dyadics_asym⟩

/-- Left half of `(\dagger)` (`\label{left-and-right-in-order}`, l. 3718): `left x ≺ x`. -/
theorem dyadics_left_lt_self : ∀ x : Dyadic, Dyadic.lt (.left x) x
  | .middle => Dyadic.lt_left_middle .middle
  | .left x => (Dyadic.lt_left_left (.left x) x).mpr (dyadics_left_lt_self x)
  | .right x => Dyadic.lt_left_right x x

/-- Right half of `(\dagger)` (`\label{left-and-right-in-order}`, l. 3718): `x ≺ right x`. -/
theorem dyadics_self_lt_right : ∀ x : Dyadic, Dyadic.lt x (.right x)
  | .middle => Dyadic.lt_middle_right .middle
  | .left x => Dyadic.lt_left_right x x
  | .right x => (Dyadic.lt_right_right x (.right x)).mpr (dyadics_self_lt_right x)

/-- Formula `(\dagger)` (`\label{left-and-right-in-order}`, Sec. 8.2, ll. 3717–3719):
for every `x : Dyadic`, `left x ≺ x` and `x ≺ right x`. -/
theorem dyadics_left_lt_self_lt_right (x : Dyadic) :
    Dyadic.lt (.left x) x ∧ Dyadic.lt x (.right x) :=
  ⟨dyadics_left_lt_self x, dyadics_self_lt_right x⟩

/-- `Dyadic.lt` has no endpoints (Sec. 8.2, l. 3708). -/
theorem dyadics_noEndpoints : HasNoEndpoints Dyadic.lt :=
  fun x ↦ ⟨.left x, .right x, dyadics_left_lt_self_lt_right x⟩

/-- Density of `Dyadic.lt` (Sec. 8.2, ll. 3708, 3722–3742): for all `x, y : Dyadic` with `x ≺ y`,
there exists `z : Dyadic` with `x ≺ z` and `z ≺ y`. -/
theorem dyadics_dense : IsDense Dyadic.lt := by
  intro x y hxy
  induction x generalizing y with
  | middle =>
      cases y with
      | middle => exact False.elim (Dyadic.not_lt_middle_middle hxy)
      | left y' => exact False.elim (Dyadic.not_lt_middle_left y' hxy)
      | right y' =>
          exact ⟨.right (.left y'), Dyadic.lt_middle_right (.left y'),
            (Dyadic.lt_right_right (.left y') y').mpr (dyadics_left_lt_self y')⟩
  | left x' ih =>
      cases y with
      | middle =>
          exact ⟨.left (.right x'),
            (Dyadic.lt_left_left x' (.right x')).mpr (dyadics_self_lt_right x'),
            Dyadic.lt_left_middle (.right x')⟩
      | left y' =>
          obtain ⟨z', h1, h2⟩ := ih y' ((Dyadic.lt_left_left x' y').mp hxy)
          exact ⟨.left z', (Dyadic.lt_left_left x' z').mpr h1,
            (Dyadic.lt_left_left z' y').mpr h2⟩
      | right y' =>
          exact ⟨.middle, Dyadic.lt_left_middle x', Dyadic.lt_middle_right y'⟩
  | right x' ih =>
      cases y with
      | middle => exact False.elim (Dyadic.not_lt_right_middle x' hxy)
      | left y' => exact False.elim (Dyadic.not_lt_right_left x' y' hxy)
      | right y' =>
          obtain ⟨z', h1, h2⟩ := ih y' ((Dyadic.lt_right_right x' y').mp hxy)
          exact ⟨.right z', (Dyadic.lt_right_right x' z').mpr h1,
            (Dyadic.lt_right_right z' y').mpr h2⟩

/-- Counterexample to the literal unrestricted density wording in `submission.tex` (Sec. 8.2,
ll. 3699–3700) where the hypothesis `x < y` is omitted: at `x = y = Dyadic.middle`, no
`z : Dyadic` satisfies `middle ≺ z ∧ z ≺ middle`. -/
theorem dyadics_not_dense_unrestricted : ¬ IsDenseUnrestricted Dyadic.lt := by
  intro h
  obtain ⟨z, h1, h2⟩ := h .middle .middle
  exact dyadics_irrefl .middle (dyadics_trans h1 h2)

/-- Lemma `\label{dyadics-order-properties}` (Sec. 8.2, ll. 3706–3743):
`Dyadic.ltRel` is proposition-valued and `Dyadic.lt` is transitive, irreflexive, trichotomous,
dense (`IsDense`), and without endpoints (`HasNoEndpoints`). -/
theorem dyadics_order_properties :
    (∀ x y : Dyadic, IsProp (Dyadic.ltRel x y)) ∧
    (∀ x y z : Dyadic, Dyadic.lt x y → Dyadic.lt y z → Dyadic.lt x z) ∧
    (∀ x : Dyadic, ¬ Dyadic.lt x x) ∧
    IsTrichotomous Dyadic.lt ∧
    IsDense Dyadic.lt ∧
    HasNoEndpoints Dyadic.lt :=
  ⟨Dyadic.ltRel_isProp,
   fun _ _ _ ↦ dyadics_trans,
   dyadics_irrefl,
   dyadics_trichotomous,
   dyadics_dense,
   dyadics_noEndpoints⟩

/-- Concrete intended-domain sanity checks on `Dyadic` (`-1/4 ≺ 0 ≺ 1/4` and distinctness via
`instDecidableEqDyadic`, plus `Dyadic.ltRelTrans`). -/
theorem dyadics_benchmark_examples :
    Dyadic.lt (.left (.right .middle)) .middle ∧
    Dyadic.lt .middle (.right (.left .middle)) ∧
    Dyadic.lt (.left (.right .middle)) (.right (.left .middle)) ∧
    Dyadic.left (.right .middle) ≠ Dyadic.right (.left .middle) := by
  have h1 : Dyadic.lt (.left (.right .middle)) .middle := by decide
  have h2 : Dyadic.lt .middle (.right (.left .middle)) := by decide
  have hr : Dyadic.ltRel (.left (.right .middle)) (.right (.left .middle)) :=
    Dyadic.ltRelTrans (Dyadic.ltRelOfLt _ _ h1) (Dyadic.ltRelOfLt _ _ h2)
  have hne : Dyadic.left (.right .middle) ≠ Dyadic.right (.left .middle) := by decide
  exact ⟨h1, h2, Dyadic.lt_of_ltRel hr, hne⟩

end
end Papers.arxiv_2407_06956
