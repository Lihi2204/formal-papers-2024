module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley G. Lautenschlaeger, Thaísa
   Tamusiunas, "Globalization of Partial Actions of Ordered Groupoids on Rings",
   arXiv:2402.16758, https://arxiv.org/abs/2402.16758. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16758.InverseSemigroupSkewRing
public import Papers.arxiv_2402_16758.MoritaEquivalence

/-!
# Globalization and Morita Theory for Partial Inverse Semigroup Actions

Formalizes the sound results on globalizations of partial inverse semigroup actions on rings in
Subsection 5.2 of Lautenschlaeger and Tamusiunas (`arXiv:2402.16758`), together with
standard-Lean-axioms disproofs of the universal existence direction of Theorem 5.10 and of the
Morita-equivalence claim in Theorem 5.11:
- **Necessity of unitality** (`isUnital_of_isISGlobalization`): every preunital partial action of
  an inverse semigroup $S$ on a ring $A$ admitting an inverse-semigroup globalization is unital.
- **Uniqueness up to equivalence** (`isActionEquiv_of_isISGlobalization`): any two globalizations
  of a preunital partial inverse semigroup action are equivalent (`ISActionEquiv`).
- **Refutation of universal globalization existence**
  (`not_forall_exists_isISGlobalization_iff_isUnital`) and joint non-vacuity witness
  (`nonvacuous_isISGlobalization_hypotheses`): on a 6-element finite inverse semigroup $S$ acting
  on $\mathbb{Z}$, a unital partial action need not admit any globalization because order
  monotonicity $B_u \subseteq B_e$ across $u < e$ in $E(S)$ conflicts with the strict range-sum
  condition $B_e = \sum_{t t^* = e} \beta_t(\varphi_{t^* t}(A_{t^* t}))$.
- **Refutation of skew inverse semigroup ring Morita equivalence**
  (`not_forall_moritaEquiv_partialSkewInverseSemigroupRing`) and joint non-vacuity witness
  (`nonvacuous_skewInverseSemigroupMorita_hypotheses`): on the same 6-element inverse semigroup
  $S$ (with finite $E(S)$) acting on $A = B = \mathbb{F}_2 \times \mathbb{F}_2$, there exist a
  unital partial action $\alpha$ and a globalization $\beta$ (with literal subset inclusions
  $\varphi_e : A_e \hookrightarrow B_e$) such that $A \ltimes_\alpha S \cong \mathbb{F}_2 \times
  \mathbb{F}_2$ whereas $B \ltimes_\beta S \cong M_2(\mathbb{F}_2)$, whose categories of unital
  torsion-free left modules are not equivalent.

## Main declarations
- `Papers.arxiv_2402_16758.isUnital_of_isISGlobalization`
- `Papers.arxiv_2402_16758.isActionEquiv_of_isISGlobalization`
- `Papers.arxiv_2402_16758.not_forall_exists_isISGlobalization_iff_isUnital`
- `Papers.arxiv_2402_16758.nonvacuous_isISGlobalization_hypotheses`
- `Papers.arxiv_2402_16758.not_forall_moritaEquiv_partialSkewInverseSemigroupRing`
- `Papers.arxiv_2402_16758.nonvacuous_skewInverseSemigroupMorita_hypotheses`

## Source correspondence
- `main.tex` (`arXiv:2402.16758`):
  - Subsection 5.2, Theorem 5.10 (unlabeled theorem, lines 812–830):
    - Sound necessity & uniqueness claims: `isUnital_of_isISGlobalization`,
      `isActionEquiv_of_isISGlobalization`.
    - Refuted existence claim: `not_forall_exists_isISGlobalization_iff_isUnital`,
      `nonvacuous_isISGlobalization_hypotheses`.
  - Subsection 5.2, Theorem 5.11 (unlabeled theorem, lines 834–836):
    - Refuted Morita-equivalence claim:
      `not_forall_moritaEquiv_partialSkewInverseSemigroupRing`,
      `nonvacuous_skewInverseSemigroupMorita_hypotheses`.

## Formalization Notes
- Theorem 5.10 (`main.tex:812–830`) Deduces existence of an inverse-semigroup globalization from
  Theorem 4.7 via the ESN translation; the existence direction inherits the
  order-monotonicity obstruction across $u < e$ in $E(S)$
  (`not_forall_exists_isISGlobalization_iff_isUnital`). Necessity and uniqueness up to
  `ISActionEquiv` hold unconditionally.
- Theorem 5.11 (`main.tex:834–836`) asserts that $A \ltimes_\alpha S$ and $B \ltimes_\beta S$ are
  Morita equivalent when $\alpha$ is unital, $E(S)$ is finite, and $\beta$ is the globalization of
  $\alpha$, appealing to the argument of Theorem 5.2. Even when a
  genuine globalization $\beta$ exists with literal subset inclusions $\varphi_e$, quotienting
  $B \ltimes_\beta S$ by $b \delta_u - b \delta_e$ ($u < e$) identifies matrix diagonal units that
  remain orthogonal in $A \ltimes_\alpha S$ (`A_u = 0`), collapsing two blocks of
  $A \ltimes_\alpha S \cong \mathbb{F}_2 \times \mathbb{F}_2$ into the single simple block
  $B \ltimes_\beta S \cong M_2(\mathbb{F}_2)$
  (`not_forall_moritaEquiv_partialSkewInverseSemigroupRing`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2402_16758

open CategoryTheory CategoryTheory.PartialGroupoid InverseSemigroup PartialInverseSemigroupAction

universe u v w₁ w₂

/-! ### 1. Necessity of Unitality and Uniqueness of Inverse Semigroup Globalizations -/

section GlobalizationTheorems

attribute [local instance] naturalPartialOrder

/-- If a preunital partial action $\alpha$ of an inverse semigroup $S$ on a ring $A$ admits a
globalization, then $\alpha$ is unital. -/
theorem isUnital_of_isISGlobalization {S : Type u} [InverseSemigroup S]
    {A : Type v} [NonUnitalRing A] {α : PartialInverseSemigroupAction S A}
    (hp : α.IsPreunital) {B : Type w₁} [NonUnitalRing B]
    {β : PartialInverseSemigroupAction S B} (hglob : IsISGlobalization S α B β) :
    α.IsUnital := by
  obtain ⟨hmin⟩ := (isISGlobalization_iff_isMinimalGlobalization α β).mp hglob
  exact (isUnital_toPartialOrderedAction_iff α).mp
    (isUnital_of_isMinimalGlobalization
      (ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid
      ((isPreunital_toPartialOrderedAction_iff α).mpr hp) hmin)

/-- Any two globalizations of a preunital partial action $\alpha$ of an inverse semigroup $S$ on a
ring $A$ are equivalent (`ISActionEquiv`). -/
theorem isActionEquiv_of_isISGlobalization {S : Type u} [InverseSemigroup S]
    {A : Type v} [NonUnitalRing A] {α : PartialInverseSemigroupAction S A}
    (hp : α.IsPreunital) {B₁ : Type w₁} [NonUnitalRing B₁]
    {β₁ : PartialInverseSemigroupAction S B₁} (h₁ : IsISGlobalization S α B₁ β₁)
    {B₂ : Type w₂} [NonUnitalRing B₂]
    {β₂ : PartialInverseSemigroupAction S B₂} (h₂ : IsISGlobalization S α B₂ β₂) :
    ISActionEquiv β₁ β₂ := by
  obtain ⟨hmin₁⟩ := (isISGlobalization_iff_isMinimalGlobalization α β₁).mp h₁
  obtain ⟨hmin₂⟩ := (isISGlobalization_iff_isMinimalGlobalization α β₂).mp h₂
  exact (isActionEquiv_iff_poActionEquiv β₁ β₂).mpr
    (poActionEquiv_of_isMinimalGlobalization
      (ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid
      ((isPreunital_toPartialOrderedAction_iff α).mpr hp) hmin₁ hmin₂)

end GlobalizationTheorems

/-! ### 2. Shared 6-Element Finite Inverse Semigroup -/

section CounterSemigroup

/-- Six-element inverse subsemigroup of $\mathcal{I}(\{1, 2, 3\})$ consisting of $\emptyset$,
$\mathrm{id}_{\{1\}}$, $\mathrm{id}_{\{2\}}$, $\mathrm{id}_{\{2, 3\}}$, $(1 \mapsto 2)$, and
$(2 \mapsto 1)$. -/
private inductive ISCounterS : Type
  | zero | idD | idU | idE | morK | morKStar
  deriving DecidableEq

private instance instFintypeISCounterS : Fintype ISCounterS :=
  ⟨{.zero, .idD, .idU, .idE, .morK, .morKStar}, fun x ↦ by cases x <;> simp⟩

private def isCounterMul : ISCounterS → ISCounterS → ISCounterS
  | .idD, .idD => .idD
  | .idD, .morKStar => .morKStar
  | .idU, .idU => .idU
  | .idU, .idE => .idU
  | .idU, .morK => .morK
  | .idE, .idU => .idU
  | .idE, .idE => .idE
  | .idE, .morK => .morK
  | .morK, .idD => .morK
  | .morK, .morKStar => .idU
  | .morKStar, .idU => .morKStar
  | .morKStar, .idE => .morKStar
  | .morKStar, .morK => .idD
  | _, _ => .zero

private def isCounterStar : ISCounterS → ISCounterS
  | .zero => .zero
  | .idD => .idD
  | .idU => .idU
  | .idE => .idE
  | .morK => .morKStar
  | .morKStar => .morK

private instance instInverseSemigroupISCounterS : InverseSemigroup ISCounterS where
  mul := isCounterMul
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  star := isCounterStar
  star_involutive a := by cases a <;> rfl
  star_mul a b := by cases a <;> cases b <;> rfl
  mul_star_mul_self a := by cases a <;> rfl
  comm_of_idempotent {e f} he hf := by
    change isCounterMul e e = e at he
    change isCounterMul f f = f at hf
    cases e <;> cases f <;>
      first | rfl | exact absurd he (by decide) | exact absurd hf (by decide)

@[simp] private lemma isCounterS_mul_def (a b : ISCounterS) :
    a * b = isCounterMul a b := rfl

@[simp] private lemma isCounterS_star_def (a : ISCounterS) :
    star a = isCounterStar a := rfl

private instance instFintypeISCounterIdempotents : Fintype (idempotents ISCounterS) :=
  ⟨{⟨.zero, rfl⟩, ⟨.idD, rfl⟩, ⟨.idU, rfl⟩, ⟨.idE, rfl⟩}, fun ⟨x, hx⟩ ↦ by
    change isCounterMul x x = x at hx
    cases x <;> first | (simp; done) | exact absurd hx (by decide)⟩

private lemma isCounter_naturalLE_cases {s t : ISCounterS} (h : NaturalLE s t) :
    s = .zero ∨ s = t ∨ (s = .idU ∧ t = .idE) := by
  have heq := naturalLE_iff.mp h
  cases s <;> cases t <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
      exact Or.inr (Or.inr ⟨rfl, rfl⟩) | cases heq

end CounterSemigroup

/-! ### 3. Disproof of Universal Globalization Existence (Theorem 5.10) -/

section CounterexampleExistence

private def exISCarrier : ISCounterS → NonUnitalSubring ℤ
  | .idD => ⊤
  | .zero | .idU | .idE | .morK | .morKStar => ⊥

private def exISAct : ∀ s : ISCounterS, exISCarrier (star s) ≃+* exISCarrier s
  | .idD => RingEquiv.refl (⊤ : NonUnitalSubring ℤ)
  | .zero | .idU | .idE | .morK | .morKStar => RingEquiv.refl (⊥ : NonUnitalSubring ℤ)

private def exISAction : PartialInverseSemigroupAction ISCounterS ℤ where
  carrier := exISCarrier
  act := exISAct
  mul_star_ideal s x a ha := by
    cases s with
    | idD | morKStar => exact ⟨trivial, trivial⟩
    | zero | idU | idE | morK =>
      have ha0 : a = 0 := NonUnitalSubring.mem_bot.mp ha
      subst ha0; simp
  le_mul_star s := by
    cases s with
    | idD => exact le_rfl
    | zero | idU | idE | morK | morKStar => exact bot_le
  ideal_mul_star s x a _ ha := by
    cases s with
    | idD => exact ⟨trivial, trivial⟩
    | zero | idU | idE | morK | morKStar =>
      have ha0 : a = 0 := NonUnitalSubring.mem_bot.mp ha
      subst ha0; simp
  iSup_idempotents := eq_top_iff.mpr fun _ _ ↦ by
    have h1 : (exISCarrier .idD).toAddSubgroup ≤
        ⨆ (e : ISCounterS) (_ : e ∈ idempotents ISCounterS), (exISCarrier e).toAddSubgroup :=
      le_iSup₂_of_le .idD (show (.idD : ISCounterS) ∈ idempotents ISCounterS from rfl) le_rfl
    exact h1 trivial
  image_inf_eq s t := by
    ext y
    cases s with
    | idD =>
      cases t with
      | idD =>
        constructor
        · rintro ⟨_, _, rfl⟩; exact ⟨trivial, trivial⟩
        · intro _; exact ⟨⟨y, trivial⟩, trivial, rfl⟩
      | zero | idU | idE | morK | morKStar =>
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hx0 : x.1 = 0 := NonUnitalSubring.mem_bot.mp hx
          change x.1 ∈ _ ∧ x.1 ∈ _
          rw [hx0]
          exact ⟨(exISCarrier .idD).zero_mem, (exISCarrier _).zero_mem⟩
        · rintro ⟨_, hy2⟩
          have hy0 : y = 0 := NonUnitalSubring.mem_bot.mp hy2
          subst hy0
          exact ⟨0, Set.mem_ofPred.mpr (zero_mem _), rfl⟩
    | zero | idU | idE | morK | morKStar =>
      constructor
      · rintro ⟨x, _, rfl⟩
        have hx0 : x.1 = 0 := NonUnitalSubring.mem_bot.mp x.2
        change x.1 ∈ _ ∧ x.1 ∈ _
        rw [hx0]
        exact ⟨zero_mem _, zero_mem _⟩
      · rintro ⟨hy1, _⟩
        have hy0 : y = 0 := NonUnitalSubring.mem_bot.mp hy1
        subst hy0
        exact ⟨0, Set.mem_ofPred.mpr (zero_mem _), rfl⟩
  act_comp {s t _} _ _ _ := by
    cases s <;> cases t <;> rfl

private lemma exISAction_isUnital : exISAction.IsUnital := fun s ↦ by
  cases s with
  | idD => exact ⟨1, trivial, fun a _ ↦ ⟨one_mul a, mul_one a⟩⟩
  | zero | idU | idE | morK | morKStar =>
    refine ⟨0, (exISAction.carrier _).zero_mem, fun a ha ↦ ?_⟩
    have ha0 : a = 0 := NonUnitalSubring.mem_bot.mp ha
    subst ha0
    exact ⟨zero_mul 0, mul_zero 0⟩

private lemma not_isISGlobalization_exISAction (B : Type*) [NonUnitalRing B]
    (β : PartialInverseSemigroupAction ISCounterS B) :
    ¬ IsISGlobalization ISCounterS exISAction B β := by
  rintro ⟨hglob, φ, hinj, _, _, _, hspan⟩
  have hcar_idE : ∀ z : B, z ∈ β.carrier .idE → z = 0 := by
    intro z hz
    change z ∈ (β.carrier .idE).toAddSubgroup at hz
    rw [hspan .idE] at hz
    induction hz using AddSubgroup.closure_induction with
    | mem b hb =>
      obtain ⟨t, ht, d, rfl⟩ := hb
      have ht_eq : t = .idE := by cases t <;> first | rfl | nomatch ht
      subst ht_eq
      have hd0 : d = 0 := Subtype.ext (NonUnitalSubring.mem_bot.mp d.2)
      subst hd0
      have hφ0 :
          (φ ⟨star ISCounterS.idE * ISCounterS.idE,
              star_mul_self_mem_idempotents ISCounterS.idE⟩ 0).1 = 0 :=
        congrArg Subtype.val (map_zero _)
      exact (β.actVal_congr hφ0 _ (β.carrier (star .idE)).zero_mem).trans (β.actVal_zero .idE)
    | zero => rfl
    | add _ _ _ _ ih₁ ih₂ => rw [ih₁, ih₂, add_zero]
    | neg _ _ ih => rw [ih, neg_zero]
  have hcar_idU : ∀ z : B, z ∈ β.carrier .idU → z = 0 := fun z hz ↦
    hcar_idE z (β.carrier_mono (naturalLE_iff.mpr rfl) hz)
  let ed : idempotents ISCounterS := ⟨.idD, rfl⟩
  let x := φ ed ⟨1, trivial⟩
  have hx_ne : x.1 ≠ 0 := by
    intro hx0
    have hsub : x = 0 := Subtype.ext hx0
    rw [← map_zero (φ ed)] at hsub
    exact one_ne_zero (congrArg Subtype.val (hinj ed hsub))
  have hx_starK : x.1 ∈ β.carrier (star .morK) := by
    have hm : x.1 ∈ β.carrier .idD := x.2
    have hgk : β.carrier .morKStar = β.carrier .idD := hglob .morKStar
    exact hgk.symm ▸ hm
  let y := β.actVal .morK x.1 hx_starK
  have hy_morK : y ∈ β.carrier .morK := β.actVal_mem .morK x.1 hx_starK
  have hy0 : y = 0 := hcar_idU y ((hglob .morK) ▸ hy_morK)
  have hx_back : x.1 = 0 := by
    have h1 := (β.actVal_star_actVal .morK x.1 hx_starK).symm
    exact h1.trans ((β.actVal_congr hy0 _ (β.carrier (star (star .morK))).zero_mem).trans
      (β.actVal_zero (star .morK)))
  exact hx_ne hx_back

/-- Non-vacuity witness for the hypotheses of globalization of partial inverse semigroup actions:
there exist a finite nontrivial inverse semigroup $S$, a nontrivial commutative ring $A$, and a
preunital, unital partial action $\alpha$ of $S$ on $A$. -/
theorem nonvacuous_isISGlobalization_hypotheses :
    ∃ (S : Type) (_ : Fintype S) (_ : Nontrivial S) (_ : InverseSemigroup S)
      (A : Type) (_ : CommRing A) (_ : Nontrivial A)
      (α : PartialInverseSemigroupAction S A),
      α.IsPreunital ∧ α.IsUnital := by
  have hNontrivS : Nontrivial ISCounterS := ⟨⟨.zero, .idD, by decide⟩⟩
  exact ⟨ISCounterS, inferInstance, hNontrivS, inferInstance, ℤ, inferInstance, inferInstance,
    exISAction, exISAction_isUnital.toIsPreunital, exISAction_isUnital⟩

/-- Disproof of universal inverse-semigroup globalization existence: it is not the case that every
unital (hence preunital) partial action of a finite inverse semigroup on a commutative ring admits
an inverse-semigroup globalization. -/
theorem not_forall_exists_isISGlobalization_iff_isUnital :
    ¬ (∀ (S : Type) [InverseSemigroup S] (A : Type) [NonUnitalRing A]
        (α : PartialInverseSemigroupAction S A),
        α.IsPreunital →
        ((∃ (B : Type) (_ : NonUnitalRing B) (β : PartialInverseSemigroupAction S B),
          IsISGlobalization S α B β) ↔ α.IsUnital)) := by
  intro hall
  have hiff := hall ISCounterS ℤ exISAction exISAction_isUnital.toIsPreunital
  obtain ⟨B, _, β, hglob⟩ := hiff.mpr exISAction_isUnital
  exact not_isISGlobalization_exISAction B β hglob

end CounterexampleExistence

/-! ### 4. Disproof of Skew Inverse Semigroup Ring Morita Equivalence (Theorem 5.11) -/

section CounterexampleMorita

/-- Two-element field $\mathbb{F}_2 = \{0, 1\}$. -/
private inductive F2 : Type
  | z | o
  deriving DecidableEq

private instance instFintypeF2 : Fintype F2 :=
  ⟨{.z, .o}, fun x ↦ by cases x <;> simp⟩

private def f2Add : F2 → F2 → F2
  | .z, x => x
  | x, .z => x
  | .o, .o => .z

private def f2Mul : F2 → F2 → F2
  | .o, .o => .o
  | _, _ => .z

private instance : Zero F2 := ⟨.z⟩
private instance : One F2 := ⟨.o⟩
private instance : Add F2 := ⟨f2Add⟩
private instance : Neg F2 := ⟨id⟩
private instance : Mul F2 := ⟨f2Mul⟩

private instance instCommRingF2 : CommRing F2 where
  zero := .z
  one := .o
  add := f2Add
  neg x := x
  mul := f2Mul
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl

private lemma f2_z_eq_zero : F2.z = 0 := rfl
@[simp] private lemma f2Add_eq (a b : F2) : f2Add a b = a + b := rfl
@[simp] private lemma f2Mul_eq (a b : F2) : f2Mul a b = a * b := rfl

private instance instNontrivialF2 : Nontrivial F2 := ⟨⟨.z, .o, by decide⟩⟩

private lemma f2_add_self (x : F2) : x + x = 0 := by cases x <;> rfl

/-- $2 \times 2$ matrix ring $M_2(\mathbb{F}_2)$. -/
@[ext] private structure Mat2F2 : Type where
  m11 : F2
  m12 : F2
  m21 : F2
  m22 : F2
  deriving DecidableEq

private def mat2Add (A B : Mat2F2) : Mat2F2 :=
  ⟨A.m11 + B.m11, A.m12 + B.m12, A.m21 + B.m21, A.m22 + B.m22⟩

private def mat2Mul (A B : Mat2F2) : Mat2F2 :=
  ⟨A.m11 * B.m11 + A.m12 * B.m21, A.m11 * B.m12 + A.m12 * B.m22,
   A.m21 * B.m11 + A.m22 * B.m21, A.m21 * B.m12 + A.m22 * B.m22⟩

private instance : Zero Mat2F2 := ⟨⟨0, 0, 0, 0⟩⟩
private instance : Add Mat2F2 := ⟨mat2Add⟩
private instance : Neg Mat2F2 := ⟨id⟩
private instance : Mul Mat2F2 := ⟨mat2Mul⟩

private instance instNonUnitalRingMat2F2 : NonUnitalRing Mat2F2 where
  zero := ⟨0, 0, 0, 0⟩
  add := mat2Add
  neg A := A
  mul := mat2Mul
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc A B C := by ext <;> exact add_assoc _ _ _
  zero_add A := by ext <;> exact zero_add _
  add_zero A := by ext <;> exact add_zero _
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel A := by ext <;> exact f2_add_self _
  add_comm A B := by ext <;> exact add_comm _ _
  mul_assoc A B C := by
    ext <;> dsimp only [HMul.hMul, Mul.mul, mat2Mul, HAdd.hAdd, Add.add, mat2Add] <;>
      simp only [f2Mul_eq, f2Add_eq] <;> ring
  zero_mul A := by
    ext <;> dsimp only [HMul.hMul, Mul.mul, mat2Mul, OfNat.ofNat, Zero.zero] <;>
      simp only [f2Mul_eq, f2_z_eq_zero] <;> ring
  mul_zero A := by
    ext <;> dsimp only [HMul.hMul, Mul.mul, mat2Mul, OfNat.ofNat, Zero.zero] <;>
      simp only [f2Mul_eq, f2_z_eq_zero] <;> ring
  left_distrib A B C := by
    ext <;> dsimp only [HMul.hMul, Mul.mul, mat2Mul, HAdd.hAdd, Add.add, mat2Add] <;>
      simp only [f2Mul_eq, f2Add_eq] <;> ring
  right_distrib A B C := by
    ext <;> dsimp only [HMul.hMul, Mul.mul, mat2Mul, HAdd.hAdd, Add.add, mat2Add] <;>
      simp only [f2Mul_eq, f2Add_eq] <;> ring

@[simp] private lemma mat2_zero_m11 : (0 : Mat2F2).m11 = 0 := rfl
@[simp] private lemma mat2_zero_m12 : (0 : Mat2F2).m12 = 0 := rfl
@[simp] private lemma mat2_zero_m21 : (0 : Mat2F2).m21 = 0 := rfl
@[simp] private lemma mat2_zero_m22 : (0 : Mat2F2).m22 = 0 := rfl
@[simp] private lemma mat2_add_m11 (A B : Mat2F2) : (A + B).m11 = A.m11 + B.m11 := rfl
@[simp] private lemma mat2_add_m12 (A B : Mat2F2) : (A + B).m12 = A.m12 + B.m12 := rfl
@[simp] private lemma mat2_add_m21 (A B : Mat2F2) : (A + B).m21 = A.m21 + B.m21 := rfl
@[simp] private lemma mat2_add_m22 (A B : Mat2F2) : (A + B).m22 = A.m22 + B.m22 := rfl
@[simp] private lemma mat2_mul_m11 (A B : Mat2F2) :
    (A * B).m11 = A.m11 * B.m11 + A.m12 * B.m21 := rfl
@[simp] private lemma mat2_mul_m12 (A B : Mat2F2) :
    (A * B).m12 = A.m11 * B.m12 + A.m12 * B.m22 := rfl
@[simp] private lemma mat2_mul_m21 (A B : Mat2F2) :
    (A * B).m21 = A.m21 * B.m11 + A.m22 * B.m21 := rfl
@[simp] private lemma mat2_mul_m22 (A B : Mat2F2) :
    (A * B).m22 = A.m21 * B.m12 + A.m22 * B.m22 := rfl

private def fstSubringF2 : NonUnitalSubring (F2 × F2) where
  carrier := {p | p.2 = 0}
  mul_mem' {a b} ha _ := by change a.2 * b.2 = 0; rw [ha, zero_mul]
  add_mem' {a b} ha hb := by change a.2 + b.2 = 0; rw [ha, hb, add_zero]
  zero_mem' := rfl
  neg_mem' {a} ha := ha

private def sndSubringF2 : NonUnitalSubring (F2 × F2) where
  carrier := {p | p.1 = 0}
  mul_mem' {a b} ha _ := by change a.1 * b.1 = 0; rw [ha, zero_mul]
  add_mem' {a b} ha hb := by change a.1 + b.1 = 0; rw [ha, hb, add_zero]
  zero_mem' := rfl
  neg_mem' {a} ha := ha

@[simp] private lemma mem_fstSubringF2_iff {p : F2 × F2} : p ∈ fstSubringF2 ↔ p.2 = 0 := Iff.rfl
@[simp] private lemma mem_sndSubringF2_iff {p : F2 × F2} : p ∈ sndSubringF2 ↔ p.1 = 0 := Iff.rfl

private def swapFstSnd : fstSubringF2 ≃+* sndSubringF2 where
  toFun x := ⟨(0, x.1.1), rfl⟩
  invFun y := ⟨(y.1.2, 0), rfl⟩
  left_inv x := Subtype.ext (Prod.ext rfl x.2.symm)
  right_inv y := Subtype.ext (Prod.ext y.2.symm rfl)
  map_mul' _ _ := Subtype.ext (Prod.ext (zero_mul 0).symm rfl)
  map_add' _ _ := Subtype.ext (Prod.ext (add_zero 0).symm rfl)

private def moritaAlphaCarrier : ISCounterS → NonUnitalSubring (F2 × F2)
  | .idD => fstSubringF2
  | .idE => sndSubringF2
  | .zero | .idU | .morK | .morKStar => ⊥

private def moritaAlphaAct : ∀ s : ISCounterS, moritaAlphaCarrier (star s) ≃+* moritaAlphaCarrier s
  | .idD => RingEquiv.refl fstSubringF2
  | .idE => RingEquiv.refl sndSubringF2
  | .zero | .idU | .morK | .morKStar => RingEquiv.refl (⊥ : NonUnitalSubring (F2 × F2))

private def moritaAlpha : PartialInverseSemigroupAction ISCounterS (F2 × F2) where
  carrier := moritaAlphaCarrier
  act := moritaAlphaAct
  mul_star_ideal s x a ha := by
    cases s with
    | idD | morKStar =>
      exact ⟨by change (x * a).2 = 0; rw [Prod.snd_mul, ha, mul_zero],
             by change (a * x).2 = 0; rw [Prod.snd_mul, ha, zero_mul]⟩
    | idE =>
      exact ⟨by change (x * a).1 = 0; rw [Prod.fst_mul, ha, mul_zero],
             by change (a * x).1 = 0; rw [Prod.fst_mul, ha, zero_mul]⟩
    | zero | idU | morK =>
      have ha0 : a = 0 := NonUnitalSubring.mem_bot.mp ha
      subst ha0; simp
  le_mul_star s := by
    cases s with
    | idD | idE => exact le_rfl
    | zero | idU | morK | morKStar => exact bot_le
  ideal_mul_star s x a hx ha := by
    cases s with
    | idD | idE =>
      exact ⟨(moritaAlphaCarrier _).mul_mem hx ha, (moritaAlphaCarrier _).mul_mem ha hx⟩
    | zero | idU | morK | morKStar =>
      have ha0 : a = 0 := NonUnitalSubring.mem_bot.mp ha
      subst ha0; simp
  iSup_idempotents := eq_top_iff.mpr fun ⟨x, y⟩ _ ↦ by
    have hxy : (x, y) = (x, 0) + (0, y) := Prod.ext (add_zero x).symm (zero_add y).symm
    have h1 : fstSubringF2.toAddSubgroup ≤
        ⨆ (e : ISCounterS) (_ : e ∈ idempotents ISCounterS),
          (moritaAlphaCarrier e).toAddSubgroup :=
      le_iSup₂_of_le .idD (show (.idD : ISCounterS) ∈ idempotents ISCounterS from rfl) le_rfl
    have h2 : sndSubringF2.toAddSubgroup ≤
        ⨆ (e : ISCounterS) (_ : e ∈ idempotents ISCounterS),
          (moritaAlphaCarrier e).toAddSubgroup :=
      le_iSup₂_of_le .idE (show (.idE : ISCounterS) ∈ idempotents ISCounterS from rfl) le_rfl
    rw [hxy]
    exact AddSubgroup.add_mem _ (h1 (rfl : (x, (0 : F2)).2 = 0))
      (h2 (rfl : ((0 : F2), y).1 = 0))
  image_inf_eq s t := by
    ext p
    cases s with
    | zero | idU | morK | morKStar =>
      constructor
      · rintro ⟨x, _, rfl⟩
        have hx0 : x.1 = 0 := NonUnitalSubring.mem_bot.mp x.2
        change x.1 ∈ _ ∧ x.1 ∈ _
        rw [hx0]
        exact ⟨zero_mem _, zero_mem _⟩
      · rintro ⟨hps, _⟩
        rw [NonUnitalSubring.mem_bot.mp hps]
        exact ⟨0, Set.mem_ofPred.mpr (zero_mem _), rfl⟩
    | idD =>
      constructor
      · rintro ⟨⟨⟨x1, x2⟩, hx⟩, hxt, rfl⟩
        change x2 = 0 at hx; subst hx
        refine ⟨rfl, ?_⟩
        cases t with
        | idD => exact rfl
        | idE => change x1 = 0 at hxt; subst hxt; exact zero_mem _
        | zero | idU | morK | morKStar => exact hxt
      · rintro ⟨hps, hpst⟩
        cases t with
        | idD => exact ⟨⟨p, hps⟩, hps, rfl⟩
        | idE =>
          rw [NonUnitalSubring.mem_bot.mp hpst]
          exact ⟨0, Set.mem_ofPred.mpr (zero_mem _), rfl⟩
        | zero | idU | morK | morKStar => exact ⟨⟨p, hps⟩, hpst, rfl⟩
    | idE =>
      constructor
      · rintro ⟨⟨⟨x1, x2⟩, hx⟩, hxt, rfl⟩
        change x1 = 0 at hx; subst hx
        refine ⟨rfl, ?_⟩
        cases t with
        | idE => exact rfl
        | idD => change x2 = 0 at hxt; subst hxt; exact zero_mem _
        | idU => exact hxt
        | zero | morK | morKStar =>
          have hx2 : x2 = 0 := congrArg Prod.snd (NonUnitalSubring.mem_bot.mp hxt)
          subst hx2
          exact zero_mem _
      · rintro ⟨hps, hpst⟩
        cases t with
        | idE => exact ⟨⟨p, hps⟩, hps, rfl⟩
        | idU => exact ⟨⟨p, hps⟩, hpst, rfl⟩
        | zero | idD | morK | morKStar =>
          rw [NonUnitalSubring.mem_bot.mp hpst]
          exact ⟨0, Set.mem_ofPred.mpr (zero_mem _), rfl⟩
  act_comp {s t _} _ _ _ := by
    cases s <;> cases t <;> rfl

private lemma moritaAlpha_isUnital : moritaAlpha.IsUnital := fun s ↦ by
  cases s with
  | idD =>
    refine ⟨(1, 0), rfl, fun ⟨x, y⟩ hy ↦ ?_⟩
    change y = 0 at hy; subst hy
    exact ⟨Prod.ext (one_mul x) (zero_mul 0), Prod.ext (mul_one x) (zero_mul 0)⟩
  | idE =>
    refine ⟨(0, 1), rfl, fun ⟨x, y⟩ hx ↦ ?_⟩
    change x = 0 at hx; subst hx
    exact ⟨Prod.ext (zero_mul 0) (one_mul y), Prod.ext (zero_mul 0) (mul_one y)⟩
  | zero | idU | morK | morKStar =>
    refine ⟨0, (moritaAlpha.carrier _).zero_mem, fun a ha ↦ ?_⟩
    have ha0 : a = 0 := NonUnitalSubring.mem_bot.mp ha
    subst ha0
    exact ⟨zero_mul 0, mul_zero 0⟩

private def moritaBetaCarrier : ISCounterS → NonUnitalSubring (F2 × F2)
  | .zero => ⊥
  | .idD | .morKStar => fstSubringF2
  | .idU | .idE | .morK => sndSubringF2

private def moritaBetaAct : ∀ s : ISCounterS, moritaBetaCarrier (star s) ≃+* moritaBetaCarrier s
  | .zero => RingEquiv.refl (⊥ : NonUnitalSubring (F2 × F2))
  | .idD => RingEquiv.refl fstSubringF2
  | .idU => RingEquiv.refl sndSubringF2
  | .idE => RingEquiv.refl sndSubringF2
  | .morK => swapFstSnd
  | .morKStar => swapFstSnd.symm

private def moritaBeta : PartialInverseSemigroupAction ISCounterS (F2 × F2) where
  carrier := moritaBetaCarrier
  act := moritaBetaAct
  mul_star_ideal s x a ha := by
    cases s with
    | zero =>
      have ha0 : a = 0 := NonUnitalSubring.mem_bot.mp ha
      subst ha0; simp
    | idD | morKStar =>
      exact ⟨by change (x * a).2 = 0; rw [Prod.snd_mul, ha, mul_zero],
             by change (a * x).2 = 0; rw [Prod.snd_mul, ha, zero_mul]⟩
    | idU | idE | morK =>
      exact ⟨by change (x * a).1 = 0; rw [Prod.fst_mul, ha, mul_zero],
             by change (a * x).1 = 0; rw [Prod.fst_mul, ha, zero_mul]⟩
  le_mul_star s := by cases s <;> exact le_rfl
  ideal_mul_star s x a hx ha := by
    cases s <;> exact ⟨(moritaBetaCarrier _).mul_mem hx ha, (moritaBetaCarrier _).mul_mem ha hx⟩
  iSup_idempotents := eq_top_iff.mpr fun ⟨x, y⟩ _ ↦ by
    have hxy : (x, y) = (x, 0) + (0, y) := Prod.ext (add_zero x).symm (zero_add y).symm
    have h1 : fstSubringF2.toAddSubgroup ≤
        ⨆ (e : ISCounterS) (_ : e ∈ idempotents ISCounterS),
          (moritaBetaCarrier e).toAddSubgroup :=
      le_iSup₂_of_le .idD (show (.idD : ISCounterS) ∈ idempotents ISCounterS from rfl) le_rfl
    have h2 : sndSubringF2.toAddSubgroup ≤
        ⨆ (e : ISCounterS) (_ : e ∈ idempotents ISCounterS),
          (moritaBetaCarrier e).toAddSubgroup :=
      le_iSup₂_of_le .idE (show (.idE : ISCounterS) ∈ idempotents ISCounterS from rfl) le_rfl
    rw [hxy]
    exact AddSubgroup.add_mem _ (h1 (rfl : (x, (0 : F2)).2 = 0))
      (h2 (rfl : ((0 : F2), y).1 = 0))
  image_inf_eq s t := by
    ext p
    cases s with
    | zero =>
      constructor
      · rintro ⟨x, _, rfl⟩
        have hx0 : x.1 = 0 := NonUnitalSubring.mem_bot.mp x.2
        change x.1 ∈ _ ∧ x.1 ∈ _
        rw [hx0]
        exact ⟨zero_mem _, zero_mem _⟩
      · rintro ⟨hps, _⟩
        rw [NonUnitalSubring.mem_bot.mp hps]
        exact ⟨0, Set.mem_ofPred.mpr (zero_mem _), rfl⟩
    | idD =>
      constructor
      · rintro ⟨⟨⟨x1, x2⟩, hx⟩, hxt, rfl⟩
        change x2 = 0 at hx; subst hx
        refine ⟨rfl, ?_⟩
        cases t with
        | idD | morKStar => exact rfl
        | zero => exact hxt
        | idU | idE | morK => change x1 = 0 at hxt; subst hxt; exact zero_mem _
      · rintro ⟨hps, hpst⟩
        cases t with
        | idD | morKStar => exact ⟨⟨p, hps⟩, hps, rfl⟩
        | zero | idU | idE | morK =>
          rw [NonUnitalSubring.mem_bot.mp hpst]
          exact ⟨0, Set.mem_ofPred.mpr (zero_mem _), rfl⟩
    | idU | idE =>
      constructor
      · rintro ⟨⟨⟨x1, x2⟩, hx⟩, hxt, rfl⟩
        change x1 = 0 at hx; subst hx
        refine ⟨rfl, ?_⟩
        cases t with
        | idU | idE | morK => exact rfl
        | zero => exact hxt
        | idD | morKStar => change x2 = 0 at hxt; subst hxt; exact zero_mem _
      · rintro ⟨hps, hpst⟩
        cases t with
        | idU | idE | morK => exact ⟨⟨p, hps⟩, hps, rfl⟩
        | zero | idD | morKStar =>
          rw [NonUnitalSubring.mem_bot.mp hpst]
          exact ⟨0, Set.mem_ofPred.mpr (zero_mem _), rfl⟩
    | morK =>
      constructor
      · rintro ⟨⟨⟨x1, x2⟩, hx⟩, hxt, rfl⟩
        change x2 = 0 at hx; subst hx
        refine ⟨rfl, ?_⟩
        cases t with
        | idD | morKStar => exact rfl
        | zero =>
          have hx1 : x1 = 0 := congrArg Prod.fst (NonUnitalSubring.mem_bot.mp hxt)
          subst hx1; exact zero_mem _
        | idU | idE | morK => change x1 = 0 at hxt; subst hxt; exact zero_mem _
      · rintro ⟨hps, hpst⟩
        rcases p with ⟨p1, p2⟩
        change p1 = 0 at hps; subst hps
        cases t with
        | idD | morKStar => exact ⟨⟨(p2, 0), rfl⟩, rfl, rfl⟩
        | zero | idU | idE | morK =>
          have hp2 : p2 = 0 := congrArg Prod.snd (NonUnitalSubring.mem_bot.mp hpst)
          subst hp2
          exact ⟨0, Set.mem_ofPred.mpr (zero_mem _), rfl⟩
    | morKStar =>
      constructor
      · rintro ⟨⟨⟨x1, x2⟩, hx⟩, hxt, rfl⟩
        change x1 = 0 at hx; subst hx
        refine ⟨rfl, ?_⟩
        cases t with
        | idU | idE | morK => exact rfl
        | zero =>
          have hx2 : x2 = 0 := congrArg Prod.snd (NonUnitalSubring.mem_bot.mp hxt)
          subst hx2; exact zero_mem _
        | idD | morKStar => change x2 = 0 at hxt; subst hxt; exact zero_mem _
      · rintro ⟨hps, hpst⟩
        rcases p with ⟨p1, p2⟩
        change p2 = 0 at hps; subst hps
        cases t with
        | idU | idE | morK => exact ⟨⟨(0, p1), rfl⟩, rfl, rfl⟩
        | zero | idD | morKStar =>
          have hp1 : p1 = 0 := congrArg Prod.fst (NonUnitalSubring.mem_bot.mp hpst)
          subst hp1
          exact ⟨0, Set.mem_ofPred.mpr (zero_mem _), rfl⟩
  act_comp {s t a} _ _ hast := by
    rcases a with ⟨a1, a2⟩
    cases s <;> cases t <;>
      first
      | rfl
      | exact Prod.ext hast.symm rfl
      | exact Prod.ext rfl hast.symm
      | (have ha0 : (a1, a2) = 0 := NonUnitalSubring.mem_bot.mp hast
         injection ha0 with h1 h2; subst h1 h2; rfl)

private lemma moritaBeta_isGlobal : moritaBeta.IsGlobal := fun s ↦ by cases s <;> rfl

private lemma moritaAlpha_le_beta (s : ISCounterS) :
    moritaAlpha.carrier s ≤ moritaBeta.carrier s := by
  cases s with
  | idD | idE => exact le_rfl
  | zero | idU | morK | morKStar => exact bot_le

private def moritaIncHom (e : idempotents ISCounterS) :
    moritaAlpha.carrier e.1 →ₙ+* moritaBeta.carrier e.1 where
  toFun a := ⟨a.1, moritaAlpha_le_beta e.1 a.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private lemma moritaIncHom_injective (e : idempotents ISCounterS) :
    Function.Injective (moritaIncHom e) :=
  fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : moritaBeta.carrier e.1 → F2 × F2) h)

private lemma moritaBeta_isISGlobalization :
    IsISGlobalization ISCounterS moritaAlpha (F2 × F2) moritaBeta := by
  refine ⟨moritaBeta_isGlobal, moritaIncHom, moritaIncHom_injective, ?_, ?_, ?_, ?_⟩
  · rintro ⟨e, he⟩ b a
    cases e with
    | idD | idE =>
      exact ⟨⟨⟨(b * moritaIncHom ⟨_, he⟩ a).1, (b * moritaIncHom ⟨_, he⟩ a).2⟩, rfl⟩,
             ⟨⟨(moritaIncHom ⟨_, he⟩ a * b).1, (moritaIncHom ⟨_, he⟩ a * b).2⟩, rfl⟩⟩
    | zero | idU =>
      have ha0 : a = 0 := Subtype.ext (NonUnitalSubring.mem_bot.mp a.2)
      subst ha0
      exact ⟨⟨0, by rw [map_zero, mul_zero]⟩, ⟨0, by rw [map_zero, zero_mul]⟩⟩
    | morK | morKStar =>
      change isCounterMul _ _ = _ at he; exact absurd he (by decide)
  · intro s
    ext ⟨b, hb⟩
    cases s with
    | zero | idU | morK =>
      constructor
      · rintro ⟨a, ha, hφ⟩
        have ha0 : a.1 = 0 := NonUnitalSubring.mem_bot.mp ha
        have hb0 : b = 0 := (congrArg Subtype.val hφ).symm.trans ha0
        subst hb0
        exact ⟨⟨0, Subtype.ext rfl⟩, ⟨0, moritaBeta.actVal_zero _⟩⟩
      · rintro ⟨⟨a, hφ⟩, _⟩
        have ha0 : a.1 = 0 := NonUnitalSubring.mem_bot.mp a.2
        have hb0 : b = 0 := (congrArg Subtype.val hφ).symm.trans ha0
        subst hb0
        exact ⟨0, Set.mem_ofPred.mpr (zero_mem _), Subtype.ext rfl⟩
    | idD | idE =>
      constructor
      · rintro ⟨a, _, hφ⟩
        exact ⟨⟨a, hφ⟩, ⟨a, congrArg Subtype.val hφ⟩⟩
      · rintro ⟨⟨a, hφ⟩, _⟩
        exact ⟨a, Set.mem_ofPred.mpr a.2, hφ⟩
    | morKStar =>
      constructor
      · rintro ⟨a, ha, hφ⟩
        have ha0 : a.1 = 0 := NonUnitalSubring.mem_bot.mp ha
        have hb0 : b = 0 := (congrArg Subtype.val hφ).symm.trans ha0
        subst hb0
        exact ⟨⟨0, Subtype.ext rfl⟩, ⟨0, moritaBeta.actVal_zero _⟩⟩
      · rintro ⟨_, ⟨d, hd_eq⟩⟩
        have hd0 : d.1 = 0 := NonUnitalSubring.mem_bot.mp d.2
        have hb0 : b = 0 := hd_eq.symm.trans
          ((moritaBeta.actVal_congr (s := .morKStar) hd0 _
              (moritaBeta.carrier .morK).zero_mem).trans
            (moritaBeta.actVal_zero .morKStar))
        subst hb0
        exact ⟨0, Set.mem_ofPred.mpr (zero_mem _), Subtype.ext rfl⟩
  · intro s a ha
    cases s with
    | idD | idE => rfl
    | zero | idU | morK | morKStar =>
      have ha0 : a = 0 := NonUnitalSubring.mem_bot.mp ha
      subst ha0
      exact moritaBeta.actVal_zero _
  · intro s
    apply le_antisymm
    · intro b hb
      cases s with
      | zero =>
        have hb0 : b = 0 := NonUnitalSubring.mem_bot.mp hb
        subst hb0
        exact AddSubgroup.zero_mem _
      | idD | morKStar =>
        exact AddSubgroup.subset_closure ⟨.idD, rfl, ⟨b, hb⟩, rfl⟩
      | idE =>
        exact AddSubgroup.subset_closure ⟨.idE, rfl, ⟨b, hb⟩, rfl⟩
      | idU | morK =>
        rcases b with ⟨b1, b2⟩
        change b1 = 0 at hb; subst hb
        exact AddSubgroup.subset_closure ⟨.morK, rfl, ⟨(b2, 0), rfl⟩, rfl⟩
    · refine (AddSubgroup.closure_le _).mpr ?_
      rintro b ⟨t, ht, d, rfl⟩
      rw [moritaBeta_isGlobal s, ← ht, ← moritaBeta_isGlobal t]
      exact moritaBeta.actVal_mem t _ _

/-! #### Isomorphisms $A \ltimes_\alpha S \cong \mathbb{F}_2 \times \mathbb{F}_2$ and
$B \ltimes_\beta S \cong M_2(\mathbb{F}_2)$ -/

private def smulF2 {G : Type*} [AddCommGroup G] (c : F2) (g : G) : G :=
  if c = .o then g else 0

private lemma smulF2_add {G : Type*} [AddCommGroup G] {g : G} (hg : g + g = 0) (c₁ c₂ : F2) :
    smulF2 (c₁ + c₂) g = smulF2 c₁ g + smulF2 c₂ g := by
  cases c₁ <;> cases c₂
  · change smulF2 .z g = smulF2 .z g + smulF2 .z g; simp [smulF2]
  · change smulF2 .o g = smulF2 .z g + smulF2 .o g; simp [smulF2]
  · change smulF2 .o g = smulF2 .o g + smulF2 .z g; simp [smulF2]
  · change smulF2 .z g = smulF2 .o g + smulF2 .o g; simp [smulF2, hg]

private noncomputable def r1Proj
    (hloc : ∀ x : ISCounterS, PartialGroupoidAction.HasLocalUnits (moritaAlpha.carrier x)) :
    PartialSkewInverseSemigroupRing ISCounterS moritaAlpha hloc →ₙ+* (F2 × F2) :=
  PartialSkewInverseSemigroupRing.liftFromSingle ISCounterS moritaAlpha hloc
    (fun s ↦
      { toFun := fun a ↦ a.1
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl })
    (fun r s a b ↦ by
      change (PartialSkewInverseSemigroupRingPre.mulCoeff hloc r s a b).1 = a.1 * b.1
      rw [PartialSkewInverseSemigroupRingPre.mulCoeff_val]
      have h1 : moritaAlpha.actVal (star r) a.1 (moritaAlpha.mem_star_star a.2) = a.1 := by
        cases r <;> rfl
      have h2 : ∀ (x : F2 × F2) (hx : x ∈ moritaAlpha.carrier (star r)),
          moritaAlpha.actVal r x hx = x := by
        intro x _; cases r <;> rfl
      rw [h2, h1])
    (fun _ _ _ _ _ ↦ rfl)

private noncomputable def r1Equiv
    (hloc : ∀ x : ISCounterS, PartialGroupoidAction.HasLocalUnits (moritaAlpha.carrier x)) :
    PartialSkewInverseSemigroupRing ISCounterS moritaAlpha hloc ≃+* (F2 × F2) := by
  let e1 := PartialSkewInverseSemigroupRing.mkSingle ISCounterS moritaAlpha hloc .idD (.o, .z) rfl
  let e2 := PartialSkewInverseSemigroupRing.mkSingle ISCounterS moritaAlpha hloc .idE (.z, .o) rfl
  have he1_two : e1 + e1 = 0 :=
    (PartialSkewInverseSemigroupRing.mkSingle_add ISCounterS moritaAlpha hloc .idD
      (a := (.o, .z)) (b := (.o, .z)) rfl rfl).symm.trans
      (PartialSkewInverseSemigroupRing.mkSingle_zero ISCounterS moritaAlpha hloc .idD)
  have he2_two : e2 + e2 = 0 :=
    (PartialSkewInverseSemigroupRing.mkSingle_add ISCounterS moritaAlpha hloc .idE
      (a := (.z, .o)) (b := (.z, .o)) rfl rfl).symm.trans
      (PartialSkewInverseSemigroupRing.mkSingle_zero ISCounterS moritaAlpha hloc .idE)
  let inv : F2 × F2 →+ PartialSkewInverseSemigroupRing ISCounterS moritaAlpha hloc :=
    { toFun := fun p ↦ smulF2 p.1 e1 + smulF2 p.2 e2
      map_zero' := by simp [smulF2]
      map_add' := fun p q ↦ by
        change smulF2 (p.1 + q.1) e1 + smulF2 (p.2 + q.2) e2 =
          (smulF2 p.1 e1 + smulF2 p.2 e2) + (smulF2 q.1 e1 + smulF2 q.2 e2)
        rw [smulF2_add he1_two, smulF2_add he2_two]; abel }
  have hleft : Function.LeftInverse inv (r1Proj hloc) := by
    refine PartialSkewInverseSemigroupRing.induction_on ISCounterS moritaAlpha hloc
      (by rw [map_zero, map_zero]) (fun s a ha ↦ ?_)
      (fun x y ihx ihy ↦ by rw [map_add, map_add, ihx, ihy])
    have hp : r1Proj hloc (PartialSkewInverseSemigroupRing.mkSingle ISCounterS moritaAlpha hloc
        s a ha) = a :=
      PartialSkewInverseSemigroupRing.liftFromSingle_mkSingle ISCounterS moritaAlpha hloc _ _ _
        s a ha
    rw [hp]
    rcases a with ⟨a1, a2⟩
    cases s with
    | idD =>
      change a2 = 0 at ha; subst ha
      cases a1 with
      | z => exact (PartialSkewInverseSemigroupRing.mkSingle_zero ISCounterS moritaAlpha hloc
          .idD).symm
      | o => exact add_zero e1
    | idE =>
      change a1 = 0 at ha; subst ha
      cases a2 with
      | z => exact (PartialSkewInverseSemigroupRing.mkSingle_zero ISCounterS moritaAlpha hloc
          .idE).symm
      | o => exact zero_add e2
    | zero | idU | morK | morKStar =>
      have ha0 : (a1, a2) = (0, 0) := NonUnitalSubring.mem_bot.mp ha
      injection ha0 with ha1 ha2; subst ha1 ha2
      exact (PartialSkewInverseSemigroupRing.mkSingle_zero ISCounterS moritaAlpha hloc _).symm
  have hright : Function.RightInverse inv (r1Proj hloc) := by
    rintro ⟨p1, p2⟩
    have hp1 : r1Proj hloc e1 = (.o, .z) :=
      PartialSkewInverseSemigroupRing.liftFromSingle_mkSingle ISCounterS moritaAlpha hloc _ _ _
        .idD (.o, .z) rfl
    have hp2 : r1Proj hloc e2 = (.z, .o) :=
      PartialSkewInverseSemigroupRing.liftFromSingle_mkSingle ISCounterS moritaAlpha hloc _ _ _
        .idE (.z, .o) rfl
    change r1Proj hloc (smulF2 p1 e1 + smulF2 p2 e2) = (p1, p2)
    rw [map_add]
    ext <;> cases p1 <;> cases p2 <;> simp [smulF2, hp1, hp2, f2_z_eq_zero]
  exact
    { toFun := r1Proj hloc
      invFun := inv
      left_inv := hleft
      right_inv := hright
      map_mul' := map_mul (r1Proj hloc)
      map_add' := map_add (r1Proj hloc) }

private def betaToMatVal : ISCounterS → (F2 × F2) → Mat2F2
  | .zero, _ => 0
  | .idD, p => ⟨p.1, 0, 0, 0⟩
  | .morKStar, p => ⟨0, p.1, 0, 0⟩
  | .morK, p => ⟨0, 0, p.2, 0⟩
  | .idU, p | .idE, p => ⟨0, 0, 0, p.2⟩

private def betaToMatFun (s : ISCounterS) : moritaBeta.carrier s →+ Mat2F2 where
  toFun a := betaToMatVal s a.1
  map_zero' := by cases s <;> rfl
  map_add' _ _ := by cases s <;> ext <;> simp [betaToMatVal]

private lemma betaToMatFun_eq (s : ISCounterS) (a : moritaBeta.carrier s) :
    betaToMatFun s a = betaToMatVal s a.1 := rfl

private def moritaBetaActVal : ISCounterS → (F2 × F2) → (F2 × F2)
  | .zero, _ => 0
  | .idD, p | .idU, p | .idE, p => p
  | .morK, p => (0, p.1)
  | .morKStar, p => (p.2, 0)

private lemma moritaBeta_actVal_eq (s : ISCounterS) (p : F2 × F2)
    (hp : p ∈ moritaBeta.carrier (star s)) :
    moritaBeta.actVal s p hp = moritaBetaActVal s p := by
  rcases p with ⟨p1, p2⟩
  rw [PartialInverseSemigroupAction.actVal_def]
  cases s with
  | zero =>
    have h0 : (p1, p2) = 0 := NonUnitalSubring.mem_bot.mp hp
    have h1 : p1 = 0 := congrArg Prod.fst h0
    have h2 : p2 = 0 := congrArg Prod.snd h0
    subst h1 h2; rfl
  | idD | idU | idE | morK | morKStar => rfl

private noncomputable def r2Proj
    (hloc : ∀ x : ISCounterS, PartialGroupoidAction.HasLocalUnits (moritaBeta.carrier x)) :
    PartialSkewInverseSemigroupRing ISCounterS moritaBeta hloc →ₙ+* Mat2F2 :=
  PartialSkewInverseSemigroupRing.liftFromSingle ISCounterS moritaBeta hloc
    betaToMatFun
    (fun r s a b ↦ by
      rw [betaToMatFun_eq, betaToMatFun_eq, betaToMatFun_eq,
        PartialSkewInverseSemigroupRingPre.mulCoeff_val,
        moritaBeta_actVal_eq, moritaBeta_actVal_eq]
      rcases a with ⟨⟨a1, a2⟩, ha⟩
      rcases b with ⟨⟨b1, b2⟩, _⟩
      cases r with
      | zero =>
        have h0 : (a1, a2) = 0 := NonUnitalSubring.mem_bot.mp ha
        injection h0 with h1 h2; subst h1 h2
        cases s <;> cases b1 <;> cases b2 <;> rfl
      | idD | morKStar =>
        change a2 = 0 at ha; subst ha
        cases s <;> cases a1 <;> cases b1 <;> cases b2 <;> rfl
      | idU | idE | morK =>
        change a1 = 0 at ha; subst ha
        cases s <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl)
    (fun {s t} hle a ha ↦ by
      rcases isCounter_naturalLE_cases hle with rfl | rfl | ⟨rfl, rfl⟩
      · have ha0 : a = 0 := NonUnitalSubring.mem_bot.mp ha
        subst ha0
        exact (map_zero (betaToMatFun t)).symm
      · rfl
      · rfl)

private noncomputable def r2Equiv
    (hloc : ∀ x : ISCounterS, PartialGroupoidAction.HasLocalUnits (moritaBeta.carrier x)) :
    PartialSkewInverseSemigroupRing ISCounterS moritaBeta hloc ≃+* Mat2F2 := by
  let E11 := PartialSkewInverseSemigroupRing.mkSingle ISCounterS moritaBeta hloc .idD (.o, .z) rfl
  let E12 :=
    PartialSkewInverseSemigroupRing.mkSingle ISCounterS moritaBeta hloc .morKStar (.o, .z) rfl
  let E21 := PartialSkewInverseSemigroupRing.mkSingle ISCounterS moritaBeta hloc .morK (.z, .o) rfl
  let E22 := PartialSkewInverseSemigroupRing.mkSingle ISCounterS moritaBeta hloc .idU (.z, .o) rfl
  have htwo_mk : ∀ (s : ISCounterS) (p : F2 × F2) (hp : p ∈ moritaBeta.carrier s),
      PartialSkewInverseSemigroupRing.mkSingle ISCounterS moritaBeta hloc s p hp +
        PartialSkewInverseSemigroupRing.mkSingle ISCounterS moritaBeta hloc s p hp = 0 :=
    fun s ⟨p1, p2⟩ hp ↦
      (PartialSkewInverseSemigroupRing.mkSingle_add ISCounterS moritaBeta hloc s hp hp).symm.trans
        (by
          have hp0 : ((p1, p2) + (p1, p2) : F2 × F2) = 0 :=
            Prod.ext (f2_add_self p1) (f2_add_self p2)
          simp only [hp0, PartialSkewInverseSemigroupRing.mkSingle_zero])
  let inv : Mat2F2 →+ PartialSkewInverseSemigroupRing ISCounterS moritaBeta hloc :=
    { toFun := fun M ↦
        smulF2 M.m11 E11 + smulF2 M.m12 E12 + smulF2 M.m21 E21 + smulF2 M.m22 E22
      map_zero' := by simp [smulF2]
      map_add' := fun M N ↦ by
        have htwo11 : E11 + E11 = 0 := htwo_mk .idD (.o, .z) rfl
        have htwo12 : E12 + E12 = 0 := htwo_mk .morKStar (.o, .z) rfl
        have htwo21 : E21 + E21 = 0 := htwo_mk .morK (.z, .o) rfl
        have htwo22 : E22 + E22 = 0 := htwo_mk .idU (.z, .o) rfl
        change smulF2 (M.m11 + N.m11) E11 + smulF2 (M.m12 + N.m12) E12 +
            smulF2 (M.m21 + N.m21) E21 + smulF2 (M.m22 + N.m22) E22 =
          (smulF2 M.m11 E11 + smulF2 M.m12 E12 + smulF2 M.m21 E21 + smulF2 M.m22 E22) +
          (smulF2 N.m11 E11 + smulF2 N.m12 E12 + smulF2 N.m21 E21 + smulF2 N.m22 E22)
        rw [smulF2_add htwo11, smulF2_add htwo12, smulF2_add htwo21, smulF2_add htwo22]; abel }
  have hleft : Function.LeftInverse inv (r2Proj hloc) := by
    refine PartialSkewInverseSemigroupRing.induction_on ISCounterS moritaBeta hloc
      (by rw [map_zero, map_zero]) (fun s a ha ↦ ?_)
      (fun x y ihx ihy ↦ by rw [map_add, map_add, ihx, ihy])
    have hp : r2Proj hloc (PartialSkewInverseSemigroupRing.mkSingle ISCounterS moritaBeta hloc
        s a ha) = betaToMatFun s ⟨a, ha⟩ :=
      PartialSkewInverseSemigroupRing.liftFromSingle_mkSingle ISCounterS moritaBeta hloc _ _ _
        s a ha
    rw [hp]
    rcases a with ⟨a1, a2⟩
    cases s with
    | zero =>
      have ha0 : (a1, a2) = (0, 0) := NonUnitalSubring.mem_bot.mp ha
      injection ha0 with ha1 ha2; subst ha1 ha2
      exact (PartialSkewInverseSemigroupRing.mkSingle_zero ISCounterS moritaBeta hloc .zero).symm
    | idD =>
      change a2 = 0 at ha; subst ha
      cases a1 with
      | z => exact (PartialSkewInverseSemigroupRing.mkSingle_zero ISCounterS moritaBeta hloc
          .idD).symm
      | o => change E11 + 0 + 0 + 0 = E11; simp only [add_zero]
    | morKStar =>
      change a2 = 0 at ha; subst ha
      cases a1 with
      | z => exact (PartialSkewInverseSemigroupRing.mkSingle_zero ISCounterS moritaBeta hloc
          .morKStar).symm
      | o => change 0 + E12 + 0 + 0 = E12; simp only [zero_add, add_zero]
    | morK =>
      change a1 = 0 at ha; subst ha
      cases a2 with
      | z => exact (PartialSkewInverseSemigroupRing.mkSingle_zero ISCounterS moritaBeta hloc
          .morK).symm
      | o => change 0 + 0 + E21 + 0 = E21; simp only [zero_add, add_zero]
    | idU =>
      change a1 = 0 at ha; subst ha
      cases a2 with
      | z => exact (PartialSkewInverseSemigroupRing.mkSingle_zero ISCounterS moritaBeta hloc
          .idU).symm
      | o => change 0 + 0 + 0 + E22 = E22; simp only [zero_add]
    | idE =>
      change a1 = 0 at ha; subst ha
      cases a2 with
      | z => exact (PartialSkewInverseSemigroupRing.mkSingle_zero ISCounterS moritaBeta hloc
          .idE).symm
      | o =>
        change 0 + 0 + 0 + E22 =
          PartialSkewInverseSemigroupRing.mkSingle ISCounterS moritaBeta hloc .idE (.z, .o) rfl
        simp only [zero_add]
        exact PartialSkewInverseSemigroupRing.mkSingle_eq_of_naturalLE ISCounterS moritaBeta hloc
          (s := .idU) (t := .idE) (naturalLE_iff.mpr rfl) (a := (.z, .o)) rfl
  have hright : Function.RightInverse inv (r2Proj hloc) := by
    rintro ⟨m11, m12, m21, m22⟩
    have hp11 : r2Proj hloc E11 = ⟨.o, .z, .z, .z⟩ :=
      PartialSkewInverseSemigroupRing.liftFromSingle_mkSingle ISCounterS moritaBeta hloc _ _ _
        .idD (.o, .z) rfl
    have hp12 : r2Proj hloc E12 = ⟨.z, .o, .z, .z⟩ :=
      PartialSkewInverseSemigroupRing.liftFromSingle_mkSingle ISCounterS moritaBeta hloc _ _ _
        .morKStar (.o, .z) rfl
    have hp21 : r2Proj hloc E21 = ⟨.z, .z, .o, .z⟩ :=
      PartialSkewInverseSemigroupRing.liftFromSingle_mkSingle ISCounterS moritaBeta hloc _ _ _
        .morK (.z, .o) rfl
    have hp22 : r2Proj hloc E22 = ⟨.z, .z, .z, .o⟩ :=
      PartialSkewInverseSemigroupRing.liftFromSingle_mkSingle ISCounterS moritaBeta hloc _ _ _
        .idU (.z, .o) rfl
    change r2Proj hloc (smulF2 m11 E11 + smulF2 m12 E12 + smulF2 m21 E21 + smulF2 m22 E22) = _
    simp only [map_add]
    cases m11 <;> cases m12 <;> cases m21 <;> cases m22 <;>
      simp [smulF2, hp11, hp12, hp21, hp22] <;> rfl
  exact
    { toFun := r2Proj hloc
      invFun := inv
      left_inv := hleft
      right_inv := hright
      map_mul' := map_mul (r2Proj hloc)
      map_add' := map_add (r2Proj hloc) }

/-! #### Category-Equivalence Separation Between $\mathbb{F}_2 \times \mathbb{F}_2$ and
$M_2(\mathbb{F}_2)$ -/

private def pullbackMod {R S : Type} [NonUnitalRing R] [NonUnitalRing S]
    (f : S →ₙ+* R) (hf : Function.Surjective f)
    (X : UnitalTorsionFreeMod.{0, 0} R) : UnitalTorsionFreeMod.{0, 0} S :=
  let modS : NonUnitalModule S X.carrier :=
    { smul := fun s x ↦ f s • x
      smul_assoc := fun s₁ s₂ x ↦
        (congrArg (· • x) (map_mul f s₁ s₂)).trans (NonUnitalModule.mul_smul (f s₁) (f s₂) x)
      smul_add := fun s x₁ x₂ ↦ NonUnitalModule.smul_add (f s) x₁ x₂
      add_smul := fun s₁ s₂ x ↦
        (congrArg (· • x) (map_add f s₁ s₂)).trans (NonUnitalModule.add_smul (f s₁) (f s₂) x) }
  { carrier := X.carrier
    addCommGroup := X.addCommGroup
    module := modS
    isUnital := by
      have hU : AddSubgroup.closure {m : X.carrier | ∃ (r : R) (x : X.carrier), m = r • x} = ⊤ :=
        X.isUnital
      change AddSubgroup.closure {m : X.carrier | ∃ (s : S) (x : X.carrier), m = f s • x} = ⊤
      have hset : {m : X.carrier | ∃ (s : S) (x : X.carrier), m = f s • x} =
          {m : X.carrier | ∃ (r : R) (x : X.carrier), m = r • x} := by
        ext m
        refine ⟨fun ⟨s, x, hm⟩ ↦ ⟨f s, x, hm⟩, fun ⟨r, x, hm⟩ ↦ ?_⟩
        obtain ⟨s, rfl⟩ := hf r
        exact ⟨s, x, hm⟩
      rw [hset]
      exact hU
    isTorsionFree := fun m hm ↦ X.isTorsionFree m fun r ↦ by
      obtain ⟨s, rfl⟩ := hf r
      exact hm s }

private def pullbackFunctor {R S : Type} [NonUnitalRing R] [NonUnitalRing S]
    (f : S →ₙ+* R) (hf : Function.Surjective f) :
    UnitalTorsionFreeMod.{0, 0} R ⥤ UnitalTorsionFreeMod.{0, 0} S where
  obj X := pullbackMod f hf X
  map g :=
    { toAddMonoidHom := g.toAddMonoidHom
      map_smul' := fun s x ↦ g.map_smul (f s) x }
  map_id _ := NonUnitalLinearMap.ext fun _ ↦ rfl
  map_comp _ _ := NonUnitalLinearMap.ext fun _ ↦ rfl

private def modCatEquivOfRingEquiv {R S : Type} [NonUnitalRing R] [NonUnitalRing S]
    (e : R ≃+* S) :
    UnitalTorsionFreeMod.{0, 0} R ≌ UnitalTorsionFreeMod.{0, 0} S :=
  let F := pullbackFunctor e.symm.toNonUnitalRingHom e.symm.surjective
  let G := pullbackFunctor e.toNonUnitalRingHom e.surjective
  CategoryTheory.Equivalence.mk F G
    (NatIso.ofComponents
      (fun X ↦
        { hom :=
            { toAddMonoidHom := AddMonoidHom.id X.carrier
              map_smul' := fun r x ↦ by
                change r • x = e.symm (e r) • x
                rw [e.symm_apply_apply] }
          inv :=
            { toAddMonoidHom := AddMonoidHom.id X.carrier
              map_smul' := fun r x ↦ by
                let x' : X.carrier := x
                change e.symm (e r) • x' = r • x'
                rw [e.symm_apply_apply] }
          hom_inv_id := NonUnitalLinearMap.ext fun _ ↦ rfl
          inv_hom_id := NonUnitalLinearMap.ext fun _ ↦ rfl })
      (fun _ ↦ NonUnitalLinearMap.ext fun _ ↦ rfl))
    (NatIso.ofComponents
      (fun Y ↦
        { hom :=
            { toAddMonoidHom := AddMonoidHom.id Y.carrier
              map_smul' := fun s y ↦ by
                let y' : Y.carrier := y
                change e (e.symm s) • y' = s • y'
                rw [e.apply_symm_apply] }
          inv :=
            { toAddMonoidHom := AddMonoidHom.id Y.carrier
              map_smul' := fun s y ↦ by
                change s • y = e (e.symm s) • y
                rw [e.apply_symm_apply] }
          hom_inv_id := NonUnitalLinearMap.ext fun _ ↦ rfl
          inv_hom_id := NonUnitalLinearMap.ext fun _ ↦ rfl })
      (fun _ ↦ NonUnitalLinearMap.ext fun _ ↦ rfl))

private def prodModFst : UnitalTorsionFreeMod.{0, 0} (F2 × F2) :=
  let mod1 : NonUnitalModule (F2 × F2) F2 :=
    { smul := fun p x ↦ p.1 * x
      smul_assoc := fun p q x ↦ mul_assoc p.1 q.1 x
      smul_add := fun p x y ↦ mul_add p.1 x y
      add_smul := fun p q x ↦ add_mul p.1 q.1 x }
  { carrier := F2
    module := mod1
    isUnital := le_antisymm le_top fun x _ ↦
      AddSubgroup.subset_closure ⟨(.o, .z), x, (one_mul x).symm⟩
    isTorsionFree := fun x hx ↦ (one_mul x).symm.trans (hx (.o, .z)) }

private def prodModSnd : UnitalTorsionFreeMod.{0, 0} (F2 × F2) :=
  let mod2 : NonUnitalModule (F2 × F2) F2 :=
    { smul := fun p x ↦ p.2 * x
      smul_assoc := fun p q x ↦ mul_assoc p.2 q.2 x
      smul_add := fun p x y ↦ mul_add p.2 x y
      add_smul := fun p q x ↦ add_mul p.2 q.2 x }
  { carrier := F2
    module := mod2
    isUnital := le_antisymm le_top fun x _ ↦
      AddSubgroup.subset_closure ⟨(.z, .o), x, (one_mul x).symm⟩
    isTorsionFree := fun x hx ↦ (one_mul x).symm.trans (hx (.z, .o)) }

private def mat2VecSmul (M : Mat2F2) (v : F2 × F2) : F2 × F2 :=
  (M.m11 * v.1 + M.m12 * v.2, M.m21 * v.1 + M.m22 * v.2)

private def mat2StdMod : UnitalTorsionFreeMod.{0, 0} Mat2F2 :=
  let modM : NonUnitalModule Mat2F2 (F2 × F2) :=
    { smul := mat2VecSmul
      smul_assoc := fun M N v ↦ Prod.ext
        (by dsimp only [HSMul.hSMul, SMul.smul, Mul.mul, mat2Mul, mat2VecSmul]; ring)
        (by dsimp only [HSMul.hSMul, SMul.smul, Mul.mul, mat2Mul, mat2VecSmul]; ring)
      smul_add := fun M v w ↦ Prod.ext
        (by dsimp only [HSMul.hSMul, SMul.smul, mat2VecSmul];
            simp only [Prod.fst_add, Prod.snd_add]; ring)
        (by dsimp only [HSMul.hSMul, SMul.smul, mat2VecSmul];
            simp only [Prod.fst_add, Prod.snd_add]; ring)
      add_smul := fun M N v ↦ Prod.ext
        (by dsimp only [HSMul.hSMul, SMul.smul, mat2VecSmul];
            simp only [mat2_add_m11, mat2_add_m12, Prod.fst_add]; ring)
        (by dsimp only [HSMul.hSMul, SMul.smul, mat2VecSmul];
            simp only [mat2_add_m21, mat2_add_m22, Prod.snd_add]; ring) }
  { carrier := F2 × F2
    module := modM
    isUnital := le_antisymm le_top fun ⟨v1, v2⟩ _ ↦
      AddSubgroup.subset_closure ⟨⟨.o, .z, .z, .o⟩, (v1, v2), by cases v1 <;> cases v2 <;> rfl⟩
    isTorsionFree := fun ⟨v1, v2⟩ hv ↦ by
      have h1 := hv ⟨.o, .z, .z, .o⟩
      cases v1 <;> cases v2 <;> exact h1 }

private def zeroModHom {R : Type} [NonUnitalRing R] (X Y : UnitalTorsionFreeMod.{0, 0} R) :
    X ⟶ Y where
  toFun _ := 0
  map_zero' := rfl
  map_add' _ _ := (add_zero 0).symm
  map_smul' r _ := (NonUnitalModule.smul_zero r).symm

private lemma mat2StdMod_end_eq (f : mat2StdMod ⟶ mat2StdMod) :
    f = zeroModHom mat2StdMod mat2StdMod ∨ f = 𝟙 mat2StdMod := by
  let f' : NonUnitalLinearMap Mat2F2 mat2StdMod.carrier mat2StdMod.carrier := f
  rcases h10 : f' (.o, .z) with ⟨c1, c2⟩
  have heq10 : (c1, c2) = mat2VecSmul ⟨.o, .z, .z, .z⟩ (c1, c2) := by
    have hm := f'.map_smul ⟨.o, .z, .z, .z⟩ ((.o, .z) : mat2StdMod.carrier)
    change f' (.o, .z) = mat2VecSmul ⟨.o, .z, .z, .z⟩ (f' (.o, .z)) at hm
    rwa [h10] at hm
  have hc2 : c2 = .z := by
    cases c1 <;> cases c2 <;> first | rfl | cases heq10
  subst hc2
  have h01 : f' (.z, .o) = (.z, c1) := by
    have hm := f'.map_smul ⟨.z, .z, .o, .z⟩ ((.o, .z) : mat2StdMod.carrier)
    change f' (.z, .o) = mat2VecSmul ⟨.z, .z, .o, .z⟩ (f' (.o, .z)) at hm
    rw [h10] at hm
    exact hm.trans (by cases c1 <;> rfl)
  have h00 : f' (.z, .z) = (.z, .z) := f'.map_zero
  have h11 : f' (.o, .o) = (c1, c1) := by
    have hadd := f'.map_add ((.o, .z) : mat2StdMod.carrier) ((.z, .o) : mat2StdMod.carrier)
    have hlhs : f' (((.o, .z) : mat2StdMod.carrier) + ((.z, .o) : mat2StdMod.carrier)) =
        f' (.o, .o) := rfl
    have h10' : (f' (.o, .z) : F2 × F2) = (c1, .z) := h10
    have h01' : (f' (.z, .o) : F2 × F2) = (.z, c1) := h01
    have hrhs : f' ((.o, .z) : mat2StdMod.carrier) + f' ((.z, .o) : mat2StdMod.carrier) =
        (c1, c1) := by
      rw [h10', h01']
      cases c1 <;> rfl
    exact hlhs.symm.trans (hadd.trans hrhs)
  cases c1 with
  | z =>
    refine Or.inl (NonUnitalLinearMap.ext fun ⟨x, y⟩ ↦ ?_)
    cases x <;> cases y <;> first | exact h00 | exact h01 | exact h10 | exact h11
  | o =>
    refine Or.inr (NonUnitalLinearMap.ext fun ⟨x, y⟩ ↦ ?_)
    cases x <;> cases y <;> first | exact h00 | exact h01 | exact h10 | exact h11

private lemma exists_nonzero_hom_from_mat2StdMod {Y : UnitalTorsionFreeMod.{0, 0} Mat2F2}
    (hns : ¬ Subsingleton (Y ⟶ Y)) :
    ¬ Subsingleton (mat2StdMod ⟶ Y) := by
  have hex_y : ∃ y₀ : Y.carrier, y₀ ≠ 0 := by
    by_contra! hall
    exact hns ⟨fun f g ↦ NonUnitalLinearMap.ext fun y ↦ (hall _).trans (hall _).symm⟩
  obtain ⟨y₀, hy₀⟩ := hex_y
  let I₂ : Mat2F2 := ⟨1, 0, 0, 1⟩
  let M11 : Mat2F2 := ⟨1, 0, 0, 0⟩
  let M12 : Mat2F2 := ⟨0, 1, 0, 0⟩
  let M21 : Mat2F2 := ⟨0, 0, 1, 0⟩
  let M22 : Mat2F2 := ⟨0, 0, 0, 1⟩
  have hAI₂ : ∀ A : Mat2F2, A * I₂ = A := fun A ↦ by
    ext <;> simp [I₂]
  have hy₀_id : I₂ • y₀ = y₀ :=
    sub_eq_zero.mp (Y.isTorsionFree (I₂ • y₀ - y₀) fun A ↦ by
      rw [NonUnitalModule.smul_sub, ← NonUnitalModule.mul_smul, hAI₂ A, sub_self])
  have hex_v : ∃ v : Y.carrier, M11 • v ≠ 0 := by
    by_cases h11 : M11 • y₀ = 0
    · refine ⟨M12 • y₀, ?_⟩
      rw [← NonUnitalModule.mul_smul]
      have hm1 : M11 * M12 = M12 := rfl
      rw [hm1]
      intro h12
      have hm22 : M22 • y₀ = 0 := by
        have hm2 : M21 * M12 = M22 := rfl
        rw [← hm2, NonUnitalModule.mul_smul, h12, NonUnitalModule.smul_zero]
      have hsum : I₂ = M11 + M22 := rfl
      have hy0_zero : y₀ = 0 := by
        rw [← hy₀_id, hsum, NonUnitalModule.add_smul, h11, hm22, add_zero]
      exact hy₀ hy0_zero
    · exact ⟨y₀, h11⟩
  obtain ⟨v, hv⟩ := hex_v
  let colMat : F2 × F2 → Mat2F2 := fun p ↦ ⟨p.1, 0, p.2, 0⟩
  let Φ : mat2StdMod ⟶ Y :=
    { toFun := fun p ↦ colMat p • v
      map_zero' := NonUnitalModule.zero_smul v
      map_add' := fun p q ↦ by
        have hadd : colMat (p + q) = colMat p + colMat q := rfl
        change colMat (p + q) • v = colMat p • v + colMat q • v
        rw [hadd, NonUnitalModule.add_smul]
      map_smul' := fun A p ↦ by
        have hmul : colMat (mat2VecSmul A p) = A * colMat p := by
          ext <;> simp [colMat, mat2VecSmul]
        change colMat (mat2VecSmul A p) • v = A • (colMat p • v)
        rw [hmul, NonUnitalModule.mul_smul] }
  intro hsub
  have heq : Φ = zeroModHom mat2StdMod Y := Subsingleton.elim _ _
  exact hv (congrArg (fun g : mat2StdMod ⟶ Y ↦ g.toFun (.o, .z)) heq)

private lemma isEmpty_modCatEquiv_prod_mat2 :
    IsEmpty (UnitalTorsionFreeMod.{0, 0} (F2 × F2) ≌ UnitalTorsionFreeMod.{0, 0} Mat2F2) := by
  refine ⟨fun E ↦ ?_⟩
  let N := E.inverse.obj mat2StdMod
  let toM : (N ⟶ N) → (mat2StdMod ⟶ mat2StdMod) := fun h ↦
    (E.counitIso.app mat2StdMod).inv ≫ E.functor.map h ≫ (E.counitIso.app mat2StdMod).hom
  have htoM_inj : Function.Injective toM := fun h₁ h₂ heq ↦ by
    have h1 := congrArg (fun k ↦ (E.counitIso.app mat2StdMod).hom ≫ k ≫
      (E.counitIso.app mat2StdMod).inv) heq
    simp only [toM, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] at h1
    exact E.functor.map_injective h1
  let fromM : (mat2StdMod ⟶ mat2StdMod) → (N ⟶ N) := fun g ↦ E.inverse.map g
  have hM_ne : (𝟙 mat2StdMod : mat2StdMod ⟶ mat2StdMod) ≠ zeroModHom mat2StdMod mat2StdMod :=
    fun heq ↦ by cases congrArg (fun g : mat2StdMod ⟶ mat2StdMod ↦ (g.toFun (.o, .z)).1) heq
  have hN_ne : (𝟙 N : N ⟶ N) ≠ zeroModHom N N := fun heq ↦ by
    have hsubN : Subsingleton (N ⟶ N) :=
      ⟨fun a b ↦ NonUnitalLinearMap.ext fun n ↦ by
        have hn : n = 0 := congrArg (fun g : N ⟶ N ↦ g.toFun n) heq
        rw [hn, a.map_zero, b.map_zero]⟩
    exact hM_ne (E.inverse.map_injective (hsubN.elim (fromM (𝟙 mat2StdMod))
      (fromM (zeroModHom mat2StdMod mat2StdMod))))
  have hN_two : ∀ ψ : N ⟶ N, ψ = zeroModHom N N ∨ ψ = 𝟙 N := fun ψ ↦ by
    rcases mat2StdMod_end_eq (toM (zeroModHom N N)) with hz | hz <;>
      rcases mat2StdMod_end_eq (toM (𝟙 N)) with hi | hi <;>
      rcases mat2StdMod_end_eq (toM ψ) with hψ | hψ <;>
      first | exact False.elim (hN_ne (htoM_inj (hi.trans hz.symm)))
            | exact Or.inl (htoM_inj (hψ.trans hz.symm))
            | exact Or.inr (htoM_inj (hψ.trans hi.symm))
  have hnot_sub_hom : ∀ X : UnitalTorsionFreeMod.{0, 0} (F2 × F2),
      ¬ Subsingleton (X ⟶ X) → ¬ Subsingleton (N ⟶ X) := fun X hX hsubNX ↦ by
    let Y := E.functor.obj X
    have hY : ¬ Subsingleton (Y ⟶ Y) := fun hsubY ↦
      hX ⟨fun a b ↦ E.functor.map_injective (hsubY.elim (E.functor.map a) (E.functor.map b))⟩
    refine exists_nonzero_hom_from_mat2StdMod hY ⟨fun g₁ g₂ ↦ ?_⟩
    have hinj : E.inverse.map g₁ ≫ (E.unitIso.app X).inv =
        E.inverse.map g₂ ≫ (E.unitIso.app X).inv := hsubNX.elim _ _
    have hmap := congrArg (fun k ↦ k ≫ (E.unitIso.app X).hom) hinj
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hmap
    exact E.inverse.map_injective hmap
  have hX1_ns : ¬ Subsingleton (prodModFst ⟶ prodModFst) := fun hsub ↦ by
    have heq : (𝟙 prodModFst : _ ⟶ _) = zeroModHom _ _ := hsub.elim _ _
    cases congrArg (fun g : prodModFst ⟶ prodModFst ↦ g.toFun .o) heq
  have hX2_ns : ¬ Subsingleton (prodModSnd ⟶ prodModSnd) := fun hsub ↦ by
    have heq : (𝟙 prodModSnd : _ ⟶ _) = zeroModHom _ _ := hsub.elim _ _
    cases congrArg (fun g : prodModSnd ⟶ prodModSnd ↦ g.toFun .o) heq
  let ψ₁ : N ⟶ N :=
    { toFun := fun n ↦ ((.o, .z) : F2 × F2) • n
      map_zero' := NonUnitalModule.smul_zero _
      map_add' := fun a b ↦ NonUnitalModule.smul_add _ a b
      map_smul' := fun r n ↦ by
        rw [← NonUnitalModule.mul_smul, ← NonUnitalModule.mul_smul, mul_comm] }
  rcases hN_two ψ₁ with hψ₀ | hψ₁
  · refine hnot_sub_hom prodModFst hX1_ns ⟨fun f₁ f₂ ↦ NonUnitalLinearMap.ext fun n ↦ ?_⟩
    have hf0 : ∀ f : N ⟶ prodModFst, f.toFun n = 0 := fun f ↦ by
      let x : F2 := f.toFun n
      have hx : F2.o * x = x := by cases x <;> rfl
      have h1 : (((.o, .z) : F2 × F2) • f.toFun n : prodModFst.carrier) = f.toFun n := hx
      rw [← h1, ← f.map_smul]
      have hn0 : ((.o, .z) : F2 × F2) • n = 0 := congrArg (fun g : N ⟶ N ↦ g.toFun n) hψ₀
      rw [hn0, f.map_zero]
    exact (hf0 f₁).trans (hf0 f₂).symm
  · have hn_one : ∀ n : N.carrier, (1 : F2 × F2) • n = n := fun n ↦
      sub_eq_zero.mp (N.isTorsionFree ((1 : F2 × F2) • n - n) fun p ↦ by
        rw [NonUnitalModule.smul_sub, ← NonUnitalModule.mul_smul, mul_one p, sub_self])
    have hn_snd : ∀ n : N.carrier, ((.z, .o) : F2 × F2) • n = 0 := fun n ↦ by
      have h1 : ((.o, .z) : F2 × F2) • n = n := congrArg (fun g : N ⟶ N ↦ g.toFun n) hψ₁
      have hsum : (1 : F2 × F2) = (.o, .z) + (.z, .o) := rfl
      have h2 := hn_one n
      rw [hsum, NonUnitalModule.add_smul, h1] at h2
      simpa using h2
    refine hnot_sub_hom prodModSnd hX2_ns ⟨fun f₁ f₂ ↦ NonUnitalLinearMap.ext fun n ↦ ?_⟩
    have hf0 : ∀ f : N ⟶ prodModSnd, f.toFun n = 0 := fun f ↦ by
      let x : F2 := f.toFun n
      have hx : F2.o * x = x := by cases x <;> rfl
      have h1 : (((.z, .o) : F2 × F2) • f.toFun n : prodModSnd.carrier) = f.toFun n := hx
      rw [← h1, ← f.map_smul, hn_snd n, f.map_zero]
    exact (hf0 f₁).trans (hf0 f₂).symm

/-- Non-vacuity witness for the hypotheses of Morita equivalence of partial skew inverse semigroup
rings: there exist a finite nontrivial inverse semigroup $S$ (hence $E(S)$ finite), a nontrivial
commutative ring $A = B$, a unital partial action $\alpha$, and a globalization $\beta$ of $\alpha$
such that $A \ltimes_\alpha S$ and $B \ltimes_\beta S$ are nontrivial. -/
theorem nonvacuous_skewInverseSemigroupMorita_hypotheses :
    ∃ (S : Type) (_ : Fintype S) (_ : Nontrivial S) (_ : InverseSemigroup S)
      (_ : Fintype (idempotents S)) (A : Type) (_ : CommRing A) (_ : Nontrivial A)
      (α β : PartialInverseSemigroupAction S A) (huα : α.IsUnital)
      (hglob : IsISGlobalization S α A β),
      Nontrivial
        (PartialSkewInverseSemigroupRing S α (α.hasLocalUnits_of_isUnital huα)) ∧
      Nontrivial
        (PartialSkewInverseSemigroupRing S β (IsISGlobalization.hasLocalUnits huα hglob)) := by
  have hNontrivS : Nontrivial ISCounterS := ⟨⟨.zero, .idD, by decide⟩⟩
  let hloc1 := moritaAlpha.hasLocalUnits_of_isUnital moritaAlpha_isUnital
  let hloc2 := IsISGlobalization.hasLocalUnits moritaAlpha_isUnital moritaBeta_isISGlobalization
  have hnt1 : Nontrivial (PartialSkewInverseSemigroupRing ISCounterS moritaAlpha hloc1) :=
    (r1Equiv hloc1).toEquiv.nontrivial
  have hnt2 : Nontrivial (PartialSkewInverseSemigroupRing ISCounterS moritaBeta hloc2) :=
    @Equiv.nontrivial _ _ (r2Equiv hloc2).toEquiv ⟨⟨0, ⟨.o, .z, .z, .z⟩, by decide⟩⟩
  exact ⟨ISCounterS, inferInstance, hNontrivS, inferInstance, instFintypeISCounterIdempotents,
    F2 × F2, inferInstance, inferInstance, moritaAlpha, moritaBeta, moritaAlpha_isUnital,
    moritaBeta_isISGlobalization, hnt1, hnt2⟩

/-- Disproof of Morita equivalence between $A \ltimes_\alpha S$ and $B \ltimes_\beta S$: under all
standing and local hypotheses (finite $E(S)$, commutative unital rings $A = B$, unital partial
action $\alpha$, and inverse-semigroup globalization $\beta$), neither `IdempotentMoritaEquiv` nor
an equivalence of unital torsion-free left module categories holds in general. -/
theorem not_forall_moritaEquiv_partialSkewInverseSemigroupRing :
    ¬ (∀ (S : Type) [InverseSemigroup S] [Fintype (idempotents S)]
        (A : Type) [NonUnitalRing A] (α : PartialInverseSemigroupAction S A)
        (huα : α.IsUnital) (B : Type) [NonUnitalRing B]
        (β : PartialInverseSemigroupAction S B) (hglob : IsISGlobalization S α B β),
        IdempotentMoritaEquiv
          (PartialSkewInverseSemigroupRing S α (α.hasLocalUnits_of_isUnital huα))
          (PartialSkewInverseSemigroupRing S β (IsISGlobalization.hasLocalUnits huα hglob)) ∨
        Nonempty
          (UnitalTorsionFreeMod.{0, 0}
              (PartialSkewInverseSemigroupRing S α (α.hasLocalUnits_of_isUnital huα)) ≌
           UnitalTorsionFreeMod.{0, 0}
              (PartialSkewInverseSemigroupRing S β
                (IsISGlobalization.hasLocalUnits huα hglob)))) := by
  intro hall
  let hloc1 := moritaAlpha.hasLocalUnits_of_isUnital moritaAlpha_isUnital
  let hloc2 := IsISGlobalization.hasLocalUnits moritaAlpha_isUnital moritaBeta_isISGlobalization
  have hdisp := hall ISCounterS (F2 × F2) moritaAlpha moritaAlpha_isUnital
    (F2 × F2) moritaBeta moritaBeta_isISGlobalization
  have hcat : (UnitalTorsionFreeMod.{0, 0}
      (PartialSkewInverseSemigroupRing ISCounterS moritaAlpha hloc1) ≌
      UnitalTorsionFreeMod.{0, 0}
      (PartialSkewInverseSemigroupRing ISCounterS moritaBeta hloc2)) → False := fun E ↦
    isEmpty_modCatEquiv_prod_mat2.false
      ((modCatEquivOfRingEquiv (r1Equiv hloc1)).symm.trans
        (E.trans (modCatEquivOfRingEquiv (r2Equiv hloc2))))
  rcases hdisp with ⟨ctx, hunital, hsurj⟩ | hE
  · exact hcat (ctx.categoryEquiv hunital hsurj)
  · exact hE.elim hcat

end CounterexampleMorita

end Papers.arxiv_2402_16758
