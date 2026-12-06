module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talia Fernós, "Le Conte de la Mesure sur
   les Complexes Cubiques CAT(0)", arXiv:2403.16360v1, https://arxiv.org/abs/2403.16360. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16360.Defs
public import Papers.arxiv_2403_16360.WalledAndRoller
public import Papers.arxiv_2403_16360.Intervals
public import PaperLib.GroupTheory.Amenable.Elementary
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Data.Finsupp.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Topology.Constructions

/-!
# Section 1 Infinite Dihedral Examples: Optimality of Bounds in the Roller Compactification

Formalization of the three infinite-dihedral examples from Section 1 of Fernós (*Le Conte de la
Mesure sur les Complexes Cubiques CAT(0)*, `arXiv:2403.16360v1`, `LeConte.tex:163-169`), showing
the optimality of the bounds in the finite- and infinite-dimensional theorems:

1. **Standard action of $D_\infty$ on $\mathbb{Z}$ (`intGridCubeSet 1`)**: `DihedralGroup 0` is
   amenable, acts by Hamming isometries on `intGridCubeSet 1`, has no global fixed point in
   `Roller (intGridCubeSet 1)`, and has a `2`-element orbit `{intPosInf, intNegInf}` of endpoints.
2. **Product action of $D_\infty^N$ on $\mathbb{Z}^N$ (`intGridCubeSet N`)**:
   `Fin N → DihedralGroup 0` is amenable, acts by Hamming isometries on `intGridCubeSet N`, acts
   transitively on the `2 ^ N` corner boundary points `intGridCorner N b`, and no other point of
   `Roller (intGridCubeSet N)` has a finite orbit.
3. **Direct sum action of $\bigoplus_{n \in \mathbb{N}} D_\infty$ on
   $\bigoplus_{n \in \mathbb{N}} \mathbb{Z}$**: `directSumDihedralGroup` is amenable (as a
   directed union of copies of $D_\infty^N$), acts by Hamming isometries on the
   infinite-dimensional median cube set `directSumIntCubeSet`, has no finite orbit anywhere in
   `Roller directSumIntCubeSet`, and yet preserves `Set.univ`, which is a Roller interval.

## Main declarations

- `Papers.arxiv_2403_16360.dihedralIntAct`, `Papers.arxiv_2403_16360.dihedralGridFun`,
  `Papers.arxiv_2403_16360.dihedralOneMulAction`,
  `Papers.arxiv_2403_16360.isHammingAction_dihedralOne`,
  `Papers.arxiv_2403_16360.amenable_dihedralZero`,
  `Papers.arxiv_2403_16360.no_fixedPoint_dihedralOne_roller`,
  `Papers.arxiv_2403_16360.intNegInf`, `Papers.arxiv_2403_16360.intPosInf`,
  `Papers.arxiv_2403_16360.rollerEndpoints_dihedralOne_orbit`.
- `Papers.arxiv_2403_16360.dihedralIntGridMulAction`,
  `Papers.arxiv_2403_16360.isHammingAction_dihedralIntGrid`,
  `Papers.arxiv_2403_16360.amenable_finPi_dihedralZero`,
  `Papers.arxiv_2403_16360.intGridCorner`,
  `Papers.arxiv_2403_16360.orbit_intGridCorner`,
  `Papers.arxiv_2403_16360.finite_orbit_iff_mem_range_intGridCorner`.
- `Papers.arxiv_2403_16360.directSumIntVertex`,
  `Papers.arxiv_2403_16360.directSumIntCubeSet`,
  `Papers.arxiv_2403_16360.isMedianCubeSet_directSumIntCubeSet`,
  `Papers.arxiv_2403_16360.not_isFiniteDimCubeSet_directSumIntCubeSet`,
  `Papers.arxiv_2403_16360.directSumDihedralGroup`,
  `Papers.arxiv_2403_16360.tauCeti_amenable_directSumDihedralGroup`,
  `Papers.arxiv_2403_16360.directSumDihedralMulAction`,
  `Papers.arxiv_2403_16360.isHammingAction_directSumDihedral`,
  `Papers.arxiv_2403_16360.infinite_orbit_directSumDihedral`,
  `Papers.arxiv_2403_16360.directSumNegInf`, `Papers.arxiv_2403_16360.directSumPosInf`,
  `Papers.arxiv_2403_16360.isRollerInterval_univ_directSumIntCubeSet`.

## Source correspondence

- `LeConte.tex:163-169`: the three Section 1 examples.

## Formalization notes

None.
-/

public section

open Set Topology

open PaperLib

namespace Papers.arxiv_2403_16360

/-! ### Common infrastructure: $D_\infty$ action on $\mathbb{Z}$ and halfspace-indicator grids -/

section DihedralGridInfra

/-- Definitional identification `ZMod 0 → ℤ` as an explicit function for clean `ℤ`-arithmetic. -/
def zmod0ToInt (k : ZMod 0) : ℤ := k

@[simp] lemma zmod0ToInt_zero : zmod0ToInt (0 : ZMod 0) = 0 := by rfl

@[simp] lemma zmod0ToInt_one : zmod0ToInt (1 : ZMod 0) = 1 := by rfl

@[simp] lemma zmod0ToInt_add (a b : ZMod 0) :
    zmod0ToInt (a + b) = zmod0ToInt a + zmod0ToInt b := by rfl

@[simp] lemma zmod0ToInt_sub (a b : ZMod 0) :
    zmod0ToInt (a - b) = zmod0ToInt a - zmod0ToInt b := by rfl

@[simp] lemma zmod0ToInt_neg (a : ZMod 0) : zmod0ToInt (-a) = -zmod0ToInt a := by rfl

@[simp] lemma zmod0ToInt_intCast (n : ℤ) : zmod0ToInt (n : ZMod 0) = n := by rfl

/-- Definitional identification `ℤ → ZMod 0` avoiding `Int.cast` expansion issues. -/
def intToZMod0 (n : ℤ) : ZMod 0 := n

@[simp] lemma zmod0ToInt_intToZMod0 (n : ℤ) : zmod0ToInt (intToZMod0 n) = n := by rfl

/-- Standard isometric action of `DihedralGroup 0` on `ℤ`: rotation `r k` translates by `k`, and
reflection `sr k` reflects across `-k / 2` (`n ↦ -k - n`). -/
def dihedralIntAct : DihedralGroup 0 → ℤ → ℤ
  | .r k, n => n + zmod0ToInt k
  | .sr k, n => -zmod0ToInt k - n

@[simp, grind =] lemma dihedralIntAct_r (k : ZMod 0) (n : ℤ) :
    dihedralIntAct (.r k) n = n + zmod0ToInt k := by rfl

@[simp, grind =] lemma dihedralIntAct_sr (k : ZMod 0) (n : ℤ) :
    dihedralIntAct (.sr k) n = -zmod0ToInt k - n := by rfl

@[simp] theorem dihedralIntAct_one (n : ℤ) : dihedralIntAct 1 n = n := by
  rw [DihedralGroup.one_def, dihedralIntAct_r, zmod0ToInt_zero, add_zero]

theorem dihedralIntAct_mul (g₁ g₂ : DihedralGroup 0) (n : ℤ) :
    dihedralIntAct (g₁ * g₂) n = dihedralIntAct g₁ (dihedralIntAct g₂ n) := by
  rcases g₁ with a | a <;> rcases g₂ with b | b <;> simp <;> ring

/-- Coordinatewise action of `g : ι → DihedralGroup 0` on indicator maps `(ι × ℤ) → Bool` induced
by `dihedralIntAct` on thresholds (`m ≤ n` transforms to `m - k ≤ n` or `¬ (-k - m + 1 ≤ n)`). -/
def dihedralGridFun {ι : Type*} (g : ι → DihedralGroup 0) (v : (ι × ℤ) → Bool) :
    (ι × ℤ) → Bool
  | (i, m) => match g i with
    | .r k => v (i, m - zmod0ToInt k)
    | .sr k => !(v (i, -zmod0ToInt k - m + 1))

lemma dihedralGridFun_def {ι : Type*} (g : ι → DihedralGroup 0) (v : (ι × ℤ) → Bool) :
    dihedralGridFun g v = fun p ↦ match g p.1 with
      | .r k => v (p.1, p.2 - zmod0ToInt k)
      | .sr k => !(v (p.1, -zmod0ToInt k - p.2 + 1)) := by rfl

@[simp, grind =] lemma dihedralGridFun_apply {ι : Type*} (g : ι → DihedralGroup 0)
    (v : (ι × ℤ) → Bool) (i : ι) (m : ℤ) :
    dihedralGridFun g v (i, m) = match g i with
      | .r k => v (i, m - zmod0ToInt k)
      | .sr k => !(v (i, -zmod0ToInt k - m + 1)) := by rfl

@[simp] theorem dihedralGridFun_one {ι : Type*} (v : (ι × ℤ) → Bool) :
    dihedralGridFun (fun _ : ι ↦ (1 : DihedralGroup 0)) v = v := by
  ext ⟨i, m⟩
  rw [dihedralGridFun_apply, DihedralGroup.one_def]
  simp

theorem dihedralGridFun_mul {ι : Type*} (g₁ g₂ : ι → DihedralGroup 0) (v : (ι × ℤ) → Bool) :
    dihedralGridFun (g₁ * g₂) v = dihedralGridFun g₁ (dihedralGridFun g₂ v) := by
  ext ⟨i, m⟩
  simp only [dihedralGridFun_apply, Pi.mul_apply]
  cases hg₁ : g₁ i with
  | r a =>
    cases hg₂ : g₂ i with
    | r b =>
      simp only [DihedralGroup.r_mul_r, zmod0ToInt_add]
      congr 2
      ring
    | sr b =>
      simp only [DihedralGroup.r_mul_sr, zmod0ToInt_sub]
      congr 3
      ring
  | sr a =>
    cases hg₂ : g₂ i with
    | r b =>
      simp only [DihedralGroup.sr_mul_r, zmod0ToInt_add]
      congr 3
      ring
    | sr b =>
      simp only [DihedralGroup.sr_mul_sr, zmod0ToInt_sub, Bool.not_not]
      congr 2
      ring

private lemma continuous_dihedralGridFun {ι : Type*} (g : ι → DihedralGroup 0) :
    Continuous (dihedralGridFun g) := by
  refine continuous_pi fun ⟨i, m⟩ ↦ ?_
  simp_rw [dihedralGridFun_apply]
  cases g i with
  | r k => exact continuous_apply (i, m - zmod0ToInt k)
  | sr k =>
    exact (continuous_of_discreteTopology (α := Bool) (f := Bool.not)).comp
      (continuous_apply (i, -zmod0ToInt k - m + 1))

private def dihedralCoordEquiv {ι : Type*} (g : ι → DihedralGroup 0) : (ι × ℤ) ≃ (ι × ℤ) where
  toFun p := (p.1, match g p.1 with
    | .r k => p.2 - zmod0ToInt k
    | .sr k => -zmod0ToInt k - p.2 + 1)
  invFun p := (p.1, match g p.1 with
    | .r k => p.2 + zmod0ToInt k
    | .sr k => -zmod0ToInt k - p.2 + 1)
  left_inv p := by
    rcases p with ⟨i, m⟩
    dsimp only
    cases g i with
    | r a => exact Prod.ext rfl (by ring)
    | sr a => exact Prod.ext rfl (by ring)
  right_inv p := by
    rcases p with ⟨i, m⟩
    dsimp only
    cases g i with
    | r a => exact Prod.ext rfl (by ring)
    | sr a => exact Prod.ext rfl (by ring)

private lemma ncard_diffSet_dihedralGridFun {ι : Type*} (g : ι → DihedralGroup 0)
    (u v : (ι × ℤ) → Bool) :
    (CubicalComplex.diffSet (dihedralGridFun g u) (dihedralGridFun g v)).ncard =
      (CubicalComplex.diffSet u v).ncard := by
  have himg : (dihedralCoordEquiv g).symm '' CubicalComplex.diffSet u v =
      CubicalComplex.diffSet (dihedralGridFun g u) (dihedralGridFun g v) := by
    ext ⟨i, m⟩
    simp only [Set.mem_image, CubicalComplex.mem_diffSet_iff]
    constructor
    · rintro ⟨q, hq, hsymm⟩
      have hfq : dihedralCoordEquiv g (i, m) = q :=
        ((Equiv.symm_apply_eq (dihedralCoordEquiv g)).mp hsymm).symm
      rw [← hfq] at hq
      cases hg : g i with
      | r a =>
        simp only [dihedralCoordEquiv, Equiv.coe_fn_mk, hg] at hq
        simpa [dihedralGridFun_apply, hg] using hq
      | sr a =>
        simp only [dihedralCoordEquiv, Equiv.coe_fn_mk, hg] at hq
        simpa [dihedralGridFun_apply, hg] using hq
    · intro hne
      refine ⟨dihedralCoordEquiv g (i, m), ?_, (dihedralCoordEquiv g).symm_apply_apply (i, m)⟩
      cases hg : g i with
      | r a =>
        simp only [dihedralCoordEquiv, Equiv.coe_fn_mk, hg]
        simpa [dihedralGridFun_apply, hg] using hne
      | sr a =>
        simp only [dihedralCoordEquiv, Equiv.coe_fn_mk, hg]
        simpa [dihedralGridFun_apply, hg] using hne
  rw [← himg, Set.ncard_image_of_injective _ (dihedralCoordEquiv g).symm.injective]

private lemma dihedralGridFun_intGridVertex (N : ℕ) (g : Fin N → DihedralGroup 0)
    (f : Fin N → ℤ) :
    dihedralGridFun g (intGridVertex N f) =
      intGridVertex N (fun i ↦ dihedralIntAct (g i) (f i)) := by
  ext ⟨i, m⟩
  simp only [dihedralGridFun_apply, intGridVertex_apply]
  cases hg : g i with
  | r k =>
    simp only [dihedralIntAct_r, decide_eq_decide]
    omega
  | sr k =>
    simp only [dihedralIntAct_sr]
    by_cases h : -zmod0ToInt k - m + 1 ≤ f i <;> simp [h] <;> omega

private lemma rollerSMul_eq_dihedralGridFun {Γ ι : Type*} [Group Γ]
    {V : Set ((ι × ℤ) → Bool)} [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) (φ : Γ → ι → DihedralGroup 0)
    (hV : ∀ (g : Γ) (v : V), (g • v).1 = dihedralGridFun (φ g) v.1)
    (g : Γ) (u : Roller V) :
    (rollerSMul hact g u : (ι × ℤ) → Bool) = dihedralGridFun (φ g) u := by
  let actClosure : Roller V → Roller V := fun w ↦
    { toFun := dihedralGridFun (φ g) w
      mem_closure' := by
        have hmaps : Set.MapsTo (dihedralGridFun (φ g)) V V := fun v hv ↦ by
          rw [← hV g ⟨v, hv⟩]
          exact (g • (⟨v, hv⟩ : V)).2
        exact hmaps.closure (continuous_dihedralGridFun (φ g)) w.mem_closure' }
  have hcont : Continuous actClosure := by
    rw [isInducing_rollerToFun.continuous_iff]
    exact (continuous_dihedralGridFun (φ g)).comp isInducing_rollerToFun.continuous
  have heq : (rollerSMul hact g : Roller V → Roller V) = actClosure :=
    denseRange_rollerIncl.equalizer (continuous_rollerSMul hact g) hcont (funext fun v ↦ by
      ext p
      have hv_fun : (rollerIncl v : (ι × ℤ) → Bool) = v.1 := funext (rollerIncl_apply v)
      simp only [Function.comp_apply, rollerSMul_rollerIncl, rollerIncl_apply, hV g v]
      change dihedralGridFun (φ g) v.1 p = dihedralGridFun (φ g) (rollerIncl v) p
      rw [hv_fun])
  exact congrArg Roller.toFun (congrFun heq u)

end DihedralGridInfra

/-! ### Example 2 & Example 1: $D_\infty^N$ on $\mathbb{Z}^N$ and $D_\infty$ on $\mathbb{Z}$ -/

section FinGridExamples

/-- Coordinatewise Hamming-isometric action of `Fin N → DihedralGroup 0` on `intGridCubeSet N`. -/
@[instance_reducible]
def dihedralIntGridMulAction (N : ℕ) : MulAction (Fin N → DihedralGroup 0) (intGridCubeSet N) where
  smul g v :=
    ⟨dihedralGridFun g v.1, by
      obtain ⟨f, hf⟩ := mem_intGridCubeSet_iff.mp v.2
      rw [← hf, dihedralGridFun_intGridVertex]
      exact mem_intGridCubeSet_iff.mpr ⟨_, rfl⟩⟩
  one_smul v := by
    apply Subtype.ext
    change dihedralGridFun (fun _ ↦ (1 : DihedralGroup 0)) v.1 = v.1
    exact dihedralGridFun_one v.1
  mul_smul g₁ g₂ v := by
    apply Subtype.ext
    exact dihedralGridFun_mul g₁ g₂ v.1

@[simp, grind =] lemma dihedralIntGridMulAction_smul (N : ℕ) (g : Fin N → DihedralGroup 0)
    (v : intGridCubeSet N) :
    ((let _ := dihedralIntGridMulAction N; g • v) : intGridCubeSet N).1 =
      dihedralGridFun g v.1 := by rfl

/-- The action of `Fin N → DihedralGroup 0` on `intGridCubeSet N` preserves Hamming distance. -/
theorem isHammingAction_dihedralIntGrid (N : ℕ) :
    let _ := dihedralIntGridMulAction N
    IsHammingAction (Fin N → DihedralGroup 0) (intGridCubeSet N) := by
  intro _
  rw [isHammingAction_iff]
  intro g u v
  exact ncard_diffSet_dihedralGridFun g u.1 v.1

/-- `Fin N → DihedralGroup 0` is amenable for every `N : ℕ`. -/
theorem amenable_finPi_dihedralZero (N : ℕ) [TopologicalSpace (Fin N → DihedralGroup 0)]
    [DiscreteTopology (Fin N → DihedralGroup 0)] :
    TauCeti.Amenable (Fin N → DihedralGroup 0) := by
  let _ : IsTopologicalGroup (Fin N → DihedralGroup 0) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  exact (Group.IsElementaryAmenable.pi fun _ ↦ DihedralGroup.isElementaryAmenable 0).amenable

/-- Explicit coordinate formula for the Roller extension of `dihedralIntGridMulAction N`. -/
theorem rollerSMul_dihedralIntGrid_apply (N : ℕ) (g : Fin N → DihedralGroup 0)
    (u : Roller (intGridCubeSet N)) (i : Fin N) (m : ℤ) :
    let _ := isMedianCubeSet_intGridCubeSet N
    let _ := dihedralIntGridMulAction N
    rollerSMul (isHammingAction_dihedralIntGrid N) g u (i, m) =
      dihedralGridFun g u (i, m) := by
  intro _ _
  have h := rollerSMul_eq_dihedralGridFun (isHammingAction_dihedralIntGrid N) id
    (fun g' v ↦ dihedralIntGridMulAction_smul N g' v) g u
  exact congrFun h (i, m)

/-- The `2 ^ N` corner points `fun (i, _) ↦ b i` in `Roller (intGridCubeSet N)`. -/
def intGridCorner (N : ℕ) (b : Fin N → Bool) : Roller (intGridCubeSet N) where
  toFun p := b p.1
  mem_closure' := mem_roller_intGridCubeSet_iff.mpr fun _ _ _ _ h ↦ h

lemma intGridCorner_def (N : ℕ) (b : Fin N → Bool) :
    (intGridCorner N b : (Fin N × ℤ) → Bool) = fun p ↦ b p.1 := by rfl

@[simp, grind =] lemma intGridCorner_apply (N : ℕ) (b : Fin N → Bool) (p : Fin N × ℤ) :
    intGridCorner N b p = b p.1 := by rfl

theorem intGridCorner_injective (N : ℕ) : Function.Injective (intGridCorner N) := by
  intro b₁ b₂ heq
  ext i
  have h := congrArg (fun u : Roller (intGridCubeSet N) ↦ u (i, 0)) heq
  simpa using h

private lemma rollerSMul_dihedralIntGrid_intGridCorner (N : ℕ) (g : Fin N → DihedralGroup 0)
    (b : Fin N → Bool) :
    let _ := isMedianCubeSet_intGridCubeSet N
    let _ := dihedralIntGridMulAction N
    rollerSMul (isHammingAction_dihedralIntGrid N) g (intGridCorner N b) =
      intGridCorner N (fun i ↦ match g i with | .r _ => b i | .sr _ => !(b i)) := by
  intro _ _
  ext ⟨i, m⟩
  rw [rollerSMul_dihedralIntGrid_apply]
  cases hg : g i <;> simp [dihedralGridFun_apply, hg]

/-- The `2 ^ N` corner boundary points of `Roller (intGridCubeSet N)` form a single
`(Fin N → DihedralGroup 0)`-orbit of cardinality `2 ^ N` (`LeConte.tex:167`). -/
theorem orbit_intGridCorner (N : ℕ) (b₀ : Fin N → Bool) :
    let _ := isMedianCubeSet_intGridCubeSet N
    let _ := dihedralIntGridMulAction N
    let _ := rollerMulAction (isHammingAction_dihedralIntGrid N)
    (∀ b : Fin N → Bool, intGridCorner N b ∈
      MulAction.orbit (Fin N → DihedralGroup 0) (intGridCorner N b₀)) ∧
    MulAction.orbit (Fin N → DihedralGroup 0) (intGridCorner N b₀) =
      Set.range (intGridCorner N) ∧
    (MulAction.orbit (Fin N → DihedralGroup 0) (intGridCorner N b₀)).ncard = 2 ^ N := by
  intro _ _ _
  have hmem : ∀ b : Fin N → Bool, intGridCorner N b ∈
      MulAction.orbit (Fin N → DihedralGroup 0) (intGridCorner N b₀) := by
    intro b
    let g : Fin N → DihedralGroup 0 := fun i ↦
      if b i = b₀ i then DihedralGroup.r 0 else DihedralGroup.sr 0
    refine ⟨g, ?_⟩
    dsimp only
    rw [rollerMulAction_smul, rollerSMul_dihedralIntGrid_intGridCorner]
    congr 1
    ext i
    dsimp only [g]
    split_ifs with h
    · exact h.symm
    · cases h₀ : b₀ i <;> cases h₁ : b i <;> simp_all
  have horb : MulAction.orbit (Fin N → DihedralGroup 0) (intGridCorner N b₀) =
      Set.range (intGridCorner N) := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      dsimp only
      rw [rollerMulAction_smul, rollerSMul_dihedralIntGrid_intGridCorner]
      exact ⟨_, rfl⟩
    · rintro ⟨b, rfl⟩
      exact hmem b
  refine ⟨hmem, horb, ?_⟩
  rw [horb, ← Set.image_univ, Set.ncard_image_of_injective _ (intGridCorner_injective N),
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

/-- A point `x : Roller (intGridCubeSet N)` has a finite `(Fin N → DihedralGroup 0)`-orbit if
and only if `x` is one of the `2 ^ N` corner boundary points (`LeConte.tex:167`). -/
theorem finite_orbit_iff_mem_range_intGridCorner (N : ℕ) (x : Roller (intGridCubeSet N)) :
    let _ := isMedianCubeSet_intGridCubeSet N
    let _ := dihedralIntGridMulAction N
    let _ := rollerMulAction (isHammingAction_dihedralIntGrid N)
    (MulAction.orbit (Fin N → DihedralGroup 0) x).Finite ↔
      x ∈ Set.range (intGridCorner N) := by
  intro _ _ _
  constructor
  · intro hfin
    by_contra hnot
    have hnonconst : ∃ i : Fin N, ∃ m₁ m₂ : ℤ, x (i, m₁) ≠ x (i, m₂) := by
      by_contra hconst
      push Not at hconst
      apply hnot
      refine ⟨fun i ↦ x (i, 0), ?_⟩
      ext ⟨i, m⟩
      exact (hconst i m 0).symm
    obtain ⟨i, m₁, m₂, hne⟩ := hnonconst
    have hstep : ∃ a b : ℤ, a < b ∧ x (i, a) = true ∧ x (i, b) = false := by
      rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
      · cases h1 : x (i, m₁) <;> cases h2 : x (i, m₂)
        · exact absurd (h1.trans h2.symm) hne
        · exact absurd (roller_intGridCubeSet_antitone x hlt.le h2) (by simp [h1])
        · exact ⟨m₁, m₂, hlt, h1, h2⟩
        · exact absurd (h1.trans h2.symm) hne
      · exact absurd rfl hne
      · cases h1 : x (i, m₁) <;> cases h2 : x (i, m₂)
        · exact absurd (h1.trans h2.symm) hne
        · exact ⟨m₂, m₁, hgt, h2, h1⟩
        · exact absurd (roller_intGridCubeSet_antitone x hgt.le h1) (by simp [h2])
        · exact absurd (h1.trans h2.symm) hne
    obtain ⟨a, b, hab, ha, hb⟩ := hstep
    let d : ℤ := b - a
    have hd : 0 < d := sub_pos.mpr hab
    let g (t : ℕ) : Fin N → DihedralGroup 0 :=
      Function.update 1 i (DihedralGroup.r (intToZMod0 ((t : ℤ) * d)))
    have hf_lt : ∀ s t : ℕ, s < t → g s • x ≠ g t • x := by
      intro s t hlt hst
      let m : ℤ := a + (t : ℤ) * d
      have hval := congrArg (fun y : Roller (intGridCubeSet N) ↦ y (i, m)) hst
      rw [rollerMulAction_smul, rollerMulAction_smul,
        rollerSMul_dihedralIntGrid_apply, rollerSMul_dihedralIntGrid_apply] at hval
      have hgs : g s i = DihedralGroup.r (intToZMod0 ((s : ℤ) * d)) :=
        Function.update_self i _ _
      have hgt : g t i = DihedralGroup.r (intToZMod0 ((t : ℤ) * d)) :=
        Function.update_self i _ _
      simp only [dihedralGridFun_apply, hgs, hgt, zmod0ToInt_intToZMod0] at hval
      have hmt : m - (t : ℤ) * d = a := by dsimp only [m]; ring
      have hms_le : b ≤ m - (s : ℤ) * d := by
        have hts : (1 : ℤ) ≤ (t : ℤ) - s := by omega
        have hmul : d ≤ ((t : ℤ) - s) * d := le_mul_of_one_le_left hd.le hts
        dsimp only [m, d] at hmul ⊢
        linarith
      have htrue : x (i, m - (t : ℤ) * d) = true := by rw [hmt]; exact ha
      have hfalse : x (i, m - (s : ℤ) * d) = false := by
        cases hxs : x (i, m - (s : ℤ) * d)
        · rfl
        · exact absurd (roller_intGridCubeSet_antitone x hms_le hxs) (by simp [hb])
      rw [hfalse, htrue] at hval
      exact Bool.false_ne_true hval
    have hf_inj : Function.Injective (fun t : ℕ ↦ g t • x) := fun s t hst ↦ by
      rcases lt_trichotomy s t with h | rfl | h
      · exact absurd hst (hf_lt s t h)
      · rfl
      · exact absurd hst.symm (hf_lt t s h)
    have hinf : (MulAction.orbit (Fin N → DihedralGroup 0) x).Infinite :=
      Set.infinite_of_injective_forall_mem hf_inj fun t ↦ MulAction.mem_orbit_iff.mpr ⟨g t, rfl⟩
    exact hinf hfin
  · rintro ⟨b, rfl⟩
    rw [(orbit_intGridCorner N b).2.1, ← Set.image_univ]
    exact Set.toFinite _

/-- Standard Hamming-isometric action of `DihedralGroup 0` on `intGridCubeSet 1`. -/
@[instance_reducible]
def dihedralOneMulAction : MulAction (DihedralGroup 0) (intGridCubeSet 1) where
  smul g v := (let _ := dihedralIntGridMulAction 1; (fun _ : Fin 1 ↦ g) • v)
  one_smul v := by
    apply Subtype.ext
    change dihedralGridFun (fun _ : Fin 1 ↦ (1 : DihedralGroup 0)) v.1 = v.1
    exact dihedralGridFun_one v.1
  mul_smul g₁ g₂ v := by
    apply Subtype.ext
    change dihedralGridFun (fun _ : Fin 1 ↦ g₁ * g₂) v.1 =
      dihedralGridFun (fun _ : Fin 1 ↦ g₁) (dihedralGridFun (fun _ : Fin 1 ↦ g₂) v.1)
    exact dihedralGridFun_mul (fun _ ↦ g₁) (fun _ ↦ g₂) v.1

@[simp, grind =] lemma dihedralOneMulAction_smul (g : DihedralGroup 0) (v : intGridCubeSet 1) :
    ((let _ := dihedralOneMulAction; g • v) : intGridCubeSet 1).1 =
      dihedralGridFun (fun _ : Fin 1 ↦ g) v.1 := by rfl

/-- The standard action of `DihedralGroup 0` on `intGridCubeSet 1` is a Hamming action. -/
theorem isHammingAction_dihedralOne :
    let _ := dihedralOneMulAction
    IsHammingAction (DihedralGroup 0) (intGridCubeSet 1) := by
  intro _
  rw [isHammingAction_iff]
  intro g u v
  exact ncard_diffSet_dihedralGridFun (fun _ : Fin 1 ↦ g) u.1 v.1

/-- The infinite dihedral group `DihedralGroup 0` is amenable (`LeConte.tex:163`). -/
theorem amenable_dihedralZero (t : TopologicalSpace (DihedralGroup 0))
    [DiscreteTopology (DihedralGroup 0)] :
    TauCeti.Amenable (DihedralGroup 0) := by
  let _ : IsTopologicalGroup (DihedralGroup 0) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  exact (DihedralGroup.isElementaryAmenable 0).amenable

private lemma rollerSMul_dihedralOne_apply (g : DihedralGroup 0)
    (u : Roller (intGridCubeSet 1)) (m : ℤ) :
    let _ := isMedianCubeSet_intGridCubeSet 1
    let _ := dihedralOneMulAction
    rollerSMul isHammingAction_dihedralOne g u (0, m) =
      dihedralGridFun (fun _ : Fin 1 ↦ g) u (0, m) := by
  intro _ _
  have h := rollerSMul_eq_dihedralGridFun isHammingAction_dihedralOne
    (fun g' _ ↦ g') (fun g' v ↦ dihedralOneMulAction_smul g' v) g u
  exact congrFun h (0, m)

/-- The action of `DihedralGroup 0` on `Roller (intGridCubeSet 1)` has no global fixed point
(`LeConte.tex:166`). -/
theorem no_fixedPoint_dihedralOne_roller :
    let _ := isMedianCubeSet_intGridCubeSet 1
    let _ := dihedralOneMulAction
    let _ := rollerMulAction isHammingAction_dihedralOne
    ¬ ∃ x : Roller (intGridCubeSet 1), ∀ g : DihedralGroup 0, g • x = x := by
  intro _ _ _
  rintro ⟨x, hx⟩
  have hr1 : ∀ m : ℤ, x (0, m) = x (0, m - 1) := fun m ↦ by
    have h := congrArg (fun u : Roller (intGridCubeSet 1) ↦ u (0, m)) (hx (DihedralGroup.r 1))
    rw [rollerMulAction_smul, rollerSMul_dihedralOne_apply] at h
    simp only [dihedralGridFun_apply, zmod0ToInt_one] at h
    exact h.symm
  have hconst : x (0, 1) = x (0, 0) := hr1 1
  have hsr0 := congrArg (fun u : Roller (intGridCubeSet 1) ↦ u (0, 0)) (hx (DihedralGroup.sr 0))
  rw [rollerMulAction_smul, rollerSMul_dihedralOne_apply] at hsr0
  simp only [dihedralGridFun_apply, zmod0ToInt_zero, neg_zero, sub_zero, zero_add] at hsr0
  rw [hconst] at hsr0
  cases h0 : x (0, 0) <;> simp [h0] at hsr0

/-- The `-∞` boundary point of `Roller (intGridCubeSet 1)`. -/
def intNegInf : Roller (intGridCubeSet 1) := intGridCorner 1 (fun _ ↦ false)

/-- The `+∞` boundary point of `Roller (intGridCubeSet 1)`. -/
def intPosInf : Roller (intGridCubeSet 1) := intGridCorner 1 (fun _ ↦ true)

@[simp, grind =] lemma intNegInf_apply (p : Fin 1 × ℤ) : intNegInf p = false := by rfl

@[simp, grind =] lemma intPosInf_apply (p : Fin 1 × ℤ) : intPosInf p = true := by rfl

theorem intNegInf_ne_intPosInf : intNegInf ≠ intPosInf := by
  intro h
  have h0 := congrArg (fun u : Roller (intGridCubeSet 1) ↦ u (0, 0)) h
  simp at h0

/-- The boundary endpoints `{intPosInf, intNegInf}` form a `DihedralGroup 0`-orbit of
cardinality `2` in `Roller (intGridCubeSet 1)` (`LeConte.tex:166`). -/
theorem rollerEndpoints_dihedralOne_orbit :
    let _ := isMedianCubeSet_intGridCubeSet 1
    let _ := dihedralOneMulAction
    let _ := rollerMulAction isHammingAction_dihedralOne
    MulAction.orbit (DihedralGroup 0) intPosInf = {intPosInf, intNegInf} ∧
      (MulAction.orbit (DihedralGroup 0) intPosInf).ncard = 2 := by
  intro _ _ _
  have hact_pos : ∀ g : DihedralGroup 0,
      g • intPosInf = match g with | .r _ => intPosInf | .sr _ => intNegInf := by
    intro g
    ext ⟨i, m⟩
    obtain rfl : i = 0 := Fin.eq_zero i
    rw [rollerMulAction_smul, rollerSMul_dihedralOne_apply]
    cases g <;> simp [dihedralGridFun_apply]
  have horb : MulAction.orbit (DihedralGroup 0) intPosInf = {intPosInf, intNegInf} := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      dsimp only
      rw [hact_pos g]
      cases g <;> simp
    · rintro (rfl | rfl)
      · exact ⟨1, one_smul _ _⟩
      · exact ⟨DihedralGroup.sr 0, hact_pos (DihedralGroup.sr 0)⟩
  refine ⟨horb, ?_⟩
  rw [horb, Set.ncard_pair intNegInf_ne_intPosInf.symm]

end FinGridExamples

/-! ### Example 3: Direct sum $\bigoplus_{n \in \mathbb{N}} D_\infty$ on $\bigoplus \mathbb{Z}$ -/

section DirectSumExample

/-- Canonical vertex embedding `(ℕ →₀ ℤ) → ((ℕ × ℤ) → Bool)` sending `f` to the halfspace
indicator `fun (i, n) ↦ decide (n ≤ f i)`. -/
def directSumIntVertex (f : ℕ →₀ ℤ) : (ℕ × ℤ) → Bool :=
  fun p ↦ decide (p.2 ≤ f p.1)

lemma directSumIntVertex_def (f : ℕ →₀ ℤ) :
    directSumIntVertex f = fun p ↦ decide (p.2 ≤ f p.1) := by rfl

@[simp, grind =] lemma directSumIntVertex_apply (f : ℕ →₀ ℤ) (p : ℕ × ℤ) :
    directSumIntVertex f p = decide (p.2 ≤ f p.1) := by rfl

/-- The vertex set of $\bigoplus_{n \in \mathbb{N}} \mathbb{Z}$ inside `(ℕ × ℤ) → Bool`. -/
def directSumIntCubeSet : Set ((ℕ × ℤ) → Bool) :=
  Set.range directSumIntVertex

lemma directSumIntCubeSet_def :
    directSumIntCubeSet = Set.range directSumIntVertex := by rfl

@[simp, grind =] lemma mem_directSumIntCubeSet_iff {v : (ℕ × ℤ) → Bool} :
    v ∈ directSumIntCubeSet ↔ ∃ f : ℕ →₀ ℤ, directSumIntVertex f = v := by exact Iff.rfl

private lemma bool_median3_decide_le_int (n a b c : ℤ) :
    Bool.median3 (decide (n ≤ a)) (decide (n ≤ b)) (decide (n ≤ c)) =
      decide (n ≤ min (max a b) (min (max b c) (max c a))) := by
  by_cases ha : n ≤ a <;> by_cases hb : n ≤ b <;> by_cases hc : n ≤ c
  · simp [ha, hb, hc]
  · simp [ha, hb, hc]
  · simp [ha, hb, hc]
  · have hm : ¬ (n ≤ min (max a b) (min (max b c) (max c a))) := by omega
    simp [ha, hb, hc, hm]
  · simp [ha, hb, hc]
  · have hm : ¬ (n ≤ min (max a b) (min (max b c) (max c a))) := by omega
    simp [ha, hb, hc, hm]
  · have hm : ¬ (n ≤ min (max a b) (min (max b c) (max c a))) := by omega
    simp [ha, hb, hc, hm]
  · have hm : ¬ (n ≤ min (max a b) (min (max b c) (max c a))) := by omega
    simp [ha, hb, hc, hm]

private lemma flipCoord_directSumIntVertex_succ (f : ℕ →₀ ℤ) (i : ℕ) :
    ∃ f' : ℕ →₀ ℤ,
      CubicalComplex.flipCoord (directSumIntVertex f) (i, f i + 1) = directSumIntVertex f' := by
  classical
  let f' : ℕ →₀ ℤ := Finsupp.onFinset (insert i f.support) (Function.update f i (f i + 1))
    fun j hj ↦ by
      by_cases hji : j = i
      · exact hji ▸ Finset.mem_insert_self i f.support
      · rw [Function.update_of_ne hji] at hj
        exact Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr hj)
  refine ⟨f', ?_⟩
  ext ⟨j, m⟩
  by_cases hjm : (j, m) = (i, f i + 1)
  · cases hjm
    simp [CubicalComplex.flipCoord_self, directSumIntVertex_apply, f']
  · rw [CubicalComplex.flipCoord_ne _ hjm]
    simp only [directSumIntVertex_apply, f', Finsupp.onFinset_apply]
    by_cases hji : j = i
    · subst hji
      have hm : m ≠ f j + 1 := fun heq ↦ hjm (Prod.ext rfl heq)
      simp only [Function.update_self, decide_eq_decide]
      omega
    · simp [Function.update_of_ne hji]

private lemma flipCoord_directSumIntVertex_pred (f : ℕ →₀ ℤ) (i : ℕ) :
    ∃ f' : ℕ →₀ ℤ,
      CubicalComplex.flipCoord (directSumIntVertex f) (i, f i) = directSumIntVertex f' := by
  classical
  let f' : ℕ →₀ ℤ := Finsupp.onFinset (insert i f.support) (Function.update f i (f i - 1))
    fun j hj ↦ by
      by_cases hji : j = i
      · exact hji ▸ Finset.mem_insert_self i f.support
      · rw [Function.update_of_ne hji] at hj
        exact Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr hj)
  refine ⟨f', ?_⟩
  ext ⟨j, m⟩
  by_cases hjm : (j, m) = (i, f i)
  · cases hjm
    simp [CubicalComplex.flipCoord_self, directSumIntVertex_apply, f']
  · rw [CubicalComplex.flipCoord_ne _ hjm]
    simp only [directSumIntVertex_apply, f', Finsupp.onFinset_apply]
    by_cases hji : j = i
    · subst hji
      have hm : m ≠ f j := fun heq ↦ hjm (Prod.ext rfl heq)
      simp only [Function.update_self, decide_eq_decide]
      omega
    · simp [Function.update_of_ne hji]

/-- `directSumIntCubeSet` is a median cube set. -/
theorem isMedianCubeSet_directSumIntCubeSet :
    CubicalComplex.IsMedianCubeSet directSumIntCubeSet where
  isMedianClosed := by
    classical
    rintro _ _ _ ⟨f, rfl⟩ ⟨g, rfl⟩ ⟨h, rfl⟩
    let mFn : ℕ → ℤ := fun i ↦ min (max (f i) (g i)) (min (max (g i) (h i)) (max (h i) (f i)))
    let m : ℕ →₀ ℤ := Finsupp.onFinset (f.support ∪ g.support ∪ h.support) mFn fun i hi ↦ by
      by_contra hnot
      simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hnot
      have hm0 : mFn i = 0 := by simp [mFn, hnot.1.1, hnot.1.2, hnot.2]
      exact hi hm0
    refine ⟨m, ?_⟩
    ext ⟨i, n⟩
    simp only [directSumIntVertex_apply, Subcube.median_apply, m, Finsupp.onFinset_apply, mFn]
    exact (bool_median3_decide_le_int n (f i) (g i) (h i)).symm
  finite_diffSet := by
    classical
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    have hsub : CubicalComplex.diffSet (directSumIntVertex f) (directSumIntVertex g) ⊆
        ⋃ i ∈ f.support ∪ g.support,
          (fun n ↦ (i, n)) '' Set.Ioc (min (f i) (g i)) (max (f i) (g i)) := by
      rintro ⟨i, n⟩ hn
      rw [CubicalComplex.mem_diffSet_iff, directSumIntVertex_apply, directSumIntVertex_apply] at hn
      have hi_mem : i ∈ f.support ∪ g.support := by
        by_contra hnot
        simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hnot
        exact hn (by rw [hnot.1, hnot.2])
      refine Set.mem_iUnion₂.mpr ⟨i, hi_mem, n, ⟨?_, ?_⟩, rfl⟩ <;>
        · by_contra hnot
          have heq : decide (n ≤ f i) = decide (n ≤ g i) := by
            by_cases hf : n ≤ f i <;> by_cases hg : n ≤ g i <;> simp_all
          exact hn heq
    exact ((f.support ∪ g.support).finite_toSet.biUnion fun i _ ↦
      (Set.finite_Ioc (min (f i) (g i)) (max (f i) (g i))).image (fun n ↦ (i, n))).subset hsub
  exists_flip_mem := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩ hne
    have hne_f : ∃ i : ℕ, f i ≠ g i := by
      by_contra hnot
      push Not at hnot
      exact hne (congrArg directSumIntVertex (Finsupp.ext hnot))
    obtain ⟨i, hi⟩ := hne_f
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · obtain ⟨f', hf'⟩ := flipCoord_directSumIntVertex_succ f i
      refine ⟨(i, f i + 1), ?_, mem_directSumIntCubeSet_iff.mpr ⟨f', hf'.symm⟩⟩
      simp only [directSumIntVertex_apply, ne_eq, decide_eq_decide]
      omega
    · obtain ⟨f', hf'⟩ := flipCoord_directSumIntVertex_pred f i
      refine ⟨(i, f i), ?_, mem_directSumIntCubeSet_iff.mpr ⟨f', hf'.symm⟩⟩
      simp only [directSumIntVertex_apply, ne_eq, decide_eq_decide]
      omega

/-- `directSumIntCubeSet` is infinite-dimensional: for every `d : ℕ` it contains a `d`-subcube
(`LeConte.tex:168`). -/
theorem not_isFiniteDimCubeSet_directSumIntCubeSet :
    ¬ IsFiniteDimCubeSet directSumIntCubeSet := by
  classical
  rw [isFiniteDimCubeSet_iff]
  rintro ⟨D, hD⟩
  rw [hasDimAtMost_iff] at hD
  let d : ℕ := D + 1
  let σ : Finset (ℕ × ℤ) := (Finset.range d).image (fun i ↦ (i, (0 : ℤ)))
  let c : Subcube (ℕ × ℤ) := Subcube.ofVertexFinset (directSumIntVertex 0) σ
  have hc_fin : c.IsFiniteDim := Subcube.isFiniteDim_ofVertexFinset _ σ
  have hc_verts : c.verts ⊆ directSumIntCubeSet := by
    intro y hy
    have hverts := (Subcube.mem_verts_iff).mp hy
    let fn : ℕ → ℤ := fun i ↦ if i < d ∧ y (i, 0) = false then -1 else 0
    let f : ℕ →₀ ℤ := Finsupp.onFinset (Finset.range d) fn fun i hi ↦ by
      dsimp only [fn] at hi
      split_ifs at hi with h
      · exact Finset.mem_range.mpr h.1
      · exact absurd rfl hi
    refine mem_directSumIntCubeSet_iff.mpr ⟨f, ?_⟩
    ext ⟨i, n⟩
    rw [directSumIntVertex_apply]
    change decide (n ≤ fn i) = y (i, n)
    by_cases hin : (i, n) ∈ σ
    · obtain ⟨j, hj, hjn⟩ := Finset.mem_image.mp hin
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hjn
      have hjd : j < d := Finset.mem_range.mp hj
      dsimp only [fn]
      by_cases hyj : y (j, 0) = false
      · simp [hjd, hyj]
      · have hyjt : y (j, 0) = true := Bool.eq_true_of_not_eq_false hyj
        simp [hjd, hyjt]
    · have hc_eq : c (i, n) = some (directSumIntVertex 0 (i, n)) :=
        Subcube.ofVertexFinset_apply_of_notMem hin
      have hy_eq : y (i, n) = decide (n ≤ 0) := by
        simpa [directSumIntVertex_apply] using hverts (i, n) _ hc_eq
      rw [hy_eq]
      have hn0 : i < d → n ≠ 0 := by
        intro hid hn
        apply hin
        exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hid, Prod.ext rfl hn.symm⟩
      dsimp only [fn]
      split_ifs with h
      · have hn_ne : n ≠ 0 := hn0 h.1
        simp only [decide_eq_decide]
        omega
      · rfl
  have hc_dim : c.dim = d := by
    have hinj : Function.Injective (fun i : ℕ ↦ (i, (0 : ℤ))) :=
      fun _ _ h ↦ (Prod.ext_iff.mp h).1
    rw [Subcube.dim_def, Subcube.freeSet_ofVertexFinset, Set.ncard_coe_finset,
      Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hle : d ≤ D := hD d (subcubeIn_iff.mpr ⟨c, hc_fin, hc_verts, hc_dim⟩)
  omega

/-- Characterization of points in `_root_.closure directSumIntCubeSet`: antitone-in-threshold
Boolean maps along each coordinate `i : ℕ`. -/
theorem mem_roller_directSumIntCubeSet_iff {w : (ℕ × ℤ) → Bool} :
    w ∈ _root_.closure directSumIntCubeSet ↔
      ∀ i : ℕ, ∀ n₁ n₂ : ℤ, n₁ ≤ n₂ → w (i, n₂) = true → w (i, n₁) = true := by
  classical
  constructor
  · intro hw i n₁ n₂ h12 hw2
    by_contra hw1
    let U : Set ((ℕ × ℤ) → Bool) :=
      ((fun f ↦ f (i, n₂)) ⁻¹' {true}) ∩ ((fun f ↦ f (i, n₁)) ⁻¹' {w (i, n₁)})
    have hUopen : IsOpen U :=
      ((isOpen_discrete _).preimage (continuous_apply (i, n₂))).inter
        ((isOpen_discrete _).preimage (continuous_apply (i, n₁)))
    obtain ⟨v, ⟨hv2, hv1⟩, hvV⟩ := mem_closure_iff.mp hw U hUopen ⟨hw2, rfl⟩
    obtain ⟨f, rfl⟩ := mem_directSumIntCubeSet_iff.mp hvV
    simp only [Set.mem_preimage, Set.mem_singleton_iff, directSumIntVertex_apply,
      decide_eq_true_eq] at hv2 hv1
    have hv1_f : directSumIntVertex f (i, n₁) = false := by
      cases h : w (i, n₁)
      · simpa [directSumIntVertex_apply, h] using hv1
      · exact absurd h hw1
    simp only [directSumIntVertex_apply, decide_eq_false_iff_not] at hv1_f
    exact hv1_f (h12.trans hv2)
  · intro hanti
    rw [mem_closure_iff]
    intro O hO hwO
    obtain ⟨F, t, ht, hFsub⟩ := Filter.mem_pi'.mp (nhds_pi (a := w) ▸ hO.mem_nhds hwO)
    let A (i : ℕ) : Finset ℤ := (F.filter fun p ↦ p.1 = i).image Prod.snd
    let S (i : ℕ) : Finset ℤ := (A i).filter fun n ↦ w (i, n) = true
    let fn : ℕ → ℤ := fun i ↦
      if hS : (S i).Nonempty then (S i).max' hS
      else if hA : (A i).Nonempty then (A i).min' hA - 1
      else 0
    let f : ℕ →₀ ℤ := Finsupp.onFinset (F.image Prod.fst) fn fun i hi ↦ by
      by_contra hnot
      have hAi : A i = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro n hn
        obtain ⟨⟨j, m⟩, hjm, rfl⟩ := Finset.mem_image.mp hn
        obtain ⟨hjF, rfl⟩ := Finset.mem_filter.mp hjm
        exact hnot (Finset.mem_image.mpr ⟨(j, m), hjF, rfl⟩)
      have hSi : S i = ∅ := by simp [S, hAi]
      have hfn0 : fn i = 0 := by simp [fn, hSi, hAi]
      exact hi hfn0
    refine ⟨directSumIntVertex f, hFsub ?_, mem_directSumIntCubeSet_iff.mpr ⟨f, rfl⟩⟩
    intro p hpF
    rcases p with ⟨i, n⟩
    have hnA : n ∈ A i :=
      Finset.mem_image.mpr ⟨(i, n), Finset.mem_filter.mpr ⟨hpF, rfl⟩, rfl⟩
    have hmem : directSumIntVertex f (i, n) = w (i, n) := by
      simp only [directSumIntVertex_apply, f, Finsupp.onFinset_apply]
      dsimp only [fn]
      split_ifs with hS hA
      · have hm : (S i).max' hS ∈ S i := Finset.max'_mem (S i) hS
        have hwm : w (i, (S i).max' hS) = true := (Finset.mem_filter.mp hm).2
        cases hwn : w (i, n)
        · simp only [decide_eq_false_iff_not]
          intro hle
          have htr := hanti i n ((S i).max' hS) hle hwm
          rw [hwn] at htr
          exact Bool.false_ne_true htr
        · have hnS : n ∈ S i := Finset.mem_filter.mpr ⟨hnA, hwn⟩
          simp only [decide_eq_true_eq]
          exact Finset.le_max' (S i) n hnS
      · have hwf : w (i, n) = false := by
          by_contra hne
          have hwt : w (i, n) = true := Bool.eq_true_of_not_eq_false hne
          exact hS ⟨n, Finset.mem_filter.mpr ⟨hnA, hwt⟩⟩
        have hmin : (A i).min' hA ≤ n := Finset.min'_le (A i) n hnA
        simp only [hwf, decide_eq_false_iff_not]
        omega
      · exact absurd ⟨n, hnA⟩ hA
    rw [hmem]
    exact mem_of_mem_nhds (ht (i, n))

/-- The restricted direct sum $\bigoplus_{n \in \mathbb{N}} D_\infty$ as the finite-support
subgroup of `ℕ → DihedralGroup 0` (`LeConte.tex:168`). -/
def directSumDihedralGroup : Subgroup (ℕ → DihedralGroup 0) where
  carrier := {g | {i : ℕ | g i ≠ 1}.Finite}
  one_mem' := by simp
  mul_mem' {g₁ g₂} hg₁ hg₂ := by
    refine (hg₁.union hg₂).subset fun i hi ↦ ?_
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    exact hi (by simp [Pi.mul_apply, hnot.1, hnot.2])
  inv_mem' {g} hg := by
    refine hg.subset fun i hi ↦ ?_
    intro h1
    exact hi (by simp [h1])

@[simp, grind =] lemma mem_directSumDihedralGroup_iff {g : ℕ → DihedralGroup 0} :
    g ∈ directSumDihedralGroup ↔ {i : ℕ | g i ≠ 1}.Finite := by exact Iff.rfl

private def directSumPrefixSubgroup (N : ℕ) : Subgroup directSumDihedralGroup where
  carrier := {g | ∀ i : ℕ, N ≤ i → g.1 i = 1}
  one_mem' _ _ := rfl
  mul_mem' {g₁ g₂} hg₁ hg₂ i hi := by
    change g₁.1 i * g₂.1 i = 1
    rw [hg₁ i hi, hg₂ i hi, mul_one]
  inv_mem' {g} hg i hi := by
    change (g.1 i)⁻¹ = 1
    rw [hg i hi, inv_one]

private def directSumPrefixEquiv (N : ℕ) :
    directSumPrefixSubgroup N ≃* (Fin N → DihedralGroup 0) where
  toFun g i := g.1.1 i.1
  invFun f :=
    ⟨⟨fun i ↦ if h : i < N then f ⟨i, h⟩ else 1, by
      refine (Finset.range N).finite_toSet.subset fun i hi ↦ ?_
      rw [Set.mem_ofPred_eq] at hi
      by_contra hnot
      rw [Finset.mem_coe, Finset.mem_range, not_lt] at hnot
      apply hi
      dsimp only
      split_ifs with h
      · exact absurd h (not_lt_of_ge hnot)
      · rfl⟩, fun i hi ↦ by
      dsimp only
      split_ifs with h
      · exact absurd h (not_lt_of_ge hi)
      · rfl⟩
  left_inv g := by
    ext i
    change (if h : i < N then g.1.1 i else 1) = g.1.1 i
    split_ifs with h
    · rfl
    · exact (g.2 i (not_lt.mp h)).symm
  right_inv f := by
    ext i
    change (if h : i.1 < N then f ⟨i.1, h⟩ else 1) = f i
    split_ifs with h
    · rfl
    · exact absurd i.2 h
  map_mul' _ _ := rfl

/-- The direct sum $\bigoplus_{n \in \mathbb{N}} D_\infty$ is amenable (`LeConte.tex:163, 168`). -/
theorem tauCeti_amenable_directSumDihedralGroup
    (t : TopologicalSpace directSumDihedralGroup) [DiscreteTopology directSumDihedralGroup] :
    TauCeti.Amenable directSumDihedralGroup := by
  let _ : IsTopologicalGroup directSumDihedralGroup :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  have hEA : Group.IsElementaryAmenable directSumDihedralGroup := by
    refine Group.IsElementaryAmenable.of_directed_iSup (H := directSumPrefixSubgroup) ?_ ?_ ?_
    · intro M N
      refine ⟨max M N, fun g hg i hi ↦ hg i ((le_max_left M N).trans hi),
        fun g hg i hi ↦ hg i ((le_max_right M N).trans hi)⟩
    · rw [eq_top_iff]
      intro g _
      let S : Finset ℕ := g.2.toFinset
      let N : ℕ := S.sup id + 1
      have hgN : g ∈ directSumPrefixSubgroup N := fun i hi ↦ by
        by_contra hne
        have hiS : i ∈ S := g.2.mem_toFinset.mpr hne
        have hle : i ≤ S.sup id := Finset.le_sup (f := id) hiS
        omega
      exact Subgroup.mem_iSup_of_mem N hgN
    · intro N
      have hFin : Group.IsElementaryAmenable (Fin N → DihedralGroup 0) :=
        Group.IsElementaryAmenable.pi fun _ ↦ DihedralGroup.isElementaryAmenable 0
      exact (Group.isElementaryAmenable_congr (directSumPrefixEquiv N)).mpr hFin
  exact hEA.amenable

private lemma dihedralGridFun_directSumIntVertex (g : directSumDihedralGroup) (f : ℕ →₀ ℤ) :
    ∃ f' : ℕ →₀ ℤ,
      dihedralGridFun g.1 (directSumIntVertex f) = directSumIntVertex f' := by
  let S : Finset ℕ := g.2.toFinset ∪ f.support
  let f' : ℕ →₀ ℤ := Finsupp.onFinset S (fun i ↦ dihedralIntAct (g.1 i) (f i)) fun i hi ↦ by
    by_contra hnot
    have hg1 : g.1 i = 1 := by
      by_contra hne
      exact hnot (Finset.mem_union_left _ (g.2.mem_toFinset.mpr hne))
    have hf0 : f i = 0 := by
      by_contra hne
      exact hnot (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hne))
    have h0 : dihedralIntAct (g.1 i) (f i) = 0 := by rw [hg1, hf0, dihedralIntAct_one]
    exact hi h0
  refine ⟨f', ?_⟩
  ext ⟨i, m⟩
  simp only [dihedralGridFun_apply, directSumIntVertex_apply, f', Finsupp.onFinset_apply]
  have hpt : ∀ (γ : DihedralGroup 0) (a : ℤ),
      (match γ with
        | .r k => decide (m - zmod0ToInt k ≤ a)
        | .sr k => !decide (-zmod0ToInt k - m + 1 ≤ a)) =
        decide (m ≤ dihedralIntAct γ a) := by
    intro γ a
    cases γ with
    | r k =>
      simp only [dihedralIntAct_r, decide_eq_decide]
      omega
    | sr k =>
      simp only [dihedralIntAct_sr]
      by_cases h : -zmod0ToInt k - m + 1 ≤ a <;> simp [h] <;> omega
  exact hpt (g.1 i) (f i)

/-- Coordinatewise Hamming-isometric action of `directSumDihedralGroup` on
`directSumIntCubeSet`. -/
@[instance_reducible]
def directSumDihedralMulAction :
    MulAction directSumDihedralGroup directSumIntCubeSet where
  smul g v :=
    ⟨dihedralGridFun g.1 v.1, by
      obtain ⟨f, hf⟩ := mem_directSumIntCubeSet_iff.mp v.2
      obtain ⟨f', hf'⟩ := dihedralGridFun_directSumIntVertex g f
      rw [← hf, hf']
      exact mem_directSumIntCubeSet_iff.mpr ⟨f', rfl⟩⟩
  one_smul v := by
    apply Subtype.ext
    change dihedralGridFun (fun _ ↦ (1 : DihedralGroup 0)) v.1 = v.1
    exact dihedralGridFun_one v.1
  mul_smul g₁ g₂ v := by
    apply Subtype.ext
    exact dihedralGridFun_mul g₁.1 g₂.1 v.1

@[simp, grind =] lemma directSumDihedralMulAction_smul (g : directSumDihedralGroup)
    (v : directSumIntCubeSet) :
    ((let _ := directSumDihedralMulAction; g • v) : directSumIntCubeSet).1 =
      dihedralGridFun g.1 v.1 := by rfl

/-- The action of `directSumDihedralGroup` on `directSumIntCubeSet` is a Hamming action. -/
theorem isHammingAction_directSumDihedral :
    let _ := directSumDihedralMulAction
    IsHammingAction directSumDihedralGroup directSumIntCubeSet := by
  intro _
  rw [isHammingAction_iff]
  intro g u v
  exact ncard_diffSet_dihedralGridFun g.1 u.1 v.1

private lemma rollerSMul_directSumDihedral_apply (g : directSumDihedralGroup)
    (u : Roller directSumIntCubeSet) (i : ℕ) (m : ℤ) :
    let _ := isMedianCubeSet_directSumIntCubeSet
    let _ := directSumDihedralMulAction
    rollerSMul isHammingAction_directSumDihedral g u (i, m) =
      dihedralGridFun g.1 u (i, m) := by
  intro _ _
  have h := rollerSMul_eq_dihedralGridFun isHammingAction_directSumDihedral
    Subtype.val (fun g' v ↦ directSumDihedralMulAction_smul g' v) g u
  exact congrFun h (i, m)

/-- Every point `x : Roller directSumIntCubeSet` has an infinite `directSumDihedralGroup`-orbit
(`LeConte.tex:168`). -/
theorem infinite_orbit_directSumDihedral (x : Roller directSumIntCubeSet) :
    let _ := isMedianCubeSet_directSumIntCubeSet
    let _ := directSumDihedralMulAction
    let _ := rollerMulAction isHammingAction_directSumDihedral
    ¬ (MulAction.orbit directSumDihedralGroup x).Finite := by
  intro _ _ _ hfin
  let γ (k : ℕ) : DihedralGroup 0 :=
    if x (k, 0) = x (k, 1) then DihedralGroup.sr 0 else DihedralGroup.r 1
  let g (k : ℕ) : directSumDihedralGroup :=
    ⟨Function.update 1 k (γ k), (Set.finite_singleton k).subset fun j hj ↦ by
      rw [Set.mem_singleton_iff]
      by_contra hjk
      exact hj (Function.update_of_ne hjk _ _)⟩
  have hdiff (k : ℕ) : ∃ m : ℤ, (g k • x) (k, m) ≠ x (k, m) := by
    by_cases h01 : x (k, 0) = x (k, 1)
    · refine ⟨0, ?_⟩
      rw [rollerMulAction_smul, rollerSMul_directSumDihedral_apply]
      have hgk : (g k).1 k = DihedralGroup.sr 0 := by
        simp [g, γ, h01]
      simp only [dihedralGridFun_apply, hgk, zmod0ToInt_zero, neg_zero, sub_zero, zero_add, ← h01]
      exact Bool.not_ne_self _
    · refine ⟨1, ?_⟩
      rw [rollerMulAction_smul, rollerSMul_directSumDihedral_apply]
      have hgk : (g k).1 k = DihedralGroup.r 1 := by
        simp [g, γ, h01]
      simp only [dihedralGridFun_apply, hgk, zmod0ToInt_one, sub_self]
      exact h01
  have hsame {j k : ℕ} (hjk : j ≠ k) (m : ℤ) : (g j • x) (k, m) = x (k, m) := by
    rw [rollerMulAction_smul, rollerSMul_directSumDihedral_apply]
    have hgj : (g j).1 k = 1 := Function.update_of_ne hjk.symm _ _
    change dihedralGridFun (g j).1 x (k, m) = x (k, m)
    rw [dihedralGridFun_apply, hgj]
    change x (k, m - zmod0ToInt 0) = x (k, m)
    simp
  have hinj : Function.Injective (fun k : ℕ ↦ g k • x) := by
    intro k₁ k₂ heq
    by_contra hne
    obtain ⟨m, hm⟩ := hdiff k₁
    have hval := congrArg (fun y : Roller directSumIntCubeSet ↦ y (k₁, m)) heq
    rw [hsame (Ne.symm hne) m] at hval
    exact hm hval
  have hinf : (MulAction.orbit directSumDihedralGroup x).Infinite :=
    Set.infinite_of_injective_forall_mem hinj fun k ↦ MulAction.mem_orbit_iff.mpr ⟨g k, rfl⟩
  exact hinf hfin

/-- The bottom endpoint `fun _ ↦ false` in `Roller directSumIntCubeSet`. -/
def directSumNegInf : Roller directSumIntCubeSet where
  toFun _ := false
  mem_closure' := mem_roller_directSumIntCubeSet_iff.mpr fun _ _ _ _ h ↦ h

/-- The top endpoint `fun _ ↦ true` in `Roller directSumIntCubeSet`. -/
def directSumPosInf : Roller directSumIntCubeSet where
  toFun _ := true
  mem_closure' := mem_roller_directSumIntCubeSet_iff.mpr fun _ _ _ _ h ↦ h

@[simp, grind =] lemma directSumNegInf_apply (p : ℕ × ℤ) : directSumNegInf p = false := by rfl

@[simp, grind =] lemma directSumPosInf_apply (p : ℕ × ℤ) : directSumPosInf p = true := by rfl

/-- Every point of `Roller directSumIntCubeSet` lies in the Roller interval between
`directSumNegInf` and `directSumPosInf`. -/
theorem rollerInterval_directSumNegInf_directSumPosInf :
    let _ := isMedianCubeSet_directSumIntCubeSet
    rollerInterval directSumNegInf directSumPosInf = Set.univ := by
  intro _
  ext z
  simp only [mem_rollerInterval_iff, Set.mem_univ, iff_true]
  ext p
  rw [roller_median_apply]
  cases z p <;> rfl

/-- All of `Roller directSumIntCubeSet` is a single `directSumDihedralGroup`-invariant Roller
interval (`LeConte.tex:168`). -/
theorem isRollerInterval_univ_directSumIntCubeSet :
    let _ := isMedianCubeSet_directSumIntCubeSet
    IsRollerInterval (Set.univ : Set (Roller directSumIntCubeSet)) := by
  intro _
  rw [isRollerInterval_iff]
  exact ⟨directSumNegInf, directSumPosInf, rollerInterval_directSumNegInf_directSumPosInf.symm⟩

end DirectSumExample

end Papers.arxiv_2403_16360
