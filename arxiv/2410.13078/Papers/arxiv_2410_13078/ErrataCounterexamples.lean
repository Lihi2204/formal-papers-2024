module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Lambert, "A Topos-Theoretic
   Semantics of Intuitionistic Modal Logic with an Application to the Logic of Branching
   Spacetime", arXiv:2410.13078 (v1), https://arxiv.org/abs/2410.13078. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13078.ObviouslyUndivided
public import PaperLib.CategoryTheory.Logic.PresheafForcing
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Genuine-Carrier Errata Counterexamples for `arXiv:2410.13078v1`

Compiling, genuine-carrier counterexamples accompanying `README.md#formalization-notes` for
Michael J. Lambert's *A Topos-Theoretic Semantics of Intuitionistic Modal Logic with an Application
to the Logic of Branching Spacetime* (`arXiv:2410.13078v1`):

1. **Direct image membership (Lemma 2.4(2))**: `Fin 2 ⟶ PUnit.{1}` in `Type 0` gives `1 ∈ {0}`
   false while `() ∈ ∃_f {0}` is true.
2. **Transitivity of `ObviouslyUndivided` (Lemma 3.24)**: `NoPCPWorld` satisfies `HasChainInfima`
   and `DenselyOrdered`, yet `ObviouslyUndivided` at `zero` is not transitive without Belnap's
   Prior Choice Principle.
3. **Presheaf interior forcing (Proposition 4.1(1))**: in `(Fin 2)ᵒᵖ ⥤ Type 0`, checking
   `b ∈ X(1)` does not yield `1 ⊩ a ∈_X □φ`.
4. **Literal `H₁` diagram (Example 4.15)**: assigning `{h₁, h₂}` at `e₀` and `e_{-1}` makes
   `(∀_H φ)_{e_{-1}} = ⊤` rather than `∅`.
5. **Scott existence predicate and `∀_X` implication preservation (Section 4.3, Example 4.16)**:
   `scottExistsPred 𝒞 X` equals `trueConst X` (`□E_eq = E_eq` and `∀_X ◇E_eq ≤ ∀_X E_eq` hold
   identically); on `Fin 3` with `0 ~ 1` and `{2}` isolated, `∀_X (◇φ ⇒ φ) = falseConst` while
   `(∀_X ◇φ) ⇒ (∀_X φ) = trueConst`.
6. **Non-antisymmetric internal preorder model (Definition 2.11)**:
   `boolIndiscreteIs4OrderPreorder` equips `Bool` in `Type 0` with the indiscrete preorder `⊤`,
   strictly violating antisymmetry and `⊤ ≫ d = ⊤` while satisfying `Is4OrderPreorder` and
   validating all `(IS4)`-derivable formulas up to preorder equivalence.
7. **Proper maximal directed subsets on directed worlds (Definition 2.17)**:
   On `PUnit`, `Set.univ` is directed, so no proper subset is maximal among directed subsets and
   the unique proper subset `∅` fails `() ∈ ∅`.

## Main declarations

- `Papers.arxiv_2410_13078.fin2_to_punit_not_mono`,
  `Papers.arxiv_2410_13078.existsImage_memPred_ne_counterexample`
- `Papers.arxiv_2410_13078.NoPCPWorld`,
  `Papers.arxiv_2410_13078.obviouslyUndivided_not_equivalence_without_priorChoice`
- `Papers.arxiv_2410_13078.sierpinskiSplitPresheaf`,
  `Papers.arxiv_2410_13078.presheaf_box_stage_only_counterexample`
- `Papers.arxiv_2410_13078.h1LiteralSubobject`,
  `Papers.arxiv_2410_13078.h1Literal_forall_eNeg1_eq_top`
- `Papers.arxiv_2410_13078.scottExistsPred`,
  `Papers.arxiv_2410_13078.scottExistsPred_presheaf_eq_trueConst`,
  `Papers.arxiv_2410_13078.scottExistsPred_box_eq`,
  `Papers.arxiv_2410_13078.scottExistsPred_forall_diamond_le_forall`,
  `Papers.arxiv_2410_13078.forall_imp_not_preserved_counterexample`
- `Papers.arxiv_2410_13078.boolIndiscreteIs4OrderPreorder`,
  `Papers.arxiv_2410_13078.boolIndiscrete_not_antisymm_and_d_top_ne`
- `Papers.arxiv_2410_13078.no_proper_maximal_directed_on_punit`

## Source correspondence

- Compiled source `main.tex` (`arXiv:2410.13078v1`):
  - Lemma 2.4(2) (`main.tex` L514): `existsImage_memPred_ne_counterexample`.
  - Definition 2.11 (`main.tex` L672–686):
    `boolIndiscreteIs4OrderPreorder`, `boolIndiscrete_not_antisymm_and_d_top_ne`.
  - `§2.4` Definition 2.17 (`main.tex` L784–795): `no_proper_maximal_directed_on_punit`.
  - Lemma 3.24 (`main.tex` L1678–1686): `obviouslyUndivided_not_equivalence_without_priorChoice`.
  - Proposition 4.1(1) (`main.tex` L1784): `presheaf_box_stage_only_counterexample`.
  - Example 4.15 (`main.tex` L2525–2573): `h1Literal_forall_eNeg1_eq_top`.
  - `§4.3` & Example 4.16 (`main.tex` L2595–2603, L2650–2662):
    `scottExistsPred_presheaf_eq_trueConst`, `scottExistsPred_box_eq`,
    `scottExistsPred_forall_diamond_le_forall`, `forall_imp_not_preserved_counterexample`.

## Formalization Notes

- Establishes sharpness of all repairs documented in `README.md#formalization-notes`.
-/

public section

universe v u

namespace Papers.arxiv_2410_13078

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Subobject
open CategoryTheory.ConcreteCategory

/-! ### 1. Counterexample to Direct Image Membership Equality -/

/-- The constant map `Fin 2 ⟶ PUnit.{1}` in `Type 0` is not a monomorphism. -/
theorem fin2_to_punit_not_mono : ¬ Mono (↾fun _ : Fin 2 ↦ PUnit.unit) := fun hm ↦ by
  let f : (Fin 2 : Type 0) ⟶ PUnit.{1} := ↾fun _ ↦ PUnit.unit
  have _ : Mono f := hm
  have heq : (↾fun _ : PUnit.{1} ↦ (0 : Fin 2)) ≫ f = (↾fun _ ↦ (1 : Fin 2)) ≫ f :=
    ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl
  exact absurd (ConcreteCategory.congr_hom ((cancel_mono f).mp heq) PUnit.unit) (by decide)

/-- Counterexample to direct-image membership equality: for `f : Fin 2 ⟶ PUnit.{1}` in `Type 0`
with `a = 1` and `s = {0}`, `(a ∈ s)` is false while `(f(a) ∈ ∃_f(s))` is true. -/
theorem existsImage_memPred_ne_counterexample :
    let 𝒞 := Types.classifier.{0}; let A : Type 0 := Fin 2; let B : Type 0 := PUnit.{1}
    let P_A := 𝒞.powerObject A; let P_B := 𝒞.powerObject B
    let f : A ⟶ B := ↾fun _ ↦ PUnit.unit; let a : PUnit.{1} ⟶ A := ↾fun _ ↦ (1 : Fin 2)
    let s : PUnit.{1} ⟶ P_A.obj :=
      P_A.transpose (Limits.prod.lift (↾fun _ ↦ (0 : Fin 2)) (𝟙 PUnit.{1}))
    Limits.prod.lift a s ≫ P_A.memPred 𝒞 ≠ 𝒞.trueConst PUnit.{1} ∧
      Limits.prod.lift (a ≫ f) (s ≫ P_A.existsImage P_B f) ≫ P_B.memPred 𝒞 =
        𝒞.trueConst PUnit.{1} ∧
      Limits.prod.lift a s ≫ P_A.memPred 𝒞 ≠
        Limits.prod.lift (a ≫ f) (s ≫ P_A.existsImage P_B f) ≫ P_B.memPred 𝒞 := by
  let 𝒞 := Types.classifier.{0}; let A : Type 0 := Fin 2; let B : Type 0 := PUnit.{1}
  let P_A := 𝒞.powerObject A; let P_B := 𝒞.powerObject B
  let f : A ⟶ B := ↾fun _ ↦ PUnit.unit; let a : PUnit.{1} ⟶ A := ↾fun _ ↦ (1 : Fin 2)
  let m₀ : PUnit.{1} ⟶ Limits.prod A PUnit.{1} :=
    Limits.prod.lift (↾fun _ ↦ (0 : Fin 2)) (𝟙 PUnit.{1})
  let s : PUnit.{1} ⟶ P_A.obj := P_A.transpose m₀
  have _ : Mono m₀ := mono_of_mono_fac (Limits.prod.lift_snd (↾fun _ ↦ (0 : Fin 2)) (𝟙 B))
  have hlhs : Limits.prod.lift a s ≫ P_A.memPred 𝒞 ≠ 𝒞.trueConst B := fun htrue ↦ by
    have hcomp : Limits.prod.lift a s = Limits.prod.lift a (𝟙 B) ≫ Limits.prod.map (𝟙 A) s := by
      rw [Limits.prod.lift_map, comp_id, id_comp]
    rw [P_A.prod_lift_memPred_eq_trueConst_iff, hcomp, ← pullback_factors_iff,
      ← P_A.relEquiv_apply, show s = P_A.transpose m₀ from rfl, P_A.relEquiv_transpose,
      Subobject.mk_factors_iff] at htrue
    obtain ⟨k, hk⟩ := htrue
    have h1 : ConcreteCategory.hom (Limits.prod.lift a (𝟙 B) ≫ Limits.prod.fst) PUnit.unit =
        ConcreteCategory.hom (m₀ ≫ Limits.prod.fst) (ConcreteCategory.hom k PUnit.unit) :=
      congr_hom (hk =≫ Limits.prod.fst).symm PUnit.unit
    rw [Limits.prod.lift_fst, Limits.prod.lift_fst] at h1
    change (1 : Fin 2) = 0 at h1; exact absurd h1 (by decide)
  have hrhs : Limits.prod.lift (a ≫ f) (s ≫ P_A.existsImage P_B f) ≫ P_B.memPred 𝒞 =
      𝒞.trueConst B := by
    have _ : Regular (Type 0) := regularOfIsElementaryTopos (Type 0)
    rw [← Classifier.forces_def, Classifier.forces_existsImage_iff]
    refine ⟨B, 𝟙 B, inferInstance, ↾fun _ ↦ (0 : Fin 2),
      ConcreteCategory.ext (TypeCat.Fun.ext (funext fun _ ↦ rfl)), ?_⟩
    rw [id_comp, Classifier.forces_def, P_A.prod_lift_memPred_eq_trueConst_iff]
    have hcomp : Limits.prod.lift (↾fun _ : B ↦ (0 : Fin 2)) s = m₀ ≫ Limits.prod.map (𝟙 A) s := by
      dsimp only [m₀]; rw [Limits.prod.lift_map, comp_id, id_comp]
    rw [hcomp, ← pullback_factors_iff, ← P_A.relEquiv_apply,
      show s = P_A.transpose m₀ from rfl, P_A.relEquiv_transpose]
    exact Subobject.mk_factors_self m₀
  exact ⟨hlhs, hrhs, fun heq ↦ hlhs (heq.trans hrhs)⟩

/-! ### 2. Counterexample to Transitivity of `ObviouslyUndivided` Without Prior Choice -/

/-- Branching spacetime poset satisfying `HasChainInfima` and `DenselyOrdered` in which Belnap's
Prior Choice Principle fails, breaking transitivity of `ObviouslyUndivided` at `zero`. -/
inductive NoPCPWorld : Type where
  | zero : NoPCPWorld
  | lower : Bool → { x : ℝ // 0 < x ∧ x < 1 } → NoPCPWorld
  | upper : Fin 3 → { x : ℝ // 1 ≤ x ∧ x < 2 } → NoPCPWorld

namespace NoPCPWorld

/-- Canonical partial order on `NoPCPWorld`: `zero` is bottom, `lower false < upper 0, 1`, and
`lower true < upper 1, 2`, with the real order along each branch. -/
instance instPartialOrder : PartialOrder NoPCPWorld where
  le x y := match x, y with
    | .zero, _ => True
    | .lower b₁ t, .lower b₂ u => b₁ = b₂ ∧ t.1 ≤ u.1
    | .lower b _, .upper k _ => k = 1 ∨ (b = false ∧ k = 0) ∨ (b = true ∧ k = 2)
    | .upper k₁ t, .upper k₂ u => k₁ = k₂ ∧ t.1 ≤ u.1
    | _, _ => False
  le_refl x := by cases x with | zero => trivial | lower _ _ | upper _ _ => exact ⟨rfl, le_rfl⟩
  le_trans x y z hxy hyz := by
    cases x with
    | zero => trivial
    | lower _ _ =>
      cases y with
      | lower _ _ =>
        rcases hxy with ⟨rfl, htu⟩
        cases z with
        | lower _ _ => exact ⟨hyz.1, htu.trans hyz.2⟩ | upper _ _ => exact hyz
        | zero => exact False.elim hyz
      | upper _ _ =>
        cases z with
        | upper _ _ => rcases hyz with ⟨rfl, _⟩; exact hxy
        | zero | lower _ _ => exact False.elim hyz
      | zero => exact False.elim hxy
    | upper _ _ =>
      cases y with
      | upper _ _ =>
        rcases hxy with ⟨rfl, htu⟩
        cases z with
        | upper _ _ => exact ⟨hyz.1, htu.trans hyz.2⟩ | zero | lower _ _ => exact False.elim hyz
      | zero | lower _ _ => exact False.elim hxy
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;> first
      | rfl | (rcases hxy with ⟨rfl, h1⟩; exact congrArg _ (Subtype.ext (h1.antisymm hyx.2)))
      | contradiction

/-- Real-valued time coordinate on `NoPCPWorld`. -/
def coord : NoPCPWorld → ℝ | .zero => 0 | .lower _ t | .upper _ t => t.1

/-- `NoPCPWorld.coord` is monotone with respect to the partial order on `NoPCPWorld`. -/
theorem monotone_coord : Monotone coord := fun x y hxy ↦ by
  cases x with
  | zero =>
    cases y with
    | zero => exact le_rfl
    | lower _ u => exact u.2.1.le
    | upper _ u => exact zero_le_one.trans u.2.1
  | lower _ t =>
    cases y with
    | lower _ _ => exact hxy.2
    | upper _ u => exact t.2.2.le.trans u.2.1
    | zero => exact False.elim hxy
  | upper _ _ => cases y with | upper _ _ => exact hxy.2 | zero | lower _ _ => exact False.elim hxy

private lemma open_mid_lt {a b : ℝ} (h : a < b) : a < (a + b) / 2 ∧ (a + b) / 2 < b :=
  ⟨left_lt_add_div_two.mpr h, add_div_two_lt_right.mpr h⟩

/-- `NoPCPWorld` is densely ordered. -/
instance instDenselyOrdered : DenselyOrdered NoPCPWorld where
  dense x y hxy := by
    have hle : x ≤ y := hxy.le; have hnot : ¬ y ≤ x := hxy.not_ge
    cases x with
    | zero =>
      cases y with
      | zero => exact absurd hle hnot
      | lower b u =>
        exact ⟨.lower b ⟨u.1 / 2, half_pos u.2.1, (half_lt_self u.2.1).trans u.2.2⟩,
          ⟨trivial, id⟩, ⟨⟨rfl, (half_lt_self u.2.1).le⟩, fun h ↦ (half_lt_self u.2.1).not_ge h.2⟩⟩
      | upper k _ =>
        exact ⟨.lower (decide (k = 2)) ⟨1 / 2, one_half_pos, one_half_lt_one⟩,
          ⟨trivial, id⟩, ⟨by fin_cases k <;> simp, id⟩⟩
    | lower b₁ t =>
      cases y with
      | lower _ u =>
        rcases hle with ⟨rfl, htu⟩
        obtain ⟨htm, hmu⟩ := open_mid_lt (lt_iff_le_not_ge.mpr ⟨htu, fun h ↦ hnot ⟨rfl, h⟩⟩)
        exact ⟨.lower b₁ ⟨_, t.2.1.trans htm, hmu.trans u.2.2⟩,
          ⟨⟨rfl, htm.le⟩, fun h ↦ htm.not_ge h.2⟩, ⟨⟨rfl, hmu.le⟩, fun h ↦ hmu.not_ge h.2⟩⟩
      | upper _ _ =>
        obtain ⟨htm, hm1⟩ := open_mid_lt t.2.2
        exact ⟨.lower b₁ ⟨_, t.2.1.trans htm, hm1⟩,
          ⟨⟨rfl, htm.le⟩, fun h ↦ htm.not_ge h.2⟩, ⟨hle, id⟩⟩
      | zero => exact absurd hle False.elim
    | upper k₁ t =>
      cases y with
      | upper _ u =>
        rcases hle with ⟨rfl, htu⟩
        obtain ⟨htm, hmu⟩ := open_mid_lt (lt_iff_le_not_ge.mpr ⟨htu, fun h ↦ hnot ⟨rfl, h⟩⟩)
        exact ⟨.upper k₁ ⟨_, t.2.1.trans htm.le, hmu.trans u.2.2⟩,
          ⟨⟨rfl, htm.le⟩, fun h ↦ htm.not_ge h.2⟩, ⟨⟨rfl, hmu.le⟩, fun h ↦ hmu.not_ge h.2⟩⟩
      | zero | lower _ _ => exact absurd hle False.elim

private lemma glb_zero_of_sInf_eq_zero {C : Set NoPCPWorld} (hne : C.Nonempty)
    (hs : sInf (coord '' C) = 0) : IsGLB C .zero := by
  refine ⟨fun _ _ ↦ trivial, fun w hw ↦ ?_⟩
  cases w with
  | zero => trivial
  | lower _ t =>
    obtain ⟨_, ⟨y, hy, rfl⟩, hyw⟩ := exists_lt_of_csInf_lt (hne.image coord) (hs.trans_lt t.2.1)
    exact absurd (monotone_coord (hw hy)) (not_le_of_gt hyw)
  | upper _ t =>
    obtain ⟨_, ⟨y, hy, rfl⟩, hyw⟩ :=
      exists_lt_of_csInf_lt (hne.image coord) (hs.trans_lt (zero_lt_one.trans_le t.2.1))
    exact absurd (monotone_coord (hw hy)) (not_le_of_gt hyw)

/-- `NoPCPWorld` satisfies existence of chain infima (`HasChainInfima`). -/
instance instHasChainInfima : HasChainInfima NoPCPWorld where
  exists_isGLB_of_chain C hne hch _ := by
    let S : Set ℝ := coord '' C; have hSne : S.Nonempty := hne.image coord
    have h0bdd : ∀ r ∈ S, 0 ≤ r := fun _ ⟨y, _, h⟩ ↦
      h ▸ monotone_coord (by cases y <;> trivial : .zero ≤ y)
    have hSbdd : BddBelow S := ⟨0, h0bdd⟩
    have hlb_le : ∀ w, (∀ y ∈ C, w ≤ y) → w.coord ≤ sInf S := fun w hw ↦
      le_csInf hSne fun _ ⟨y, hy, h⟩ ↦ h ▸ monotone_coord (hw y hy)
    by_cases h0 : .zero ∈ C
    · exact ⟨.zero, fun _ _ ↦ trivial, fun _ hw ↦ hw h0⟩
    · by_cases hl : ∃ b₀ t₀, .lower b₀ t₀ ∈ C
      · obtain ⟨b₀, t₀, ht₀⟩ := hl
        rcases eq_or_lt_of_le (le_csInf hSne h0bdd) with hs0 | hspos
        · exact ⟨.zero, glb_zero_of_sInf_eq_zero hne hs0.symm⟩
        · have hs1 : sInf S < 1 := (csInf_le hSbdd ⟨_, ht₀, rfl⟩).trans_lt t₀.2.2
          refine ⟨.lower b₀ ⟨sInf S, hspos, hs1⟩, fun y hy ↦ ?_, fun w hw ↦ ?_⟩
          · cases y with
            | zero => exact absurd hy h0
            | lower b u =>
              rcases hch.total ht₀ hy with h | h <;>
                [exact ⟨h.1, csInf_le hSbdd ⟨.lower b u, hy, rfl⟩⟩;
                 exact ⟨h.1.symm, csInf_le hSbdd ⟨.lower b u, hy, rfl⟩⟩]
            | upper _ _ => rcases hch.total ht₀ hy with h | h <;> [exact h; exact False.elim h]
          · have hwt0 : w ≤ .lower b₀ t₀ := hw ht₀
            cases w with
            | zero => trivial
            | lower _ _ => exact ⟨hwt0.1, hlb_le _ hw⟩
            | upper _ _ => exact False.elim hwt0
      · obtain ⟨y₀, hy₀⟩ := hne
        cases y₀ with
        | zero => exact absurd hy₀ h0 | lower b₀ t₀ => exact absurd ⟨b₀, t₀, hy₀⟩ hl
        | upper k₀ u₀ =>
          have honly : ∀ y ∈ C, ∃ u, y = .upper k₀ u := fun y hy ↦ by
            cases y with
            | zero => exact absurd hy h0 | lower b t => exact absurd ⟨b, t, hy⟩ hl
            | upper _ u =>
              rcases hch.total hy₀ hy with h | h <;>
                [exact ⟨u, by cases h.1; rfl⟩; exact ⟨u, by cases h.1.symm; rfl⟩]
          have h1s : 1 ≤ sInf S := le_csInf hSne fun _ ⟨y, hy, h⟩ ↦ by
            obtain ⟨u, rfl⟩ := honly y hy; exact h ▸ u.2.1
          have hs2 : sInf S < 2 := (csInf_le hSbdd ⟨_, hy₀, rfl⟩).trans_lt u₀.2.2
          refine ⟨.upper k₀ ⟨sInf S, h1s, hs2⟩, fun y hy ↦ ?_, fun w hw ↦ ?_⟩
          · obtain ⟨u, rfl⟩ := honly y hy; exact ⟨rfl, csInf_le hSbdd ⟨.upper k₀ u, hy, rfl⟩⟩
          · have hwu : w ≤ .upper k₀ u₀ := hw hy₀
            cases w with
            | zero => trivial | lower _ _ => exact hwu | upper _ _ => exact ⟨hwu.1, hlb_le _ hw⟩

/-- `NoPCPWorld` satisfies `HasChainInfima`. -/
theorem noPCPWorld_hasChainInfima : HasChainInfima NoPCPWorld := inferInstance

/-- `NoPCPWorld` is densely ordered. -/
theorem noPCPWorld_denselyOrdered : DenselyOrdered NoPCPWorld := inferInstance

private noncomputable def onePt : { x : ℝ // 1 ≤ x ∧ x < 2 } := ⟨1, le_rfl, one_lt_two⟩

private noncomputable def halfPt : { x : ℝ // 0 < x ∧ x < 1 } :=
  ⟨1 / 2, one_half_pos, one_half_lt_one⟩

private noncomputable def predHist (P : Bool → Prop) (k : Fin 3)
    (hbk : ∀ b, P b → NoPCPWorld.lower b halfPt ≤ NoPCPWorld.upper k onePt)
    (honly : ∀ b t u, NoPCPWorld.lower b t ≤ NoPCPWorld.upper k u → P b) :
    History NoPCPWorld where
  carrier := { w | w = .zero ∨ (∃ b t, P b ∧ w = .lower b t) ∨ (∃ u, w = .upper k u) }
  nonempty' := ⟨.zero, Or.inl rfl⟩
  directed' x hx y hy := by
    rcases hx with rfl | ⟨b₁, t, hb₁, rfl⟩ | ⟨u, rfl⟩ <;>
      rcases hy with rfl | ⟨b₂, s, hb₂, rfl⟩ | ⟨v, rfl⟩
    all_goals first
      | exact ⟨.upper k onePt, Or.inr (Or.inr ⟨onePt, rfl⟩), trivial, trivial⟩
      | exact ⟨.upper k onePt, Or.inr (Or.inr ⟨onePt, rfl⟩), hbk b₁ hb₁, trivial⟩
      | exact ⟨.upper k onePt, Or.inr (Or.inr ⟨onePt, rfl⟩), trivial, hbk b₂ hb₂⟩
      | exact ⟨.upper k onePt, Or.inr (Or.inr ⟨onePt, rfl⟩), hbk b₁ hb₁, hbk b₂ hb₂⟩
      | exact ⟨.upper k _, Or.inr (Or.inr ⟨_, rfl⟩), trivial, ⟨rfl, le_rfl⟩⟩
      | exact ⟨.upper k _, Or.inr (Or.inr ⟨_, rfl⟩), hbk b₁ hb₁, ⟨rfl, le_rfl⟩⟩
      | exact ⟨.upper k _, Or.inr (Or.inr ⟨_, rfl⟩), ⟨rfl, le_rfl⟩, trivial⟩
      | exact ⟨.upper k _, Or.inr (Or.inr ⟨_, rfl⟩), ⟨rfl, le_rfl⟩, hbk b₂ hb₂⟩
      | exact ⟨.upper k ⟨max u.1 v.1, le_max_of_le_left u.2.1, max_lt u.2.2 v.2.2⟩,
          Or.inr (Or.inr ⟨_, rfl⟩), ⟨rfl, le_max_left u.1 v.1⟩, ⟨rfl, le_max_right u.1 v.1⟩⟩
  maximal' D hD hsub := by
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ hsub hx⟩
    obtain ⟨z, _, hxz, hdz⟩ := hD x hx (.upper k onePt) (hsub (Or.inr (Or.inr ⟨onePt, rfl⟩)))
    cases z with
    | upper _ u =>
      rcases hdz with ⟨rfl, _⟩
      cases x with
      | zero => exact Or.inl rfl
      | lower b' t => exact Or.inr (Or.inl ⟨b', t, honly b' t u hxz, rfl⟩)
      | upper _ w => rcases hxz with ⟨rfl, _⟩; exact Or.inr (Or.inr ⟨w, rfl⟩)
    | zero | lower _ _ => exact absurd hdz False.elim

/-- First history `h₁` in `NoPCPWorld`: `{zero} ∪ lower false ∪ upper 0`. -/
noncomputable def hist1 : History NoPCPWorld :=
  predHist (· = false) 0 (fun _ hb ↦ hb ▸ Or.inr (Or.inl ⟨rfl, rfl⟩)) fun _ _ _ h ↦ by
    rcases h with h | ⟨rfl, _⟩ | ⟨_, h⟩
    · exact absurd h (by decide)
    · rfl
    · exact absurd h (by decide)

/-- Second history `h₂` in `NoPCPWorld`: `{zero} ∪ lower false ∪ lower true ∪ upper 1`. -/
noncomputable def hist2 : History NoPCPWorld :=
  predHist (fun _ ↦ True) 1 (fun _ _ ↦ Or.inl rfl) fun _ _ _ _ ↦ trivial

/-- Third history `h₃` in `NoPCPWorld`: `{zero} ∪ lower true ∪ upper 2`. -/
noncomputable def hist3 : History NoPCPWorld :=
  predHist (· = true) 2 (fun _ hb ↦ hb ▸ Or.inr (Or.inr ⟨rfl, rfl⟩)) fun _ _ _ h ↦ by
    rcases h with h | ⟨_, h⟩ | ⟨rfl, _⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · rfl

end NoPCPWorld

/-- Without Belnap's Prior Choice Principle, `NoPCPWorld` satisfies `HasChainInfima` and
`DenselyOrdered`, yet `ObviouslyUndivided NoPCPWorld.zero` fails transitivity (hence is not an
equivalence relation). -/
theorem obviouslyUndivided_not_equivalence_without_priorChoice :
    HasChainInfima NoPCPWorld ∧ DenselyOrdered NoPCPWorld ∧
      ∃ e : NoPCPWorld, ¬ _root_.Equivalence (ObviouslyUndivided e) := by
  refine ⟨NoPCPWorld.noPCPWorld_hasChainInfima, NoPCPWorld.noPCPWorld_denselyOrdered,
    .zero, fun heqv ↦ ?_⟩
  let h₁ : { H : History NoPCPWorld // NoPCPWorld.zero ∈ H } := ⟨NoPCPWorld.hist1, Or.inl rfl⟩
  let h₂ : { H : History NoPCPWorld // NoPCPWorld.zero ∈ H } := ⟨NoPCPWorld.hist2, Or.inl rfl⟩
  let h₃ : { H : History NoPCPWorld // NoPCPWorld.zero ∈ H } := ⟨NoPCPWorld.hist3, Or.inl rfl⟩
  have h12 : ObviouslyUndivided NoPCPWorld.zero h₁ h₂ := (obviouslyUndivided_iff _ _ _).mpr fun _ ↦
    ⟨.lower false NoPCPWorld.halfPt, ⟨trivial, id⟩,
      Or.inr (Or.inl ⟨false, _, rfl, rfl⟩), Or.inr (Or.inl ⟨false, _, trivial, rfl⟩)⟩
  have h23 : ObviouslyUndivided NoPCPWorld.zero h₂ h₃ := (obviouslyUndivided_iff _ _ _).mpr fun _ ↦
    ⟨.lower true NoPCPWorld.halfPt, ⟨trivial, id⟩,
      Or.inr (Or.inl ⟨true, _, trivial, rfl⟩), Or.inr (Or.inl ⟨true, _, rfl, rfl⟩)⟩
  have h13 : ObviouslyUndivided NoPCPWorld.zero h₁ h₃ := heqv.trans h12 h23
  rw [obviouslyUndivided_iff] at h13
  obtain ⟨e', hee', he1, he3⟩ := h13 ⟨.lower false NoPCPWorld.halfPt, ⟨trivial, id⟩⟩
  cases e' with
  | zero => exact hee'.ne rfl
  | lower b _ =>
    cases b
    · rcases he3 with h | ⟨_, _, hb, h⟩ | ⟨_, h⟩ <;> cases h; cases hb
    · rcases he1 with h | ⟨_, _, hb, h⟩ | ⟨_, h⟩ <;> cases h; cases hb
  | upper k _ =>
    fin_cases k <;> [rcases he3 with h | ⟨_, _, _, h⟩ | ⟨_, h⟩;
      rcases he1 with h | ⟨_, _, _, h⟩ | ⟨_, h⟩;
      rcases he1 with h | ⟨_, _, _, h⟩ | ⟨_, h⟩] <;> cases h

/-! ### 3. Counterexample to Stage-Only Presheaf Interior Forcing -/

/-- Fiber objects of `sierpinskiSplitPresheaf`: `Bool` at `0` and `PUnit.{1}` at `1`. -/
@[expose] def sierpinskiSplitObj : Fin 2 → Type 0
  | ⟨0, _⟩ => Bool | ⟨1, _⟩ => PUnit.{1} | ⟨_ + 2, _⟩ => False.elim (by omega)

/-- Restriction maps of `sierpinskiSplitPresheaf`, mapping the unique element at `1` to `false`. -/
@[expose] def sierpinskiSplitMap : ∀ {c d : Fin 2}, (d ⟶ c) →
    sierpinskiSplitObj c → sierpinskiSplitObj d
  | ⟨0, _⟩, ⟨0, _⟩, _, x => x
  | ⟨1, _⟩, ⟨0, _⟩, _, _ => false
  | ⟨1, _⟩, ⟨1, _⟩, _, _ => PUnit.unit
  | ⟨0, _⟩, ⟨1, _⟩, f, _ => False.elim (by have h := Fin.le_def.mp (leOfHom f); dsimp at h; omega)
  | ⟨_ + 2, _⟩, _, _, _ | _, ⟨_ + 2, _⟩, _, _ => False.elim (by omega)

/-- Presheaf `X : (Fin 2)ᵒᵖ ⥤ Type 0` with `X(1) = PUnit`, `X(0) = Bool`, and restriction
sending the unique element of `X(1)` to `false ∈ Bool`. -/
@[expose] def sierpinskiSplitPresheaf : (Fin 2)ᵒᵖ ⥤ Type 0 where
  obj c := sierpinskiSplitObj c.unop
  map f := TypeCat.ofHom (sierpinskiSplitMap f.unop)
  map_id c := by
    rcases c with ⟨⟨i, hi⟩⟩; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
  map_comp {X Y Z} f g := by
    rcases X with ⟨⟨i, hi⟩⟩; rcases Y with ⟨⟨j, hj⟩⟩; rcases Z with ⟨⟨k, hk⟩⟩
    have hji : j ≤ i := Fin.le_def.mp (leOfHom f.unop)
    have hkj : k ≤ j := Fin.le_def.mp (leOfHom g.unop)
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;>
      first | rfl | exact False.elim (by omega)

/-- Stage-wise subsets of `sierpinskiSplitPresheaf`: `{false}` at `0` and `Set.univ` at `1`. -/
@[expose] def sierpinskiSplitSet : ∀ i : Fin 2, Set (sierpinskiSplitObj i)
  | ⟨0, _⟩ => { b : Bool | b = false } | ⟨1, _⟩ => Set.univ | ⟨_ + 2, _⟩ => False.elim (by omega)

/-- Subfunctor of `sierpinskiSplitPresheaf` picking `{false}` at stage `0` and `Set.univ` at `1`. -/
@[expose] def sierpinskiSplitSubfunctor : Subfunctor sierpinskiSplitPresheaf where
  obj c := sierpinskiSplitSet c.unop
  map {c d} f _ hx := by
    rcases c with ⟨⟨i, hi⟩⟩; rcases d with ⟨⟨j, hj⟩⟩
    have hji : j ≤ i := Fin.le_def.mp (leOfHom f.unop)
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact hx
    · exact False.elim (by omega)
    · rfl
    · trivial

private lemma presheaf_box_stage_only_not_forces
    (𝒞 : Subobject.Classifier ((Fin 2)ᵒᵖ ⥤ Type 0)) (h𝒞 : 𝒞 = Presheaf.classifier (Fin 2))
    (P_X : PowerObject sierpinskiSplitPresheaf) (P_PX : PowerObject P_X.obj)
    (hPX : P_X = 𝒞.powerObject sierpinskiSplitPresheaf)
    (a : sierpinskiSplitPresheaf.obj (Opposite.op (1 : Fin 2)))
    (φ : sierpinskiSplitPresheaf ⟶ 𝒞.Ω) (hφ : φ = 𝒞.χ sierpinskiSplitSubfunctor.ι) :
    ¬ 𝒞.Forces (Limits.prod.lift (uliftYonedaEquiv.{0}.symm a)
        (terminal.from (uliftYoneda.{0}.obj (1 : Fin 2)) ≫
          P_X.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod _ (⊤_ _) ⟶ _) ≫ φ) ≫
          alexandrovInt 𝒞 P_X P_PX ⊤)) (P_X.memPred 𝒞) := by
  subst hφ hPX h𝒞; intro hbox
  let 𝒞₀ := Presheaf.classifier (Fin 2); let P₀ := 𝒞₀.powerObject sierpinskiSplitPresheaf
  let φ₀ : sierpinskiSplitPresheaf ⟶ 𝒞₀.Ω := 𝒞₀.χ sierpinskiSplitSubfunctor.ι
  let p : uliftYoneda.{0}.obj (0 : Fin 2) ⟶ uliftYoneda.{0}.obj (1 : Fin 2) :=
    uliftYoneda.map (homOfLE (by decide))
  let t₀ : sierpinskiSplitPresheaf.obj (Opposite.op (0 : Fin 2)) := true
  have hbox' : 𝒞₀.Forces (Limits.prod.lift (uliftYonedaEquiv.{0}.symm a)
      ((terminal.from (uliftYoneda.{0}.obj (1 : Fin 2)) ≫
        P₀.predTranspose 𝒞₀ ((Limits.prod.fst : Limits.prod _ (⊤_ _) ⟶ _) ≫ φ₀)) ≫
        alexandrovInt 𝒞₀ P₀ P_PX ⊤)) (P₀.memPred 𝒞₀) := by rwa [← assoc] at hbox
  rw [forces_memPred_alexandrovInt_iff] at hbox'
  have hmem := hbox' p (uliftYonedaEquiv.{0}.symm t₀) (Subobject.top_factors _)
  have hterm : p ≫ terminal.from (uliftYoneda.{0}.obj (1 : Fin 2)) =
      terminal.from (uliftYoneda.{0}.obj (0 : Fin 2)) := Subsingleton.elim _ _
  have hcomp : Limits.prod.lift (uliftYonedaEquiv.{0}.symm t₀)
      (p ≫ terminal.from (uliftYoneda.{0}.obj (1 : Fin 2)) ≫
        P₀.predTranspose 𝒞₀ ((Limits.prod.fst : Limits.prod _ (⊤_ _) ⟶ _) ≫ φ₀)) =
      Limits.prod.lift (uliftYonedaEquiv.{0}.symm t₀)
        (terminal.from (uliftYoneda.{0}.obj (0 : Fin 2))) ≫
        Limits.prod.map (𝟙 sierpinskiSplitPresheaf)
          (P₀.predTranspose 𝒞₀ ((Limits.prod.fst : Limits.prod _ (⊤_ _) ⟶ _) ≫ φ₀)) := by
    rw [← assoc, hterm, Limits.prod.lift_map, comp_id]
  rw [Classifier.forces_def, hcomp, assoc, P₀.prod_map_id_predTranspose_comp_memPred, ← assoc,
    Limits.prod.lift_fst, ← Classifier.forces_def,
    Classifier.presheaf_forces_uliftYoneda_iff] at hmem
  have hid : Sieve.arrows (φ₀.app (Opposite.op (0 : Fin 2)) t₀ : Sieve (0 : Fin 2))
      (𝟙 (0 : Fin 2)) := by rw [hmem]; trivial
  rw [Classifier.presheaf_χ_mem_iff] at hid
  obtain ⟨⟨z, hz⟩, hzeq⟩ := hid
  exact Bool.false_ne_true ((hz : (z : Bool) = false).symm.trans hzeq)

/-- Counterexample to stage-only presheaf interior forcing: at `c = 1` in `(Fin 2)ᵒᵖ ⥤ Type 0`
with `r = ⊤` on `sierpinskiSplitPresheaf`, every `b ∈ X(1)` forces `φ₁(b) = ⊤`, yet `1` does not
force `a ∈_X □φ` because `true ∈ X(0)` fails `φ₀` at the earlier stage `0 ⟶ 1`. -/
theorem presheaf_box_stage_only_counterexample :
    let 𝒞 := Presheaf.classifier (Fin 2); let X := sierpinskiSplitPresheaf
    let P_X := 𝒞.powerObject X; let P_PX := 𝒞.powerObject P_X.obj
    let r : Subobject (Limits.prod X X) := ⊤
    let φ : X ⟶ 𝒞.Ω := 𝒞.χ sierpinskiSplitSubfunctor.ι
    let a : X.obj (Opposite.op (1 : Fin 2)) := PUnit.unit
    (∀ b : X.obj (Opposite.op (1 : Fin 2)),
      r.presheafComponentRel (Opposite.op (1 : Fin 2)) a b →
        (φ.app (Opposite.op (1 : Fin 2)) b : Sieve (1 : Fin 2)) = (⊤ : Sieve (1 : Fin 2))) ∧
      ¬ 𝒞.Forces
        (Limits.prod.lift (uliftYonedaEquiv.{0}.symm a)
          (terminal.from (uliftYoneda.{0}.obj (1 : Fin 2)) ≫
            P_X.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod X (⊤_ _) ⟶ X) ≫ φ) ≫
            alexandrovInt 𝒞 P_X P_PX r))
        (P_X.memPred 𝒞) := by
  refine ⟨fun b _ ↦ Sieve.ext fun {d} _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩,
    presheaf_box_stage_only_not_forces _ rfl _ _ rfl _ _ rfl⟩
  rw [Classifier.presheaf_χ_mem_iff]
  rcases d with ⟨i, hi⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact ⟨⟨false, rfl⟩, rfl⟩
  · exact ⟨⟨PUnit.unit, trivial⟩, rfl⟩

/-! ### 4. Counterexample for Literal `H₁` Diagram in Barcan Converse Example -/

private def h1LiteralSubfunctor : Subfunctor (historiesPresheaf.{0} SimpleWorld) where
  obj e := match e.unop with
    | .eNeg1 | .e0 => Set.univ | .e1 => { h | h.1 = SimpleWorld.simpleH1 } | .e2 => ∅
  map {e₂ e₁} f _ hh := by
    rcases e₂ with ⟨u⟩; rcases e₁ with ⟨v⟩; have hle : v ≤ u := leOfHom f.unop
    cases u with
    | eNeg1 => cases v <;> trivial
    | e0 => cases v with | eNeg1 | e0 => trivial | e1 | e2 => exact absurd hle (by decide)
    | e1 =>
      cases v with | eNeg1 | e0 => trivial | e1 => exact hh | e2 => exact absurd hle (by decide)
    | e2 => exact False.elim hh

/-- Subobject of `historiesPresheaf SimpleWorld` assigning `{h₁}` at `e₁`, `{h₁, h₂}` at `e₀` and
`e_{-1}`, and `∅` at `e₂`. -/
noncomputable def h1LiteralSubobject : Subobject (historiesPresheaf.{0} SimpleWorld) :=
  Subobject.mk h1LiteralSubfunctor.ι

/-- Because `h1LiteralSubobject` includes `{h₁, h₂}` at `e_{-1}` (and `e₀`), its classifying
predicate satisfies `φ_{e_{-1}}(h₂) = ⊤` and `(∀_H φ)_{e_{-1}} = ⊤` rather than `⊥`. -/
theorem h1Literal_forall_eNeg1_eq_top :
    let 𝒞 := Presheaf.classifier SimpleWorld; let H := historiesPresheaf.{0} SimpleWorld
    let P_H := 𝒞.powerObject H; let φ : H ⟶ 𝒞.Ω := 𝒞.χ h1LiteralSubobject.arrow
    let φHat : 𝒞.Ω₀ ⟶ P_H.obj :=
      P_H.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod H 𝒞.Ω₀ ⟶ H) ≫ φ)
    (φ.app (Opposite.op SimpleWorld.eNeg1) ⟨SimpleWorld.simpleH2, by simp⟩ :
      Sieve SimpleWorld.eNeg1) = (⊤ : Sieve SimpleWorld.eNeg1) ∧
    ∀ t : 𝒞.Ω₀.obj (Opposite.op SimpleWorld.eNeg1),
      ((φHat ≫ P_H.forallMor 𝒞).app (Opposite.op SimpleWorld.eNeg1) t :
        Sieve SimpleWorld.eNeg1) = (⊤ : Sieve SimpleWorld.eNeg1) ∧
      ((φHat ≫ P_H.forallMor 𝒞).app (Opposite.op SimpleWorld.eNeg1) t :
        Sieve SimpleWorld.eNeg1) ≠ (⊥ : Sieve SimpleWorld.eNeg1) := by
  let 𝒞 := Presheaf.classifier SimpleWorld; let H := historiesPresheaf.{0} SimpleWorld
  let P_H := 𝒞.powerObject H; let φ : H ⟶ 𝒞.Ω := 𝒞.χ h1LiteralSubobject.arrow
  let φHat : 𝒞.Ω₀ ⟶ P_H.obj :=
    P_H.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod H 𝒞.Ω₀ ⟶ H) ≫ φ)
  have hrange : Subfunctor.range h1LiteralSubobject.arrow = h1LiteralSubfunctor :=
    Subfunctor.range_subobjectMk_ι h1LiteralSubfunctor
  have heNeg1_top : ∀ b : H.obj (Opposite.op SimpleWorld.eNeg1),
      (φ.app (Opposite.op SimpleWorld.eNeg1) b : Sieve SimpleWorld.eNeg1) =
        (⊤ : Sieve SimpleWorld.eNeg1) := fun b ↦ by
    refine Sieve.ext fun {d} f ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    rw [Classifier.presheaf_χ_mem_iff]
    have hd : d = SimpleWorld.eNeg1 := by
      have hle : d ≤ SimpleWorld.eNeg1 := leOfHom f
      cases d with | eNeg1 => rfl | e0 | e1 | e2 => exact absurd hle (by decide)
    subst hd
    have hmem : H.map f.op b ∈ (Subfunctor.range h1LiteralSubobject.arrow).obj
        (Opposite.op SimpleWorld.eNeg1) := by rw [hrange]; trivial
    exact hmem
  refine ⟨heNeg1_top ⟨SimpleWorld.simpleH2, by simp⟩, fun t ↦ ?_⟩
  have htop : ((φHat ≫ P_H.forallMor 𝒞).app (Opposite.op SimpleWorld.eNeg1) t :
      Sieve SimpleWorld.eNeg1) = (⊤ : Sieve SimpleWorld.eNeg1) := by
    let lhs : Sieve SimpleWorld.eNeg1 :=
      (φHat ≫ P_H.forallMor 𝒞).app (Opposite.op SimpleWorld.eNeg1) t
    change lhs = ⊤
    rw [← Sieve.id_mem_iff_eq_top,
      Classifier.presheaf_predTranspose_comp_forallMor_terminal_mem_iff]
    intro e g b
    have he : e = SimpleWorld.eNeg1 := by
      have hle : e ≤ SimpleWorld.eNeg1 := leOfHom g
      cases e with | eNeg1 => rfl | e0 | e1 | e2 => exact absurd hle (by decide)
    subst he; exact heNeg1_top b
  refine ⟨htop, fun hbot ↦ ?_⟩
  have hid : (⊤ : Sieve SimpleWorld.eNeg1).arrows (𝟙 SimpleWorld.eNeg1) := trivial
  rw [← htop, hbot] at hid; exact hid

/-! ### 5. Scott Existence Predicate and `∀_X` Implication Non-Preservation -/

section ScottExistence

variable {C : Type u} [Category.{v} C]

/-- Scott's internal existence predicate `E_eq(x) := ∃ y, x =_X y : X ⟶ 𝒞.Ω`. -/
@[expose] noncomputable def scottExistsPred [Regular C] (𝒞 : Subobject.Classifier C) (X : C) :
    X ⟶ 𝒞.Ω := 𝒞.existsProp (𝒞.eqPred X)

/-- Definitional unfolding of `scottExistsPred`. -/
theorem scottExistsPred_def [Regular C] (𝒞 : Subobject.Classifier C) (X : C) :
    scottExistsPred 𝒞 X = 𝒞.existsProp (𝒞.eqPred X) := rfl

private lemma braiding_comp_eqPred [HasFiniteLimits C] (𝒞 : Subobject.Classifier C) (X : C) :
    (Limits.prod.braiding X X).hom ≫ 𝒞.eqPred X = 𝒞.eqPred X := by
  apply (𝒞.predEquiv (Limits.prod X X)).injective
  refine eq_of_forall_le_iff fun R ↦ ?_
  rw [𝒞.le_predEquiv_iff, 𝒞.le_predEquiv_iff, ← assoc, ← Classifier.forces_def,
    ← Classifier.forces_def]
  have h1 : R.arrow ≫ (Limits.prod.braiding X X).hom =
      Limits.prod.lift (R.arrow ≫ Limits.prod.snd) (R.arrow ≫ Limits.prod.fst) := by
    apply Limits.prod.hom_ext <;> simp
  have h2 : R.arrow = Limits.prod.lift (R.arrow ≫ Limits.prod.fst) (R.arrow ≫ Limits.prod.snd) := by
    apply Limits.prod.hom_ext <;> simp
  rw [h1, Classifier.forces_eqPred_iff]
  conv_rhs => rw [h2, Classifier.forces_eqPred_iff]
  exact eq_comm

/-- The singleton-existential formulation `P_X.singleton ≫ P_X.existsMor 𝒞` agrees with
`scottExistsPred 𝒞 X`. -/
theorem singleton_comp_existsMor_eq_scottExistsPred [Regular C] (𝒞 : Subobject.Classifier C)
    {X : C} (P_X : PowerObject X) :
    P_X.singleton ≫ P_X.existsMor 𝒞 = scottExistsPred 𝒞 X := by
  have hsing : P_X.singleton =
      P_X.predTranspose 𝒞 ((Limits.prod.braiding X X).hom ≫ 𝒞.eqPred X) := by
    apply (P_X.relEquiv X).injective
    rw [P_X.relEquiv_singleton, P_X.predTranspose_def, P_X.relEquiv_transpose, Subobject.mk_arrow,
      braiding_comp_eqPred, Classifier.eqPred_def, 𝒞.predEquiv_χ]
  rw [hsing, Classifier.predTranspose_comp_existsMor_eq_existsProp, scottExistsPred_def]

/-- For total elements in any regular category with a subobject classifier, Scott's existence
predicate `scottExistsPred 𝒞 X` is identically equal to `𝒞.trueConst X`. -/
theorem scottExistsPred_eq_trueConst [Regular C] (𝒞 : Subobject.Classifier C) (X : C) :
    scottExistsPred 𝒞 X = 𝒞.trueConst X := by
  apply (𝒞.predEquiv X).injective
  rw [𝒞.predEquiv_trueConst, eq_top_iff, 𝒞.le_predEquiv_iff, ← Classifier.forces_def,
    scottExistsPred_def, Classifier.forces_existsProp_iff]
  refine ⟨((⊤ : Subobject X) : C), 𝟙 _, inferInstance, (⊤ : Subobject X).arrow, ?_⟩
  rw [id_comp, Classifier.forces_def, 𝒞.prod_lift_eqPred_eq_trueConst_iff]

/-- In any presheaf topos `Dᵒᵖ ⥤ Type (max u v)`, `scottExistsPred` coincides with `trueConst X`
(and `P_X.singleton ≫ P_X.existsMor` coincides with `trueConst X`). -/
theorem scottExistsPred_presheaf_eq_trueConst {D : Type u} [Category.{v} D]
    (X : Dᵒᵖ ⥤ Type (max u v)) :
    let 𝒞 := Presheaf.classifier D; let P_X := 𝒞.powerObject X
    scottExistsPred 𝒞 X = 𝒞.trueConst X ∧
      P_X.singleton ≫ P_X.existsMor 𝒞 = 𝒞.trueConst X := by
  have _ : EssentiallySmall.{max u v} D := inferInstance
  have _ : Regular (Dᵒᵖ ⥤ Type (max u v)) := regularOfIsElementaryTopos _
  exact ⟨scottExistsPred_eq_trueConst _ X,
    (singleton_comp_existsMor_eq_scottExistsPred _ _).trans (scottExistsPred_eq_trueConst _ X)⟩

private lemma scottExistsPred_transpose_eq_topHom [Regular C] (𝒞 : Subobject.Classifier C)
    {X : C} (P_X : PowerObject X) :
    P_X.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod X (⊤_ C) ⟶ X) ≫ scottExistsPred 𝒞 X) =
      P_X.topHom 𝒞 (⊤_ C) := by
  apply (P_X.relEquiv (⊤_ C)).injective
  rw [P_X.relEquiv_topHom, P_X.predTranspose_def, P_X.relEquiv_transpose, Subobject.mk_arrow,
    scottExistsPred_eq_trueConst, 𝒞.comp_trueConst, 𝒞.predEquiv_trueConst]

/-- Because `scottExistsPred = trueConst`, `□ E_eq = E_eq` holds identically in every presheaf
topos `Dᵒᵖ ⥤ Type (max u v)` for every relation `r`. -/
theorem scottExistsPred_box_eq {D : Type u} [Category.{v} D] (X : Dᵒᵖ ⥤ Type (max u v))
    (r : Subobject (Limits.prod X X)) :
    let 𝒞 := Presheaf.classifier D
    let P_X := 𝒞.powerObject X; let P_PX := 𝒞.powerObject P_X.obj
    let eHat : ⊤_ (Dᵒᵖ ⥤ Type (max u v)) ⟶ P_X.obj :=
      P_X.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod X (⊤_ _) ⟶ X) ≫ scottExistsPred 𝒞 X)
    eHat ≫ alexandrovInt 𝒞 P_X P_PX r = eHat := by
  have _ : EssentiallySmall.{max u v} D := inferInstance
  have _ : Regular (Dᵒᵖ ⥤ Type (max u v)) := regularOfIsElementaryTopos _
  let 𝒞 := Presheaf.classifier D; let P_X := 𝒞.powerObject X; let P_PX := 𝒞.powerObject P_X.obj
  have heq : P_X.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod X (⊤_ _) ⟶ X) ≫
        scottExistsPred 𝒞 X) = (powerObjectInternalHeytingAlgebra 𝒞 P_X).topMor :=
    (scottExistsPred_transpose_eq_topHom 𝒞 P_X).trans
      (powerObjectInternalHeytingAlgebra_topMor 𝒞 P_X).symm
  change P_X.predTranspose 𝒞 _ ≫ alexandrovInt 𝒞 P_X P_PX r = P_X.predTranspose 𝒞 _
  rw [heq]; exact alexandrovInt_top 𝒞 P_X P_PX r

/-- Moreover, `∀_X E_eq = ⊤` holds identically for Scott's existence predicate on total presheaf
elements, so `∀_X ◇E_eq ≤ ∀_X E_eq` holds unconditionally for every relation `r` (and when `r`
is reflexive, `∀_X ◇E_eq = ⊤` as well). -/
theorem scottExistsPred_forall_diamond_le_forall {D : Type u} [Category.{v} D]
    (X : Dᵒᵖ ⥤ Type (max u v)) (r : Subobject (Limits.prod X X)) :
    let 𝒞 := Presheaf.classifier D
    let P_X := 𝒞.powerObject X; let P_PX := 𝒞.powerObject P_X.obj; let P_Ω := 𝒞.powerObject 𝒞.Ω
    let eHat : ⊤_ (Dᵒᵖ ⥤ Type (max u v)) ⟶ P_X.obj :=
      P_X.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod X (⊤_ _) ⟶ X) ≫ scottExistsPred 𝒞 X)
    eHat ≫ P_X.forallMor 𝒞 = 𝒞.trueConst (⊤_ _) ∧
      𝒞.predEquiv (⊤_ _) ((eHat ≫ alexandrovCl 𝒞 P_X P_PX P_Ω r) ≫ P_X.forallMor 𝒞) ≤
        𝒞.predEquiv (⊤_ _) (eHat ≫ P_X.forallMor 𝒞) ∧
      (r.IsReflexiveRel →
        (eHat ≫ alexandrovCl 𝒞 P_X P_PX P_Ω r) ≫ P_X.forallMor 𝒞 = 𝒞.trueConst (⊤_ _)) := by
  have _ : EssentiallySmall.{max u v} D := inferInstance
  have _ : Regular (Dᵒᵖ ⥤ Type (max u v)) := regularOfIsElementaryTopos _
  let 𝒞 := Presheaf.classifier D
  let P_X := 𝒞.powerObject X; let P_PX := 𝒞.powerObject P_X.obj; let P_Ω := 𝒞.powerObject 𝒞.Ω
  let eHat : ⊤_ (Dᵒᵖ ⥤ Type (max u v)) ⟶ P_X.obj :=
    P_X.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod X (⊤_ _) ⟶ X) ≫ scottExistsPred 𝒞 X)
  have he_top : eHat = P_X.topHom 𝒞 (⊤_ _) := scottExistsPred_transpose_eq_topHom 𝒞 P_X
  have hrel_top : P_X.relEquiv (⊤_ _) eHat = ⊤ := he_top ▸ P_X.relEquiv_topHom 𝒞 (⊤_ _)
  have hforall_top : eHat ≫ P_X.forallMor 𝒞 = 𝒞.trueConst (⊤_ _) :=
    (P_X.comp_forallMor_eq_trueConst_iff 𝒞 eHat).mpr hrel_top
  refine ⟨hforall_top, ?_, fun hr ↦ ?_⟩
  · rw [hforall_top, 𝒞.predEquiv_trueConst]; exact le_top
  · rw [P_X.comp_forallMor_eq_trueConst_iff 𝒞, eq_top_iff, ← hrel_top,
      ← P_X.leRelSubobject_factors_iff 𝒞]
    have heq : Limits.prod.lift eHat (eHat ≫ alexandrovCl 𝒞 P_X P_PX P_Ω r) =
        eHat ≫ Limits.prod.lift (𝟙 P_X.obj) (alexandrovCl 𝒞 P_X P_PX P_Ω r) := by
      apply Limits.prod.hom_ext <;> simp
    rw [heq]; exact Subobject.factors_of_factors_right eHat (id_le_alexandrovCl 𝒞 P_X P_PX P_Ω hr)

end ScottExistence

section ForallImplicationCounterexample

private def fin3Rel (a b : Fin 3) : Prop := (a = 2 ∧ b = 2) ∨ (a ≠ 2 ∧ b ≠ 2)

private noncomputable def fin3EquivArrow :
    { z : Limits.prod (Fin 3) (Fin 3) //
        fin3Rel ((Limits.prod.fst : Limits.prod (Fin 3) (Fin 3) ⟶ Fin 3) z)
          ((Limits.prod.snd : Limits.prod (Fin 3) (Fin 3) ⟶ Fin 3) z) } ⟶
      Limits.prod (Fin 3) (Fin 3) := ↾Subtype.val

private lemma mono_fin3EquivArrow : Mono fin3EquivArrow :=
  (mono_iff_injective fin3EquivArrow).mpr Subtype.val_injective

/-- Internal equivalence relation on `Fin 3` in `Type 0` equating `0 ~ 1` with `{2}` isolated. -/
noncomputable def fin3EquivRel : Subobject (Limits.prod (Fin 3) (Fin 3)) :=
  have _ : Mono fin3EquivArrow := mono_fin3EquivArrow
  Subobject.mk fin3EquivArrow

private lemma fin3EquivRel_factors_iff {W : Type 0} (a b : W ⟶ Fin 3) :
    fin3EquivRel.Factors (Limits.prod.lift a b) ↔ ∀ w : W, fin3Rel (a w) (b w) := by
  have _ : Mono fin3EquivArrow := mono_fin3EquivArrow
  rw [fin3EquivRel, Subobject.mk_factors_iff]
  constructor
  · rintro ⟨k, hk⟩ w
    have h1 := congr_hom (hk =≫ Limits.prod.fst) w
    have h2 := congr_hom (hk =≫ Limits.prod.snd) w
    simp only [assoc, Limits.prod.lift_fst, Limits.prod.lift_snd,
      ConcreteCategory.comp_apply] at h1 h2
    have hkw := (k w).2; change fin3Rel _ _ at hkw; rwa [← h1, ← h2]
  · intro h
    refine ⟨↾fun w ↦ ⟨Limits.prod.lift a b w, ?_⟩,
      ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl⟩
    have h1 := congr_hom (Limits.prod.lift_fst a b) w
    have h2 := congr_hom (Limits.prod.lift_snd a b) w
    simp only [ConcreteCategory.comp_apply] at h1 h2
    change fin3Rel _ _; rw [h1, h2]; exact h w

/-- `fin3EquivRel` is an internal equivalence relation on `Fin 3` in `Type 0`. -/
theorem fin3EquivRel_isEquivRel : fin3EquivRel.IsEquivRel := by
  have _ : HasImages (Type 0) := hasImagesOfIsElementaryTopos (Type 0)
  rw [Subobject.isEquivRel_iff, Subobject.isReflexiveRel_iff_factors,
    Subobject.isSymmetricRel_iff_factors, Subobject.isTransitiveRel_iff_factors]
  refine ⟨fun W a ↦ ?_, fun W a b hab ↦ ?_, fun W a b c hab hbc ↦ ?_⟩
  · rw [fin3EquivRel_factors_iff]
    intro w; by_cases h : a w = 2 <;> [exact Or.inl ⟨h, h⟩; exact Or.inr ⟨h, h⟩]
  · rw [fin3EquivRel_factors_iff] at hab ⊢
    intro w
    rcases hab w with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> [exact Or.inl ⟨hb, ha⟩; exact Or.inr ⟨hb, ha⟩]
  · rw [fin3EquivRel_factors_iff] at hab hbc ⊢
    intro w; rcases hab w with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hbc w with ⟨hb', hc⟩ | ⟨hb', hc⟩
    · exact Or.inl ⟨ha, hc⟩
    · exact absurd hb hb'
    · exact absurd hb' hb
    · exact Or.inr ⟨ha, hc⟩

/-- Characteristic predicate of `{0}` inside `Fin 3`. -/
noncomputable def fin3ZeroPred : Fin 3 ⟶ Types.classifier.{0}.Ω :=
  have _ : Mono (↾fun _ : PUnit.{1} ↦ (0 : Fin 3)) :=
    (mono_iff_injective (↾fun _ : PUnit.{1} ↦ (0 : Fin 3))).mpr fun _ _ _ ↦ Subsingleton.elim _ _
  Types.classifier.{0}.χ (↾fun _ : PUnit.{1} ↦ (0 : Fin 3))

private lemma fin3ZeroPred_forces_iff (x : Fin 3) :
    Types.classifier.{0}.Forces (↾fun _ : PUnit.{1} ↦ x) fin3ZeroPred ↔ x = 0 := by
  have _ : Mono (↾fun _ : PUnit.{1} ↦ (0 : Fin 3)) :=
    (mono_iff_injective (↾fun _ : PUnit.{1} ↦ (0 : Fin 3))).mpr fun _ _ _ ↦ Subsingleton.elim _ _
  rw [fin3ZeroPred, Classifier.forces_χ_iff, Subobject.mk_factors_iff]
  constructor
  · rintro ⟨_, hk⟩; exact (congr_hom hk PUnit.unit).symm
  · rintro rfl; exact ⟨𝟙 PUnit.{1}, ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl⟩

private lemma punit_pred_eq_falseConst_of_ne_trueConst (p : PUnit.{1} ⟶ Types.classifier.{0}.Ω)
    (hne : p ≠ Types.classifier.{0}.trueConst PUnit.{1}) :
    p = Types.classifier.{0}.falseConst PUnit.{1} := by
  let 𝒞 := Types.classifier.{0}
  apply (𝒞.predEquiv PUnit.{1}).injective
  rw [𝒞.predEquiv_falseConst_of_strict PUnit.{1}, Subobject.bot_eq_initial_to]
  set S : Subobject PUnit.{1} := 𝒞.predEquiv PUnit.{1} p
  have hempty : IsEmpty (S : Type 0) := ⟨fun x ↦ hne <| by
    apply (𝒞.predEquiv PUnit.{1}).injective
    rw [𝒞.predEquiv_trueConst, eq_top_iff]
    refine Subobject.le_of_factors ?_
    let g : ((⊤ : Subobject PUnit.{1}) : Type 0) ⟶ (S : Type 0) := ↾fun _ ↦ x
    have hfac : S.Factors (g ≫ S.arrow) :=
      Subobject.factors_of_factors_right g (Subobject.factors_self S)
    have heq : g ≫ S.arrow = (⊤ : Subobject PUnit.{1}).arrow :=
      ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun _ ↦ Subsingleton.elim _ _
    rwa [heq] at hfac⟩
  apply le_antisymm
  · apply Subobject.le_of_factors; rw [Subobject.mk_factors_iff]
    exact ⟨↾fun x ↦ hempty.elim x,
      ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun x ↦ hempty.elim x⟩
  · rw [← Subobject.bot_eq_initial_to]; exact bot_le

/-- Counterexample to `∀_X` preserving implication: in `Type 0` on `Fin 3` equipped with
`fin3EquivRel` (`0 ~ 1` and `{2}` isolated) and `φ` classifying `{0}`, `∀_X (◇φ ⇒ φ)` evaluates
to `falseConst` (failing at `1`), whereas `(∀_X ◇φ) ⇒ (∀_X φ)` evaluates to `trueConst`
(since `∀_X ◇φ = falseConst`, failing at `2`). -/
theorem forall_imp_not_preserved_counterexample :
    let 𝒞 := Types.classifier.{0}; let X : Type 0 := Fin 3
    let P_X := 𝒞.powerObject X; let P_PX := 𝒞.powerObject P_X.obj; let P_Ω := 𝒞.powerObject 𝒞.Ω
    let φHat : PUnit.{1} ⟶ P_X.obj :=
      P_X.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod X PUnit.{1} ⟶ X) ≫ fin3ZeroPred)
    let diaφHat : PUnit.{1} ⟶ P_X.obj := φHat ≫ alexandrovCl 𝒞 P_X P_PX P_Ω fin3EquivRel
    let lhs : PUnit.{1} ⟶ 𝒞.Ω :=
      (Limits.prod.lift diaφHat φHat ≫ P_X.impHom 𝒞) ≫ P_X.forallMor 𝒞
    let rhs : PUnit.{1} ⟶ 𝒞.Ω :=
      Limits.prod.lift (diaφHat ≫ P_X.forallMor 𝒞) (φHat ≫ P_X.forallMor 𝒞) ≫ 𝒞.impHom
    lhs = 𝒞.falseConst PUnit.{1} ∧ rhs = 𝒞.trueConst PUnit.{1} ∧ lhs ≠ rhs := by
  have _ : Regular (Type 0) := regularOfIsElementaryTopos (Type 0)
  let 𝒞 := Types.classifier.{0}; let X : Type 0 := Fin 3
  let P_X := 𝒞.powerObject X; let P_PX := 𝒞.powerObject P_X.obj; let P_Ω := 𝒞.powerObject 𝒞.Ω
  let φHat : PUnit.{1} ⟶ P_X.obj :=
    P_X.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod X PUnit.{1} ⟶ X) ≫ fin3ZeroPred)
  let diaφHat : PUnit.{1} ⟶ P_X.obj := φHat ≫ alexandrovCl 𝒞 P_X P_PX P_Ω fin3EquivRel
  let lhs : PUnit.{1} ⟶ 𝒞.Ω :=
    (Limits.prod.lift diaφHat φHat ≫ P_X.impHom 𝒞) ≫ P_X.forallMor 𝒞
  let rhs : PUnit.{1} ⟶ 𝒞.Ω :=
    Limits.prod.lift (diaφHat ≫ P_X.forallMor 𝒞) (φHat ≫ P_X.forallMor 𝒞) ≫ 𝒞.impHom
  have hmem_φ : ∀ x : Fin 3,
      𝒞.Forces (Limits.prod.lift (↾fun _ : PUnit.{1} ↦ x) φHat) (P_X.memPred 𝒞) ↔ x = 0 := by
    intro x
    have hcomp : Limits.prod.lift (↾fun _ : PUnit.{1} ↦ x) φHat =
        Limits.prod.lift (↾fun _ : PUnit.{1} ↦ x) (𝟙 PUnit.{1}) ≫ Limits.prod.map (𝟙 X) φHat := by
      rw [Limits.prod.lift_map, comp_id, id_comp]
    rw [Classifier.forces_def, hcomp, assoc, P_X.prod_map_id_predTranspose_comp_memPred,
      ← assoc, Limits.prod.lift_fst, ← Classifier.forces_def, fin3ZeroPred_forces_iff]
  have hmem_dia : ∀ x : Fin 3,
      𝒞.Forces (Limits.prod.lift (↾fun _ : PUnit.{1} ↦ x) diaφHat) (P_X.memPred 𝒞) ↔
        ∃ y : Fin 3, fin3Rel x y ∧ y = 0 := by
    intro x
    have hcl := types_forces_alexandrovCl_iff fin3EquivRel φHat x
    dsimp only at hcl
    rw [show diaφHat = φHat ≫ alexandrovCl 𝒞 P_X P_PX P_Ω fin3EquivRel from rfl, hcl,
      mem_setAlexandrovCl_iff]
    exact ⟨fun ⟨y, hy, hy0⟩ ↦
        ⟨y, (fin3EquivRel_factors_iff _ _).mp hy PUnit.unit, (hmem_φ y).mp hy0⟩,
      fun ⟨_, hy, rfl⟩ ↦ ⟨0, (fin3EquivRel_factors_iff _ _).mpr fun _ ↦ hy, (hmem_φ 0).mpr rfl⟩⟩
  have hlhs : lhs = 𝒞.falseConst PUnit.{1} :=
    punit_pred_eq_falseConst_of_ne_trueConst lhs fun htrue ↦ by
      rw [PowerObject.comp_forallMor_eq_trueConst_iff 𝒞, P_X.relEquiv_prod_lift_impHom,
        eq_top_iff, 𝒞.le_subobjectHimp_iff, top_inf_eq,
        Classifier.powerObject_le_iff_forces_memPred 𝒞 P_X] at htrue
      have h1dia : 𝒞.Forces (Limits.prod.lift (↾fun _ : PUnit.{1} ↦ (1 : Fin 3))
          (𝟙 PUnit.{1} ≫ diaφHat)) (P_X.memPred 𝒞) := by
        rw [id_comp, hmem_dia]; exact ⟨0, Or.inr ⟨by decide, by decide⟩, rfl⟩
      have h1φ := htrue (𝟙 PUnit.{1}) (↾fun _ : PUnit.{1} ↦ (1 : Fin 3)) h1dia
      rw [id_comp, hmem_φ] at h1φ; exact absurd h1φ (by decide)
  have hdia_bot : diaφHat ≫ P_X.forallMor 𝒞 = 𝒞.falseConst PUnit.{1} :=
    punit_pred_eq_falseConst_of_ne_trueConst _ fun htrue ↦ by
      rw [PowerObject.comp_forallMor_eq_trueConst_iff 𝒞] at htrue
      have h2 : 𝒞.Forces (Limits.prod.lift (↾fun _ : PUnit.{1} ↦ (2 : Fin 3)) diaφHat)
          (P_X.memPred 𝒞) := by
        rw [Classifier.forces_def, P_X.prod_lift_memPred_eq_trueConst_iff]
        have hcomp : Limits.prod.lift (↾fun _ : PUnit.{1} ↦ (2 : Fin 3)) diaφHat =
            Limits.prod.lift (↾fun _ : PUnit.{1} ↦ (2 : Fin 3)) (𝟙 PUnit.{1}) ≫
              Limits.prod.map (𝟙 X) diaφHat := by rw [Limits.prod.lift_map, comp_id, id_comp]
        rw [hcomp, ← pullback_factors_iff, ← P_X.relEquiv_apply, htrue]
        exact Subobject.top_factors _
      obtain ⟨_, hy, rfl⟩ := (hmem_dia 2).mp h2
      rcases hy with ⟨_, h02⟩ | ⟨h22, _⟩ <;> [exact absurd h02 (by decide); exact h22 rfl]
  have hrhs : rhs = 𝒞.trueConst PUnit.{1} := by
    change Limits.prod.lift (diaφHat ≫ P_X.forallMor 𝒞) (φHat ≫ P_X.forallMor 𝒞) ≫
      𝒞.impHom = 𝒞.trueConst PUnit.{1}
    rw [hdia_bot, ← 𝒞.predEquiv_le_iff_impHom, 𝒞.predEquiv_falseConst_of_strict PUnit.{1}]
    exact bot_le
  refine ⟨hlhs, hrhs, fun heq ↦ ?_⟩
  change lhs = rhs at heq; rw [hlhs, hrhs] at heq
  have hbot_top : (⊥ : Subobject PUnit.{1}) = ⊤ := by
    rw [← 𝒞.predEquiv_falseConst_of_strict PUnit.{1}, heq, 𝒞.predEquiv_trueConst]
  have hfac : (⊥ : Subobject PUnit.{1}).Factors (𝟙 PUnit.{1}) := hbot_top ▸ Subobject.top_factors _
  rw [Subobject.bot_eq_initial_to, Subobject.mk_factors_iff] at hfac
  obtain ⟨k, _⟩ := hfac
  exact Empty.elim ((k ≫ initial.to Empty).hom PUnit.unit)

end ForallImplicationCounterexample

section PreorderAndHistoryWitnesses

/-- The indiscrete `(IS4)` categorical preorder model on `Bool` in `Type 0` (`rel := ⊤`,
`d := fun _ ↦ false`, `t := fun _ ↦ true`). It satisfies every axiom of `Is4OrderPreorder`
(Definition 2.11) without antisymmetry and without strict `topMor ≫ d = topMor`. -/
@[expose]
noncomputable def boolIndiscreteIs4OrderPreorder : Is4OrderPreorder (Type 0) Bool where
  preorder :=
    { rel := (⊤ : Subobject (Limits.prod Bool Bool))
      refl := (Subobject.isReflexiveRel_iff_factors _).mpr fun _ _ ↦ Subobject.top_factors _
      trans := fun _ _ _ _ _ _ ↦ Subobject.top_factors _
      topMor := ↾fun _ ↦ true
      botMor := ↾fun _ ↦ false
      meetMor := ↾fun z ↦
        (Limits.prod.fst : Limits.prod Bool Bool ⟶ Bool) z &&
          (Limits.prod.snd : Limits.prod Bool Bool ⟶ Bool) z
      joinMor := ↾fun z ↦
        (Limits.prod.fst : Limits.prod Bool Bool ⟶ Bool) z ||
          (Limits.prod.snd : Limits.prod Bool Bool ⟶ Bool) z
      himpMor := ↾fun z ↦
        !((Limits.prod.fst : Limits.prod Bool Bool ⟶ Bool) z) ||
          (Limits.prod.snd : Limits.prod Bool Bool ⟶ Bool) z
      le_top := fun _ _ ↦ Subobject.top_factors _
      bot_le := fun _ _ ↦ Subobject.top_factors _
      le_meet_iff := fun _ _ _ _ ↦ by
        simp only [Subobject.top_factors, and_self]
      join_le_iff := fun _ _ _ _ ↦ by
        simp only [Subobject.top_factors, and_self]
      le_himp_iff := fun _ _ _ _ ↦ by
        simp only [Subobject.top_factors] }
  d := ↾fun _ ↦ false
  t := ↾fun _ ↦ true
  d_comonad :=
    ⟨(Subobject.isInternalMonotone_iff_factors _ _ _).mpr fun _ _ _ _ ↦ Subobject.top_factors _,
      Subobject.top_factors _, Subobject.top_factors _⟩
  d_top_le := Subobject.top_factors _
  d_meet_le := Subobject.top_factors _
  t_monad :=
    ⟨(Subobject.isInternalMonotone_iff_factors _ _ _).mpr fun _ _ _ _ ↦ Subobject.top_factors _,
      Subobject.top_factors _, Subobject.top_factors _⟩
  t_strength := Subobject.top_factors _

/-- `boolIndiscreteIs4OrderPreorder` genuinely violates antisymmetry and strict `⊤ ≫ d = ⊤`
while validating every `(IS4)`-derivable formula up to preorder equivalence. -/
theorem boolIndiscrete_not_antisymm_and_d_top_ne :
    let M := boolIndiscreteIs4OrderPreorder
    let f₀ : PUnit.{1} ⟶ Bool := ↾fun _ ↦ false
    let f₁ : PUnit.{1} ⟶ Bool := ↾fun _ ↦ true
    M.preorder.rel.Factors (Limits.prod.lift f₀ f₁) ∧
      M.preorder.rel.Factors (Limits.prod.lift f₁ f₀) ∧
      f₀ ≠ f₁ ∧
      M.preorder.topMor ≫ M.d ≠ M.preorder.topMor ∧
      ∀ {W : Type 0} (v : ℕ → (W ⟶ Bool)) {φ : ModalFormula},
        Is4Derivable φ →
          M.preorder.rel.Factors
            (Limits.prod.lift (terminal.from W ≫ M.preorder.topMor) (M.evalFormula v φ)) := by
  refine ⟨Subobject.top_factors _, Subobject.top_factors _, ?_, ?_, ?_⟩
  · intro heq
    exact absurd (ConcreteCategory.congr_hom heq PUnit.unit) (by decide)
  · intro heq
    have hpt := ConcreteCategory.congr_hom heq (terminal.from PUnit.{1} PUnit.unit)
    change false = true at hpt
    exact absurd hpt (by decide)
  · intro W v φ hφ
    exact boolIndiscreteIs4OrderPreorder.sound v hφ

/-- On `PUnit`, `Set.univ` is directed, so no proper subset `S ⊂ Set.univ` can be maximal among
directed subsets of `PUnit`, and every proper subset is `∅` (contradicting nonemptiness of
`H_e` in Definition 2.17 of `main.tex` L784–791). -/
theorem no_proper_maximal_directed_on_punit :
    DirectedOn (· ≤ ·) (Set.univ : Set PUnit.{1}) ∧
      (¬ ∃ S : Set PUnit.{1}, S ≠ Set.univ ∧
        ∀ D : Set PUnit.{1}, DirectedOn (· ≤ ·) D → S ⊆ D → D = S) ∧
      (∀ S : Set PUnit.{1}, S ≠ Set.univ → S = ∅ ∧ PUnit.unit ∉ S) := by
  refine ⟨fun _ _ _ _ ↦ ⟨PUnit.unit, trivial, le_rfl, le_rfl⟩, ?_, ?_⟩
  · rintro ⟨S, hne, hmax⟩
    exact hne (hmax Set.univ (fun _ _ _ _ ↦ ⟨PUnit.unit, trivial, le_rfl, le_rfl⟩)
      (Set.subset_univ S)).symm
  · intro S hne
    have hsub : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      hne (Set.eq_univ_iff_forall.mpr fun y ↦ by cases x; cases y; exact hx)
    exact ⟨hsub, hsub ▸ Set.notMem_empty (PUnit.unit : PUnit.{1})⟩

end PreorderAndHistoryWitnesses

end Papers.arxiv_2410_13078
