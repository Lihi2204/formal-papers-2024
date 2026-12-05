module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tekalign Regasa Ashale, Girum Aklilu Abebe,
   Kolluru Venkateswarlu, "Geometry of Autometrized Lattice Ordered Monoids", arXiv:2402.01907
   (v1, 2024-02-02), https://arxiv.org/abs/2402.01907. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2402_01907.Defs
public import Papers.arxiv_2402_01907.Triangles
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Metric and Lattice Betweenness, Transitivities, Convexity, and Linearity in AL-Monoids

This module formalizes the betweenness theory, transitivity characterizations, metric convexity,
atoms, and B-linearity and D-linearity results of Section 3 (`\section{Result}`, lines 247–308 and
321–349) of Tekalign Regasa Ashale, Girum Aklilu Abebe, and Kolluru Venkateswarlu, *Geometry of
Autometrized Lattice Ordered Monoids* (`arXiv:2402.01907v1`), under standard Lean axioms.

All declarations live strictly inside `namespace Papers.arxiv_2402_01907`.

## Main declarations

* `Papers.arxiv_2402_01907.MetricBetween` and `Papers.arxiv_2402_01907.LatticeBetween`: metric
  betweenness `(a ⋆ x) + (x ⋆ b) = a ⋆ b` and lattice betweenness `a ⊓ c ≤ b ∧ b ≤ a ⊔ c`, with
  symmetry, self-endpoint, order, product, and Birkhoff median characterizations.
* `Papers.arxiv_2402_01907.HasSpecialInnerProperty`: special inner property $\beta$, proved to
  hold unconditionally for `LatticeBetween` in any distributive lattice and shown to fail on any
  isosceles triangle satisfying `SidesAddEqSup`; see
  `Papers.arxiv_2402_01907.exists_mem_pair_metricBetween_of_isIsoscelesTriangle_of_sidesAddEqSup`.
* `Papers.arxiv_2402_01907.HasTransitivityT1` and
  `Papers.arxiv_2402_01907.HasTransitivityT2`: transitivities $t_1$ and $t_2$, proving that
  `MetricBetween` always satisfies $t_2$
  (`Papers.arxiv_2402_01907.hasTransitivityT2_metricBetween`), that `LatticeBetween` satisfies
  both $t_1$ and $t_2$, and that $t_1$ for `MetricBetween` excludes isosceles triangles satisfying
  `SidesAddEqSup` (`Papers.arxiv_2402_01907.not_sidesAddEqSup_of_hasTransitivityT1`).
* `Papers.arxiv_2402_01907.autometric_add_autometric_eq_inf_sup`,
  `Papers.arxiv_2402_01907.metricBetween_iff_inf_sup`,
  `Papers.arxiv_2402_01907.metricBetween_of_le_of_le`, and
  `Papers.arxiv_2402_01907.MetricBetween.of_latticeBetween`: the identity
  `(a ⋆ b) + (b ⋆ c) = ((a ⊓ c) ⋆ b) + (b ⋆ (a ⊔ c))` and the proof that lattice betweenness
  implies metric betweenness in every `ALMonoid`, with a counterexample to the converse on
  `GodelChain (Fin 3)`.
* `Papers.arxiv_2402_01907.latticeBetween_iff_metricBetween_iff_hasTransitivityT1` and
  `Papers.arxiv_2402_01907.latticeBetween_iff_metricBetween_tfae`: four-way equivalence between
  `(1)` `LatticeBetween ↔ MetricBetween`, `(2)` `HasTransitivityT1 MetricBetween`,
  `(3)` `∀ a b c, b ⊔ c ≤ a → a ⋆ c ≤ a ⋆ b → b ≤ c`, and `(4)` the special inner property for
  `MetricBetween`, accompanied by an intended-domain non-vacuity witness on the non-chain
  `ALMonoid` `ℤ × ℤ`.
* `Papers.arxiv_2402_01907.IsMetricallyConvex` and
  `Papers.arxiv_2402_01907.IsAutometricAtom`: metric convexity and autometric atoms, illustrated
  on `ℚ` and `ℤ`.
* `Papers.arxiv_2402_01907.IsBLinear`, `Papers.arxiv_2402_01907.IsDLinear`,
  `Papers.arxiv_2402_01907.IsDLinear.of_isMetricBLinear`, and
  `Papers.arxiv_2402_01907.IsDLinear.of_isLatticeBLinear`: $B$-linearity and $D$-linearity for
  finite tuples of distinct points (`n ≥ 3`), proving that both metric and lattice $B$-linearity
  imply $D$-linearity, with an explicit 4-point witness in `ℤ × ℤ`.

## Source correspondence

* `main.tex`, lines 247–249 (Definition 3.6): `MetricBetween`.
* `main.tex`, lines 250–252 (Definition 3.7):
  `HasSpecialInnerProperty`.
* `main.tex`, lines 253–258 (Lemma 3.8):
  `metricBetween_and_symm_of_autometric_eq_of_sidesAddEqSup`,
  `exists_mem_pair_metricBetween_of_isIsoscelesTriangle_of_sidesAddEqSup`, and
  `not_hasSpecialInnerProperty_of_isIsoscelesTriangle_of_sidesAddEqSup`.
* `main.tex`, lines 259–262 (Definition 3.9): `HasTransitivityT1`
  and `HasTransitivityT2`.
* `main.tex`, lines 263–268 (Theorem 3.10):
  `not_sidesAddEqSup_of_hasTransitivityT1` and
  `not_exists_isIsoscelesTriangle_sidesAddEqSup_of_hasTransitivityT1`.
* `main.tex`, lines 269–275 (Lemma 3.11):
  `hasTransitivityT2_metricBetween`.
* `main.tex`, lines 276–297 (Theorem 3.12,
  Lemma 3.13, Corollary 3.14, Lemma 3.15): `autometric_add_autometric_eq_inf_sup`,
  `metricBetween_iff_inf_sup`, `metricBetween_of_le_of_le`, `MetricBetween.of_latticeBetween`, and
  `not_forall_metricBetween_iff_latticeBetween_godelFin3`.
* `main.tex`, lines 298–304 (Theorem 3.16):
  `latticeBetween_iff_metricBetween_iff_hasTransitivityT1`.
* `main.tex`, lines 306–308 (Definition 3.17):
  `IsMetricallyConvex` and `IsAutometricAtom`.
* `main.tex`, lines 321–333 (Definition 3.20 and Theorem 3.21):
  `IsBLinear`, `IsDLinear`, `IsDLinear.of_isMetricBLinear`, and `IsDLinear.of_isLatticeBLinear`.
* `main.tex`, lines 334–349 (Theorem 3.22):
  `latticeBetween_iff_metricBetween_tfae` and pairwise characterizations.
-/

@[expose] public section

namespace Papers.arxiv_2402_01907

/-! ### Metric betweenness and lattice betweenness -/

/-- Metric betweenness: `x` lies metrically between `a` and `b` if `(a ⋆ x) + (x ⋆ b) = a ⋆ b`. -/
def MetricBetween {A : Type*} [Add A] [HasAutometric A] (a x b : A) : Prop :=
  (a ⋆ x) + (x ⋆ b) = a ⋆ b

/-- Definitional unfolding of `MetricBetween`. -/
theorem metricBetween_def {A : Type*} [Add A] [HasAutometric A] (a x b : A) :
    MetricBetween a x b = ((a ⋆ x) + (x ⋆ b) = a ⋆ b) := rfl

/-- Equational characterization of `MetricBetween`. -/
@[simp, grind =]
theorem metricBetween_iff {A : Type*} [Add A] [HasAutometric A] {a x b : A} :
    MetricBetween a x b ↔ (a ⋆ x) + (x ⋆ b) = a ⋆ b := Iff.rfl

/-- Metric betweenness is symmetric in the outer points in any autometrized algebra. -/
theorem MetricBetween.symm {A : Type*} [AutometrizedAlgebra A] {a x b : A}
    (h : MetricBetween a x b) : MetricBetween b x a := by
  rw [metricBetween_iff] at h ⊢
  calc
    (b ⋆ x) + (x ⋆ a) = (x ⋆ a) + (b ⋆ x) := AutometrizedAlgebra.add_comm _ _
    _ = (a ⋆ x) + (x ⋆ b) := by
      rw [AutometrizedAlgebra.autometric_comm x a, AutometrizedAlgebra.autometric_comm b x]
    _ = a ⋆ b := h
    _ = b ⋆ a := AutometrizedAlgebra.autometric_comm a b

/-- Symmetry equivalence `MetricBetween a x b ↔ MetricBetween b x a`. -/
theorem metricBetween_comm {A : Type*} [AutometrizedAlgebra A] (a x b : A) :
    MetricBetween a x b ↔ MetricBetween b x a :=
  ⟨MetricBetween.symm, MetricBetween.symm⟩

/-- Every left endpoint lies metrically between itself and any right endpoint. -/
theorem metricBetween_self_left {A : Type*} [LatticeAutometrizedAlgebra A] (a b : A) :
    MetricBetween a a b := by
  rw [metricBetween_iff, AutometrizedAlgebra.autometric_self, zero_add]

/-- Every right endpoint lies metrically between any left endpoint and itself. -/
theorem metricBetween_self_right {A : Type*} [LatticeAutometrizedAlgebra A] (a b : A) :
    MetricBetween a b b := by
  rw [metricBetween_iff, AutometrizedAlgebra.autometric_self, add_zero]

/-- In any lattice-ordered autometrized algebra (and hence any `ALMonoid`), `x` lies metrically
between `a` and `a` if and only if `x = a`. -/
@[simp high, grind =]
theorem metricBetween_self_outer_iff {A : Type*} [LatticeAutometrizedAlgebra A] {a x : A} :
    MetricBetween a x a ↔ x = a := by
  constructor
  · intro h
    rw [metricBetween_iff, AutometrizedAlgebra.autometric_self] at h
    have hle : a ⋆ x ≤ 0 := by
      calc
        a ⋆ x ≤ (a ⋆ x) + (x ⋆ a) :=
          le_add_of_nonneg_right (AutometrizedAlgebra.autometric_nonneg x a)
        _ = 0 := h
    have h0 : a ⋆ x = 0 := le_antisymm hle (AutometrizedAlgebra.autometric_nonneg a x)
    exact (AutometrizedAlgebra.eq_of_autometric_eq_zero h0).symm
  · rintro rfl
    exact metricBetween_self_left x x

/-- Product characterization of `MetricBetween` on `A × B`. -/
theorem metricBetween_prod_iff {A B : Type*} [Add A] [HasAutometric A] [Add B] [HasAutometric B]
    {x y z : A × B} :
    MetricBetween x y z ↔ MetricBetween x.1 y.1 z.1 ∧ MetricBetween x.2 y.2 z.2 := by
  simp only [metricBetween_iff, Prod.ext_iff, Prod.fst_add, Prod.snd_add, prod_autometric_fst,
    prod_autometric_snd]

/-- Lattice betweenness: `b` lies lattice-between `a` and `c` if `a ⊓ c ≤ b ∧ b ≤ a ⊔ c`. -/
def LatticeBetween {A : Type*} [Lattice A] (a b c : A) : Prop :=
  a ⊓ c ≤ b ∧ b ≤ a ⊔ c

/-- Definitional unfolding of `LatticeBetween`. -/
theorem latticeBetween_def {A : Type*} [Lattice A] (a b c : A) :
    LatticeBetween a b c = (a ⊓ c ≤ b ∧ b ≤ a ⊔ c) := rfl

/-- Order characterization of `LatticeBetween`. -/
@[simp, grind =]
theorem latticeBetween_iff {A : Type*} [Lattice A] {a b c : A} :
    LatticeBetween a b c ↔ a ⊓ c ≤ b ∧ b ≤ a ⊔ c := Iff.rfl

/-- Lattice betweenness is symmetric in the outer points. -/
theorem LatticeBetween.symm {A : Type*} [Lattice A] {a b c : A}
    (h : LatticeBetween a b c) : LatticeBetween c b a :=
  ⟨(inf_comm c a).symm ▸ h.1, (sup_comm c a).symm ▸ h.2⟩

/-- Symmetry equivalence `LatticeBetween a b c ↔ LatticeBetween c b a`. -/
theorem latticeBetween_comm {A : Type*} [Lattice A] (a b c : A) :
    LatticeBetween a b c ↔ LatticeBetween c b a :=
  ⟨LatticeBetween.symm, LatticeBetween.symm⟩

/-- Every left endpoint lies lattice-between itself and any right endpoint. -/
theorem latticeBetween_self_left {A : Type*} [Lattice A] (a b : A) :
    LatticeBetween a a b :=
  ⟨inf_le_left, le_sup_left⟩

/-- Every right endpoint lies lattice-between any left endpoint and itself. -/
theorem latticeBetween_self_right {A : Type*} [Lattice A] (a b : A) :
    LatticeBetween a b b :=
  ⟨inf_le_right, le_sup_right⟩

/-- An element `x` lies lattice-between `a` and `a` if and only if `x = a`. -/
@[simp high, grind =]
theorem latticeBetween_self_outer_iff {A : Type*} [Lattice A] {a x : A} :
    LatticeBetween a x a ↔ x = a := by
  rw [latticeBetween_iff, inf_idem, sup_idem]
  exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => h ▸ ⟨le_rfl, le_rfl⟩⟩

/-- Increasing triples `a ≤ b ≤ c` satisfy `LatticeBetween a b c`. -/
theorem latticeBetween_of_le_of_le {A : Type*} [Lattice A] {a b c : A}
    (hab : a ≤ b) (hbc : b ≤ c) : LatticeBetween a b c :=
  ⟨inf_le_left.trans hab, hbc.trans le_sup_right⟩

/-- Decreasing triples `b ≤ a` and `c ≤ b` satisfy `LatticeBetween a b c`. -/
theorem latticeBetween_of_ge_of_ge {A : Type*} [Lattice A] {a b c : A}
    (hba : b ≤ a) (hcb : c ≤ b) : LatticeBetween a b c :=
  (latticeBetween_of_le_of_le hcb hba).symm

/-- Equivalence with Birkhoff's median/Pitcher–Smiley lattice betweenness in any distributive
lattice. -/
theorem latticeBetween_iff_sup_inf_eq {A : Type*} [DistribLattice A] {a b c : A} :
    LatticeBetween a b c ↔ (a ⊓ b) ⊔ (b ⊓ c) = b ∧ (a ⊔ b) ⊓ (b ⊔ c) = b := by
  have h1 : (a ⊓ b) ⊔ (b ⊓ c) = b ↔ b ≤ a ⊔ c := by
    rw [inf_comm a b, ← inf_sup_left, inf_eq_left]
  have h2 : (a ⊔ b) ⊓ (b ⊔ c) = b ↔ a ⊓ c ≤ b := by
    rw [sup_comm a b, ← sup_inf_left, sup_eq_left]
  rw [latticeBetween_iff, h1, h2, and_comm]

/-- Product characterization of `LatticeBetween` on `A × B`. -/
theorem latticeBetween_prod_iff {A B : Type*} [Lattice A] [Lattice B] {x y z : A × B} :
    LatticeBetween x y z ↔ LatticeBetween x.1 y.1 z.1 ∧ LatticeBetween x.2 y.2 z.2 := by
  simp only [latticeBetween_iff, Prod.le_def, Prod.fst_inf, Prod.snd_inf, Prod.fst_sup,
    Prod.snd_sup]
  tauto

/-! ### Special inner property $\beta$ and isosceles triangles with sum equal to join -/

/-- Special inner property $\beta$ for a ternary betweenness relation `B`:
`(B a b c ∧ B a c b) ↔ b = c` for all `a, b, c`. -/
def HasSpecialInnerProperty {A : Type*} (B : A → A → A → Prop) : Prop :=
  ∀ a b c : A, (B a b c ∧ B a c b) ↔ b = c

/-- Definitional unfolding of `HasSpecialInnerProperty`. -/
theorem hasSpecialInnerProperty_def {A : Type*} (B : A → A → A → Prop) :
    HasSpecialInnerProperty B = ∀ a b c : A, (B a b c ∧ B a c b) ↔ b = c := rfl

/-- Pointwise characterization of `HasSpecialInnerProperty`. -/
@[simp, grind =]
theorem hasSpecialInnerProperty_iff {A : Type*} {B : A → A → A → Prop} :
    HasSpecialInnerProperty B ↔ ∀ a b c : A, (B a b c ∧ B a c b) ↔ b = c := Iff.rfl

/-- Since `MetricBetween a b b` holds unconditionally in any lattice-ordered autometrized algebra,
`HasSpecialInnerProperty MetricBetween` reduces to its forward implication. -/
theorem hasSpecialInnerProperty_metricBetween_iff {A : Type*} [LatticeAutometrizedAlgebra A] :
    HasSpecialInnerProperty (MetricBetween (A := A)) ↔
      ∀ a b c : A, MetricBetween a b c → MetricBetween a c b → b = c := by
  constructor
  · exact fun h a b c h1 h2 => (h a b c).mp ⟨h1, h2⟩
  · intro h a b c
    refine ⟨fun ⟨h1, h2⟩ => h a b c h1 h2, ?_⟩
    rintro rfl
    exact ⟨metricBetween_self_right a b, metricBetween_self_right a b⟩

/-- Lattice betweenness satisfies the special inner property in every distributive lattice (and
hence in every `ALMonoid`). -/
theorem hasSpecialInnerProperty_latticeBetween {A : Type*} [DistribLattice A] :
    HasSpecialInnerProperty (LatticeBetween (A := A)) := by
  intro a b c
  constructor
  · rintro ⟨⟨hac_b, hb_ac⟩, ⟨hab_c, hc_ab⟩⟩
    have hinf : a ⊓ b = a ⊓ c :=
      le_antisymm (le_inf inf_le_left hab_c) (le_inf inf_le_left hac_b)
    have hsup : a ⊔ b = a ⊔ c :=
      le_antisymm (sup_le le_sup_left hb_ac) (sup_le le_sup_left hc_ab)
    calc
      b = b ⊓ (a ⊔ b) := (inf_eq_left.mpr le_sup_right).symm
      _ = b ⊓ (a ⊔ c) := by rw [hsup]
      _ = (b ⊓ a) ⊔ (b ⊓ c) := inf_sup_left _ _ _
      _ = (a ⊓ c) ⊔ (b ⊓ c) := by rw [inf_comm b a, hinf]
      _ = (c ⊓ a) ⊔ (c ⊓ b) := by rw [inf_comm a c, inf_comm b c]
      _ = c ⊓ (a ⊔ b) := (inf_sup_left _ _ _).symm
      _ = c ⊓ (a ⊔ c) := by rw [hsup]
      _ = c := inf_eq_left.mpr le_sup_right
  · rintro rfl
    exact ⟨latticeBetween_self_right a b, latticeBetween_self_right a b⟩

/-- At the apex `a` (`a ⋆ b = a ⋆ c`) of a triple satisfying `SidesAddEqSup a b c` in an
`ALMonoid`, both `MetricBetween a b c` and `MetricBetween a c b` hold. -/
theorem metricBetween_and_symm_of_autometric_eq_of_sidesAddEqSup
    {A : Type*} [ALMonoid A] {a b c : A}
    (hiso : a ⋆ b = a ⋆ c) (hsum : SidesAddEqSup a b c) :
    MetricBetween a b c ∧ MetricBetween a c b := by
  set d := a ⋆ b
  have hd : d = a ⋆ c := hiso
  have hd_add : d + d = d := by
    calc
      d + d = (a ⋆ b) + (a ⋆ c) := by rw [← hd]
      _ = (a ⋆ b) ⊔ (a ⋆ c) := hsum.1
      _ = d ⊔ d := by rw [← hd]
      _ = d := sup_idem d
  have hbc_le : b ⋆ c ≤ d := by
    calc
      b ⋆ c ≤ (b ⋆ a) + (a ⋆ c) := ALMonoid.autometric_triangle b a c
      _ = d + d := by rw [ALMonoid.autometric_comm b a, ← hd]
      _ = d := hd_add
  have h1 : (a ⋆ b) + (b ⋆ c) = a ⋆ c := by
    calc
      (a ⋆ b) + (b ⋆ c) = (a ⋆ b) ⊔ (b ⋆ c) := hsum.2.1
      _ = d ⊔ (b ⋆ c) := rfl
      _ = d := sup_eq_left.mpr hbc_le
      _ = a ⋆ c := hd
  have h2 : (a ⋆ c) + (c ⋆ b) = a ⋆ b := by
    calc
      (a ⋆ c) + (c ⋆ b) = (a ⋆ c) + (b ⋆ c) := by rw [ALMonoid.autometric_comm c b]
      _ = (a ⋆ c) ⊔ (b ⋆ c) := hsum.2.2
      _ = d ⊔ (b ⋆ c) := by rw [← hd]
      _ = d := sup_eq_left.mpr hbc_le
  exact ⟨h1, h2⟩

/-- In any `ALMonoid`, the vertices of an isosceles triangle whose pairwise side sums equal their
joins admit an ordering violating the special inner property for `MetricBetween`. -/
theorem exists_mem_pair_metricBetween_of_isIsoscelesTriangle_of_sidesAddEqSup
    {A : Type*} [ALMonoid A] {a b c : A}
    (hiso : IsIsoscelesTriangle a b c) (hsum : SidesAddEqSup a b c) :
    ∃ x ∈ ({a, b, c} : Set A), ∃ y ∈ ({a, b, c} : Set A), ∃ z ∈ ({a, b, c} : Set A),
      MetricBetween x y z ∧ MetricBetween x z y ∧ y ≠ z := by
  have ha_mem : a ∈ ({a, b, c} : Set A) := by simp
  have hb_mem : b ∈ ({a, b, c} : Set A) := by simp
  have hc_mem : c ∈ ({a, b, c} : Set A) := by simp
  rcases hiso with ⟨htri, h1 | h2 | h3⟩
  · have hb_eq : b ⋆ a = b ⋆ c := (ALMonoid.autometric_comm b a).trans h1
    have hmb := metricBetween_and_symm_of_autometric_eq_of_sidesAddEqSup hb_eq hsum.swap_left
    exact ⟨b, hb_mem, a, ha_mem, c, hc_mem, hmb.1, hmb.2, htri.2.2.symm⟩
  · have hc_eq : c ⋆ a = c ⋆ b := by
      rw [ALMonoid.autometric_comm c b]
      exact h2.symm
    have hmb := metricBetween_and_symm_of_autometric_eq_of_sidesAddEqSup hc_eq hsum.rotate_twice
    exact ⟨c, hc_mem, a, ha_mem, b, hb_mem, hmb.1, hmb.2, htri.1⟩
  · have ha_eq : a ⋆ b = a ⋆ c := by
      rw [ALMonoid.autometric_comm a c]
      exact h3.symm
    have hmb := metricBetween_and_symm_of_autometric_eq_of_sidesAddEqSup ha_eq hsum
    exact ⟨a, ha_mem, b, hb_mem, c, hc_mem, hmb.1, hmb.2, htri.2.1⟩

/-- If an `ALMonoid` contains an isosceles triangle whose side sums equal their joins, then
`MetricBetween` does not satisfy the special inner property. -/
theorem not_hasSpecialInnerProperty_of_isIsoscelesTriangle_of_sidesAddEqSup
    {A : Type*} [ALMonoid A] {a b c : A}
    (hiso : IsIsoscelesTriangle a b c) (hsum : SidesAddEqSup a b c) :
    ¬ HasSpecialInnerProperty (MetricBetween (A := A)) := by
  intro hbeta
  obtain ⟨x, -, y, -, z, -, hxy, hxz, hne⟩ :=
    exists_mem_pair_metricBetween_of_isIsoscelesTriangle_of_sidesAddEqSup hiso hsum
  exact hne ((hbeta x y z).mp ⟨hxy, hxz⟩)

/-- Counterexample on `GodelChain (Fin 3)` showing that `a ⋆ b = b ⋆ c` and `SidesAddEqSup a b c`
do not yield `MetricBetween a b c` (without permuting the apex `b` first), whereas the apex-first
witness `MetricBetween b a c ∧ MetricBetween b c a ∧ a ≠ c` does hold. -/
theorem not_metricBetween_godelFin3_nonApex :
    let a : GodelChain (Fin 3) := GodelChain.ofGodel 0
    let b : GodelChain (Fin 3) := GodelChain.ofGodel 2
    let c : GodelChain (Fin 3) := GodelChain.ofGodel 1
    IsIsoscelesTriangle a b c ∧ a ⋆ b = b ⋆ c ∧ SidesAddEqSup a b c ∧
      ¬ MetricBetween a b c ∧ MetricBetween b a c ∧ MetricBetween b c a ∧ a ≠ c := by
  dsimp only
  set a : GodelChain (Fin 3) := GodelChain.ofGodel 0
  set b : GodelChain (Fin 3) := GodelChain.ofGodel 2
  set c : GodelChain (Fin 3) := GodelChain.ofGodel 1
  have htri : IsTriangle a b c := by
    rw [isTriangle_iff]
    decide
  have hiso : IsIsoscelesTriangle a b c := isIsoscelesTriangle_godelChain htri
  have hab : a ⋆ b = b := by
    rw [GodelChain.autometric_eq_sup_of_ne htri.1]
    decide
  have hbc : b ⋆ c = b := by
    rw [GodelChain.autometric_eq_sup_of_ne htri.2.1]
    decide
  have hac : a ⋆ c = c := by
    rw [GodelChain.autometric_eq_sup_of_ne htri.2.2.symm]
    decide
  have hnot : ¬ MetricBetween a b c := by
    rw [metricBetween_iff, hab, hbc, hac, GodelChain.add_eq_sup, sup_idem]
    decide
  have hmb := metricBetween_and_symm_of_autometric_eq_of_sidesAddEqSup
    ((ALMonoid.autometric_comm b a).trans (hab.trans hbc.symm))
    (sidesAddEqSup_godelChain a b c).swap_left
  exact ⟨hiso, hab.trans hbc.symm, sidesAddEqSup_godelChain a b c, hnot, hmb.1, hmb.2,
    htri.2.2.symm⟩

/-! ### Transitivities $t_1$ and $t_2$ -/

/-- Transitivity property $t_1$: `B a b c → B a d b → B d b c` for all `a, b, c, d`. -/
def HasTransitivityT1 {A : Type*} (B : A → A → A → Prop) : Prop :=
  ∀ a b c d : A, B a b c → B a d b → B d b c

/-- Definitional unfolding of `HasTransitivityT1`. -/
theorem hasTransitivityT1_def {A : Type*} (B : A → A → A → Prop) :
    HasTransitivityT1 B = ∀ a b c d : A, B a b c → B a d b → B d b c := rfl

/-- Universal characterization of `HasTransitivityT1`. -/
@[simp, grind =]
theorem hasTransitivityT1_iff {A : Type*} {B : A → A → A → Prop} :
    HasTransitivityT1 B ↔ ∀ a b c d : A, B a b c → B a d b → B d b c := Iff.rfl

/-- Transitivity property $t_2$: `B a b c → B a d b → B a d c` for all `a, b, c, d`. -/
def HasTransitivityT2 {A : Type*} (B : A → A → A → Prop) : Prop :=
  ∀ a b c d : A, B a b c → B a d b → B a d c

/-- Definitional unfolding of `HasTransitivityT2`. -/
theorem hasTransitivityT2_def {A : Type*} (B : A → A → A → Prop) :
    HasTransitivityT2 B = ∀ a b c d : A, B a b c → B a d b → B a d c := rfl

/-- Universal characterization of `HasTransitivityT2`. -/
@[simp, grind =]
theorem hasTransitivityT2_iff {A : Type*} {B : A → A → A → Prop} :
    HasTransitivityT2 B ↔ ∀ a b c d : A, B a b c → B a d b → B a d c := Iff.rfl

/-- Transitivity $t_1$ for `MetricBetween` implies the special inner property $\beta$. -/
theorem hasSpecialInnerProperty_metricBetween_of_hasTransitivityT1
    {A : Type*} [LatticeAutometrizedAlgebra A]
    (ht1 : HasTransitivityT1 (MetricBetween (A := A))) :
    HasSpecialInnerProperty (MetricBetween (A := A)) := by
  rw [hasSpecialInnerProperty_metricBetween_iff]
  intro a b c habc hacb
  exact metricBetween_self_outer_iff.mp (ht1 a b c c habc hacb)

/-- If `MetricBetween` has transitivity $t_1$ in an `ALMonoid`, no isosceles triangle has side
sums equal to their joins. -/
theorem not_sidesAddEqSup_of_hasTransitivityT1 {A : Type*} [ALMonoid A]
    (ht1 : HasTransitivityT1 (MetricBetween (A := A))) {a b c : A}
    (hiso : IsIsoscelesTriangle a b c) : ¬ SidesAddEqSup a b c :=
  fun hsum => not_hasSpecialInnerProperty_of_isIsoscelesTriangle_of_sidesAddEqSup hiso hsum
    (hasSpecialInnerProperty_metricBetween_of_hasTransitivityT1 ht1)

/-- Existential form: if `MetricBetween` has transitivity $t_1$ in an `ALMonoid`, there exists
no isosceles triangle whose pairwise side sums equal their joins. -/
theorem not_exists_isIsoscelesTriangle_sidesAddEqSup_of_hasTransitivityT1
    (A : Type*) [ALMonoid A] (ht1 : HasTransitivityT1 (MetricBetween (A := A))) :
    ¬ ∃ a b c : A, IsIsoscelesTriangle a b c ∧ SidesAddEqSup a b c :=
  fun ⟨_, _, _, hiso, hsum⟩ => not_sidesAddEqSup_of_hasTransitivityT1 ht1 hiso hsum

/-- In every `ALMonoid`, `MetricBetween` satisfies transitivity $t_2$. -/
theorem hasTransitivityT2_metricBetween (A : Type*) [ALMonoid A] :
    HasTransitivityT2 (MetricBetween (A := A)) := by
  intro a b c d habc hadb
  rw [metricBetween_iff] at habc hadb ⊢
  refine le_antisymm ?_ (ALMonoid.autometric_triangle a d c)
  calc
    (a ⋆ d) + (d ⋆ c) ≤ (a ⋆ d) + ((d ⋆ b) + (b ⋆ c)) :=
      add_le_add_right (ALMonoid.autometric_triangle d b c) (a ⋆ d)
    _ = ((a ⋆ d) + (d ⋆ b)) + (b ⋆ c) := (add_assoc _ _ _).symm
    _ = (a ⋆ b) + (b ⋆ c) := by rw [hadb]
    _ = a ⋆ c := habc

/-- In any `ALMonoid`, `LatticeBetween` satisfies transitivity $t_1$. -/
theorem hasTransitivityT1_latticeBetween (A : Type*) [ALMonoid A] :
    HasTransitivityT1 (LatticeBetween (A := A)) := by
  intro a b c d ⟨hac_b, hb_ac⟩ ⟨hab_d, hd_ab⟩
  refine ⟨?_, ?_⟩
  · calc
      d ⊓ c ≤ (a ⊔ b) ⊓ c := inf_le_inf_right c hd_ab
      _ = (a ⊓ c) ⊔ (b ⊓ c) := inf_sup_right _ _ _
      _ ≤ b ⊔ b := sup_le_sup hac_b inf_le_left
      _ = b := sup_idem b
  · calc
      b = b ⊓ b := (inf_idem b).symm
      _ ≤ (a ⊔ c) ⊓ (b ⊔ c) := inf_le_inf hb_ac le_sup_left
      _ = (a ⊓ b) ⊔ c := (sup_inf_right a b c).symm
      _ ≤ d ⊔ c := sup_le_sup_right hab_d c

/-- In any `ALMonoid`, `LatticeBetween` satisfies transitivity $t_2$. -/
theorem hasTransitivityT2_latticeBetween (A : Type*) [ALMonoid A] :
    HasTransitivityT2 (LatticeBetween (A := A)) := by
  intro a b c d ⟨hac_b, hb_ac⟩ ⟨hab_d, hd_ab⟩
  exact ⟨(le_inf inf_le_left hac_b).trans hab_d,
    hd_ab.trans (sup_le le_sup_left hb_ac)⟩

/-! ### Inf-sup distance identity and lattice betweenness implies metric betweenness -/

/-- In any `ALMonoid`, `(a ⋆ b) + (b ⋆ c) = ((a ⊓ c) ⋆ b) + (b ⋆ (a ⊔ c))`. -/
theorem autometric_add_autometric_eq_inf_sup {A : Type*} [ALMonoid A] (a b c : A) :
    (a ⋆ b) + (b ⋆ c) = ((a ⊓ c) ⋆ b) + (b ⋆ (a ⊔ c)) := by
  set u := a ⋆ (a ⊔ c)
  set v := c ⋆ (a ⊔ c)
  set T := (a ⋆ b) + (b ⋆ c)
  set S := ((a ⊓ c) ⋆ b) + (b ⋆ (a ⊔ c))
  have huv_inf : u ⊓ v = 0 := ALMonoid.autometric_sup_inf_eq_zero a c
  have huv2 : (u + u) ⊓ (v + v) = 0 := IsCommLatticeMonoid.two_add_inf_two_add_eq_zero huv_inf
  have hic_eq_u : (a ⊓ c) ⋆ c = u := by
    calc
      (a ⊓ c) ⋆ c = c ⋆ (c ⊓ a) := by rw [ALMonoid.autometric_comm, inf_comm]
      _ = (c ⊔ a) ⋆ a := ALMonoid.autometric_inf_eq_sup_autometric c a
      _ = a ⋆ (a ⊔ c) := by rw [sup_comm c a, ALMonoid.autometric_comm]
  have hia_eq_v : (a ⊓ c) ⋆ a = v := by
    calc
      (a ⊓ c) ⋆ a = a ⋆ (a ⊓ c) := ALMonoid.autometric_comm _ _
      _ = (a ⊔ c) ⋆ c := ALMonoid.autometric_inf_eq_sup_autometric a c
      _ = c ⋆ (a ⊔ c) := ALMonoid.autometric_comm _ _
  have hT_le_u : T ≤ S + (u + u) := by
    have hab_le : a ⋆ b ≤ u + (b ⋆ (a ⊔ c)) := by
      calc
        a ⋆ b ≤ (a ⋆ (a ⊔ c)) + ((a ⊔ c) ⋆ b) := ALMonoid.autometric_triangle a (a ⊔ c) b
        _ = u + (b ⋆ (a ⊔ c)) := by rw [ALMonoid.autometric_comm (a ⊔ c) b]
    have hbc_le : b ⋆ c ≤ (b ⋆ (a ⊓ c)) + u := by
      calc
        b ⋆ c ≤ (b ⋆ (a ⊓ c)) + ((a ⊓ c) ⋆ c) := ALMonoid.autometric_triangle b (a ⊓ c) c
        _ = (b ⋆ (a ⊓ c)) + u := by rw [hic_eq_u]
    calc
      T ≤ (u + (b ⋆ (a ⊔ c))) + ((b ⋆ (a ⊓ c)) + u) := add_le_add hab_le hbc_le
      _ = S + (u + u) := by
        rw [ALMonoid.autometric_comm b (a ⊓ c)]
        dsimp only [S]
        ac_rfl
  have hT_le_v : T ≤ S + (v + v) := by
    have hab_le : a ⋆ b ≤ v + ((a ⊓ c) ⋆ b) := by
      calc
        a ⋆ b ≤ (a ⋆ (a ⊓ c)) + ((a ⊓ c) ⋆ b) := ALMonoid.autometric_triangle a (a ⊓ c) b
        _ = v + ((a ⊓ c) ⋆ b) := by rw [ALMonoid.autometric_comm a (a ⊓ c), hia_eq_v]
    have hbc_le : b ⋆ c ≤ (b ⋆ (a ⊔ c)) + v := by
      calc
        b ⋆ c ≤ (b ⋆ (a ⊔ c)) + ((a ⊔ c) ⋆ c) := ALMonoid.autometric_triangle b (a ⊔ c) c
        _ = (b ⋆ (a ⊔ c)) + v := by rw [ALMonoid.autometric_comm (a ⊔ c) c]
    calc
      T ≤ (v + ((a ⊓ c) ⋆ b)) + ((b ⋆ (a ⊔ c)) + v) := add_le_add hab_le hbc_le
      _ = S + (v + v) := by
        dsimp only [S]
        ac_rfl
  have hT_le_S : T ≤ S := by
    calc
      T ≤ (S + (u + u)) ⊓ (S + (v + v)) := le_inf hT_le_u hT_le_v
      _ = S + ((u + u) ⊓ (v + v)) := (ALMonoid.add_inf S (u + u) (v + v)).symm
      _ = S + 0 := by rw [huv2]
      _ = S := add_zero S
  have hS_le_u : S ≤ T + (u + u) := by
    have hib_le : (a ⊓ c) ⋆ b ≤ u + (b ⋆ c) := by
      calc
        (a ⊓ c) ⋆ b ≤ ((a ⊓ c) ⋆ c) + (c ⋆ b) := ALMonoid.autometric_triangle (a ⊓ c) c b
        _ = u + (b ⋆ c) := by rw [hic_eq_u, ALMonoid.autometric_comm c b]
    have hbs_le : b ⋆ (a ⊔ c) ≤ (a ⋆ b) + u := by
      calc
        b ⋆ (a ⊔ c) ≤ (b ⋆ a) + (a ⋆ (a ⊔ c)) := ALMonoid.autometric_triangle b a (a ⊔ c)
        _ = (a ⋆ b) + u := by rw [ALMonoid.autometric_comm b a]
    calc
      S ≤ (u + (b ⋆ c)) + ((a ⋆ b) + u) := add_le_add hib_le hbs_le
      _ = T + (u + u) := by
        dsimp only [T]
        ac_rfl
  have hS_le_v : S ≤ T + (v + v) := by
    have hib_le : (a ⊓ c) ⋆ b ≤ v + (a ⋆ b) := by
      calc
        (a ⊓ c) ⋆ b ≤ ((a ⊓ c) ⋆ a) + (a ⋆ b) := ALMonoid.autometric_triangle (a ⊓ c) a b
        _ = v + (a ⋆ b) := by rw [hia_eq_v]
    have hbs_le : b ⋆ (a ⊔ c) ≤ (b ⋆ c) + v := ALMonoid.autometric_triangle b c (a ⊔ c)
    calc
      S ≤ (v + (a ⋆ b)) + ((b ⋆ c) + v) := add_le_add hib_le hbs_le
      _ = T + (v + v) := by
        dsimp only [T]
        ac_rfl
  have hS_le_T : S ≤ T := by
    calc
      S ≤ (T + (u + u)) ⊓ (T + (v + v)) := le_inf hS_le_u hS_le_v
      _ = T + ((u + u) ⊓ (v + v)) := (ALMonoid.add_inf T (u + u) (v + v)).symm
      _ = T + 0 := by rw [huv2]
      _ = T := add_zero T
  exact le_antisymm hT_le_S hS_le_T

/-- In any `ALMonoid`, `MetricBetween a b c` holds if and only if
`MetricBetween (a ⊓ c) b (a ⊔ c)`. -/
theorem metricBetween_iff_inf_sup {A : Type*} [ALMonoid A] (a b c : A) :
    MetricBetween a b c ↔ MetricBetween (a ⊓ c) b (a ⊔ c) := by
  rw [metricBetween_iff, metricBetween_iff, autometric_add_autometric_eq_inf_sup,
    ALMonoid.autometric_eq_sup_autometric_inf a c, ALMonoid.autometric_comm (a ⊔ c) (a ⊓ c)]

/-- Every ordered chain `a ≤ b ≤ c` in an `ALMonoid` satisfies `MetricBetween a b c`. -/
theorem metricBetween_of_le_of_le {A : Type*} [ALMonoid A] {a b c : A}
    (hab : a ≤ b) (hbc : b ≤ c) : MetricBetween a b c := by
  have hac : a ≤ c := hab.trans hbc
  have hba_le_ca : b ⋆ a ≤ c ⋆ a := ALMonoid.autometric_le_autometric_of_le_of_le hab hbc
  have hcb_eq : c ⋆ b = (c ⋆ a) ⋆ (b ⋆ a) := by
    refine le_antisymm ?_ (ALMonoid.isContraction_autometric_right a c b)
    calc
      c ⋆ b = ((c ⋆ a) + a) ⋆ ((b ⋆ a) + a) := by
        rw [ALMonoid.autometric_add_of_le hac, ALMonoid.autometric_add_of_le hab]
      _ ≤ (c ⋆ a) ⋆ (b ⋆ a) := ALMonoid.isContraction_add_right a (c ⋆ a) (b ⋆ a)
  rw [metricBetween_iff]
  calc
    (a ⋆ b) + (b ⋆ c) = (c ⋆ b) + (b ⋆ a) := by
      rw [ALMonoid.autometric_comm a b, ALMonoid.autometric_comm b c, add_comm]
    _ = ((c ⋆ a) ⋆ (b ⋆ a)) + (b ⋆ a) := by rw [hcb_eq]
    _ = c ⋆ a := ALMonoid.autometric_add_of_le hba_le_ca
    _ = a ⋆ c := ALMonoid.autometric_comm c a

/-- In every `ALMonoid`, lattice betweenness implies metric betweenness. -/
theorem MetricBetween.of_latticeBetween {A : Type*} [ALMonoid A] {a b c : A}
    (h : LatticeBetween a b c) : MetricBetween a b c :=
  (metricBetween_iff_inf_sup a b c).mpr (metricBetween_of_le_of_le h.1 h.2)

/-- Concrete witness on `GodelChain (Fin 3)` showing that `MetricBetween` does not imply
`LatticeBetween` in general `ALMonoid`s. -/
theorem metricBetween_godelFin3_witness :
    let a : GodelChain (Fin 3) := GodelChain.ofGodel 2
    let b : GodelChain (Fin 3) := GodelChain.ofGodel 0
    let c : GodelChain (Fin 3) := GodelChain.ofGodel 1
    MetricBetween a b c ∧ ¬ LatticeBetween a b c := by
  dsimp only
  set a : GodelChain (Fin 3) := GodelChain.ofGodel 2
  set b : GodelChain (Fin 3) := GodelChain.ofGodel 0
  set c : GodelChain (Fin 3) := GodelChain.ofGodel 1
  have hab : a ⋆ b = a := by
    rw [GodelChain.autometric_eq_sup_of_ne (by decide)]
    decide
  have hbc : b ⋆ c = c := by
    rw [GodelChain.autometric_eq_sup_of_ne (by decide)]
    decide
  have hac : a ⋆ c = a := by
    rw [GodelChain.autometric_eq_sup_of_ne (by decide)]
    decide
  refine ⟨?_, ?_⟩
  · rw [metricBetween_iff, hab, hbc, hac, GodelChain.add_eq_sup]
    decide
  · rw [latticeBetween_iff]
    rintro ⟨h1, _⟩
    revert h1
    decide

/-- Lattice betweenness and metric betweenness are not equivalent in general `ALMonoid`s
(counterexample on `GodelChain (Fin 3)`). -/
theorem not_forall_metricBetween_iff_latticeBetween_godelFin3 :
    ¬ ∀ a b c : GodelChain (Fin 3), LatticeBetween a b c ↔ MetricBetween a b c := by
  intro h
  obtain ⟨hm, hnot⟩ := metricBetween_godelFin3_witness
  exact hnot ((h _ _ _).mpr hm)

/-! ### Four-way characterization of equivalence between lattice and metric betweenness -/

private theorem latticeBetween_iff_metricBetween_of_sup_le_imp_le {A : Type*} [ALMonoid A]
    (h3 : ∀ a b c : A, b ⊔ c ≤ a → a ⋆ c ≤ a ⋆ b → b ≤ c) :
    ∀ a b c : A, LatticeBetween a b c ↔ MetricBetween a b c := by
  intro a b c
  refine ⟨MetricBetween.of_latticeBetween, fun hm => ?_⟩
  have huv : MetricBetween (a ⊓ c) b (a ⊔ c) := (metricBetween_iff_inf_sup a b c).mp hm
  rw [metricBetween_iff] at huv
  set u := a ⊓ c
  set v := a ⊔ c
  have huv_le : u ≤ v := inf_le_sup
  have hbv : b ≤ v := by
    calc
      b ≤ u + (b ⋆ u) := ALMonoid.le_add_autometric u b
      _ = (u ⋆ b) + u := by rw [ALMonoid.autometric_comm b u, add_comm]
      _ ≤ ((u ⋆ b) + (b ⋆ v)) + u :=
        add_le_add (le_add_of_nonneg_right (ALMonoid.autometric_nonneg b v)) le_rfl
      _ = (v ⋆ u) + u := by rw [huv, ALMonoid.autometric_comm u v]
      _ = v := ALMonoid.autometric_add_of_le huv_le
  have hvb_le_vu : v ⋆ b ≤ v ⋆ u := by
    calc
      v ⋆ b = b ⋆ v := ALMonoid.autometric_comm v b
      _ ≤ (u ⋆ b) + (b ⋆ v) := le_add_of_nonneg_left (ALMonoid.autometric_nonneg u b)
      _ = v ⋆ u := huv.trans (ALMonoid.autometric_comm u v)
  have hub : u ≤ b := h3 v u b (sup_le huv_le hbv) hvb_le_vu
  exact ⟨hub, hbv⟩

private theorem sup_le_imp_le_of_specialInner {A : Type*} [ALMonoid A]
    (h4 : ∀ a b c : A, MetricBetween a b c → MetricBetween a c b → b = c) :
    ∀ a b c : A, b ⊔ c ≤ a → a ⋆ c ≤ a ⋆ b → b ≤ c := by
  intro a b c hbc_a hac_ab
  have hba : b ≤ a := le_sup_left.trans hbc_a
  have hca : c ≤ a := le_sup_right.trans hbc_a
  have hab_le_inf : a ⋆ b ≤ a ⋆ (b ⊓ c) := by
    rw [ALMonoid.autometric_comm a b, ALMonoid.autometric_comm a (b ⊓ c)]
    exact ALMonoid.autometric_le_autometric_of_le_of_le' inf_le_left hba
  have hinf_le_ab : a ⋆ (b ⊓ c) ≤ a ⋆ b := by
    have h1 : a ⋆ (b ⊓ c) ≤ (a ⋆ b) + (b ⋆ (b ⊓ c)) :=
      ALMonoid.autometric_triangle a b (b ⊓ c)
    have h2 : a ⋆ (b ⊓ c) ≤ (a ⋆ b) + (c ⋆ (b ⊓ c)) := by
      calc
        a ⋆ (b ⊓ c) ≤ (a ⋆ c) + (c ⋆ (b ⊓ c)) := ALMonoid.autometric_triangle a c (b ⊓ c)
        _ ≤ (a ⋆ b) + (c ⋆ (b ⊓ c)) := add_le_add_left hac_ab (c ⋆ (b ⊓ c))
    calc
      a ⋆ (b ⊓ c) ≤ ((a ⋆ b) + (b ⋆ (b ⊓ c))) ⊓ ((a ⋆ b) + (c ⋆ (b ⊓ c))) := le_inf h1 h2
      _ = (a ⋆ b) + ((b ⋆ (b ⊓ c)) ⊓ (c ⋆ (b ⊓ c))) := (ALMonoid.add_inf _ _ _).symm
      _ = (a ⋆ b) + 0 := by rw [ALMonoid.autometric_inf_inf_eq_zero]
      _ = a ⋆ b := add_zero _
  have heq : a ⋆ (b ⊓ c) = a ⋆ b := le_antisymm hinf_le_ab hab_le_inf
  have hm1 : MetricBetween a b (b ⊓ c) :=
    (metricBetween_of_le_of_le inf_le_left hba).symm
  have hm2 : MetricBetween a (b ⊓ c) b := by
    rw [metricBetween_iff]
    calc
      (a ⋆ (b ⊓ c)) + ((b ⊓ c) ⋆ b) = (a ⋆ b) + (b ⋆ (b ⊓ c)) := by
        rw [heq, ALMonoid.autometric_comm (b ⊓ c) b]
      _ = a ⋆ (b ⊓ c) := (metricBetween_iff.mp hm1)
      _ = a ⋆ b := heq
  exact inf_eq_left.mp (h4 a b (b ⊓ c) hm1 hm2).symm

/-- Four-way equivalence (`List.TFAE`) characterizing when lattice betweenness and metric
betweenness coincide in an `ALMonoid`:
1. `∀ a b c : A, LatticeBetween a b c ↔ MetricBetween a b c`;
2. `HasTransitivityT1 (MetricBetween (A := A))`;
3. `∀ a b c : A, b ⊔ c ≤ a → a ⋆ c ≤ a ⋆ b → b ≤ c`;
4. `∀ a b c : A, MetricBetween a b c → MetricBetween a c b → b = c`. -/
theorem latticeBetween_iff_metricBetween_tfae (A : Type*) [ALMonoid A] :
    List.TFAE
      [∀ a b c : A, LatticeBetween a b c ↔ MetricBetween a b c,
        HasTransitivityT1 (MetricBetween (A := A)),
        ∀ a b c : A, b ⊔ c ≤ a → a ⋆ c ≤ a ⋆ b → b ≤ c,
        ∀ a b c : A, MetricBetween a b c → MetricBetween a c b → b = c] := by
  tfae_have 1 → 2 := fun h a b c d habc hadb =>
    (h d b c).mp
      (hasTransitivityT1_latticeBetween A a b c d ((h a b c).mpr habc) ((h a d b).mpr hadb))
  tfae_have 2 → 4 := fun h =>
    hasSpecialInnerProperty_metricBetween_iff.mp
      (hasSpecialInnerProperty_metricBetween_of_hasTransitivityT1 h)
  tfae_have 4 → 3 := sup_le_imp_le_of_specialInner
  tfae_have 3 → 1 := latticeBetween_iff_metricBetween_of_sup_le_imp_le
  tfae_finish

/-- In any `ALMonoid`, lattice betweenness and metric betweenness are equivalent if and only if
metric betweenness has transitivity $t_1$. -/
theorem latticeBetween_iff_metricBetween_iff_hasTransitivityT1 (A : Type*) [ALMonoid A] :
    (∀ a b c : A, LatticeBetween a b c ↔ MetricBetween a b c) ↔
      HasTransitivityT1 (MetricBetween (A := A)) :=
  (latticeBetween_iff_metricBetween_tfae A).out 1 2

/-- In any `ALMonoid`, lattice betweenness and metric betweenness are equivalent if and only if
`b ⊔ c ≤ a → a ⋆ c ≤ a ⋆ b → b ≤ c` holds for all `a, b, c`. -/
theorem latticeBetween_iff_metricBetween_iff_sup_le_imp_le (A : Type*) [ALMonoid A] :
    (∀ a b c : A, LatticeBetween a b c ↔ MetricBetween a b c) ↔
      (∀ a b c : A, b ⊔ c ≤ a → a ⋆ c ≤ a ⋆ b → b ≤ c) :=
  (latticeBetween_iff_metricBetween_tfae A).out 1 3

/-- In any `ALMonoid`, lattice betweenness and metric betweenness are equivalent if and only if
`MetricBetween` satisfies the special inner property. -/
theorem latticeBetween_iff_metricBetween_iff_hasSpecialInnerProperty (A : Type*) [ALMonoid A] :
    (∀ a b c : A, LatticeBetween a b c ↔ MetricBetween a b c) ↔
      HasSpecialInnerProperty (MetricBetween (A := A)) :=
  ((latticeBetween_iff_metricBetween_tfae A).out 1 4).trans
    hasSpecialInnerProperty_metricBetween_iff.symm

/-- In any `ALMonoid`, transitivity $t_1$ for `MetricBetween` is equivalent to the special inner
property $\beta$ for `MetricBetween`. -/
theorem hasTransitivityT1_metricBetween_iff_hasSpecialInnerProperty (A : Type*) [ALMonoid A] :
    HasTransitivityT1 (MetricBetween (A := A)) ↔
      HasSpecialInnerProperty (MetricBetween (A := A)) :=
  ((latticeBetween_iff_metricBetween_tfae A).out 2 4).trans
    hasSpecialInnerProperty_metricBetween_iff.symm

/-- In any `ALMonoid`, transitivity $t_1$ for `MetricBetween` is equivalent to the condition
`∀ a b c, b ⊔ c ≤ a → a ⋆ c ≤ a ⋆ b → b ≤ c`. -/
theorem hasTransitivityT1_metricBetween_iff_sup_le_imp_le (A : Type*) [ALMonoid A] :
    HasTransitivityT1 (MetricBetween (A := A)) ↔
      (∀ a b c : A, b ⊔ c ≤ a → a ⋆ c ≤ a ⋆ b → b ≤ c) :=
  (latticeBetween_iff_metricBetween_tfae A).out 2 3

/-- In any `ALMonoid`, the condition `∀ a b c, b ⊔ c ≤ a → a ⋆ c ≤ a ⋆ b → b ≤ c` is equivalent
to the special inner property for `MetricBetween`. -/
theorem sup_le_imp_le_iff_hasSpecialInnerProperty (A : Type*) [ALMonoid A] :
    (∀ a b c : A, b ⊔ c ≤ a → a ⋆ c ≤ a ⋆ b → b ≤ c) ↔
      HasSpecialInnerProperty (MetricBetween (A := A)) :=
  ((latticeBetween_iff_metricBetween_tfae A).out 3 4).trans
    hasSpecialInnerProperty_metricBetween_iff.symm

/-- Literal reversal erratum: any `ALMonoid` satisfying `∀ a b c, a ≤ b ⊔ c → a ⋆ c ≤ a ⋆ b →
b ≤ c` collapses to a `Subsingleton` (setting `c = a`). -/
theorem subsingleton_of_forall_le_of_le_sup {A : Type*} [ALMonoid A]
    (h : ∀ a b c : A, a ≤ b ⊔ c → a ⋆ c ≤ a ⋆ b → b ≤ c) : Subsingleton A := by
  refine ⟨fun a b => ?_⟩
  have hba : b ≤ a := h a b a le_sup_right
    (by rw [ALMonoid.autometric_self]; exact ALMonoid.autometric_nonneg a b)
  have hab : a ≤ b := h b a b le_sup_right
    (by rw [ALMonoid.autometric_self]; exact ALMonoid.autometric_nonneg b a)
  exact le_antisymm hab hba

/-- Concrete counterexample on nonnegative integers `(0, 2, 1)` showing that the reversed condition
`a ≤ b ⊔ c → a ⋆ c ≤ a ⋆ b → b ≤ c` fails in `ℤ`. -/
theorem not_forall_le_of_le_sup_int_nonneg :
    ¬ ∀ a b c : ℤ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a ≤ b ⊔ c → a ⋆ c ≤ a ⋆ b → b ≤ c := by
  intro h
  have hbad := h 0 2 1 (by decide) (by decide) (by decide) (by decide)
    (by simp only [int_autometric_eq]; decide)
  revert hbad
  decide

/-- In `ℤ`, lattice betweenness and metric betweenness coincide. -/
theorem latticeBetween_iff_metricBetween_int :
    ∀ a b c : ℤ, LatticeBetween a b c ↔ MetricBetween a b c := by
  intro a b c
  refine ⟨MetricBetween.of_latticeBetween, fun hm => ?_⟩
  rw [metricBetween_iff, int_autometric_eq, int_autometric_eq, int_autometric_eq] at hm
  rw [latticeBetween_iff]
  rcases le_total a c with hac | hca
  · rw [inf_eq_left.mpr hac, sup_eq_right.mpr hac]
    rcases le_total a b with hab | hba <;> rcases le_total b c with hbc | hcb
    · exact ⟨hab, hbc⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr hab),
        abs_of_nonneg (sub_nonneg.mpr hcb), abs_of_nonpos (sub_nonpos.mpr hac)] at hm
      omega
    · rw [abs_of_nonneg (sub_nonneg.mpr hba),
        abs_of_nonpos (sub_nonpos.mpr (hba.trans hac)), abs_of_nonpos (sub_nonpos.mpr hac)] at hm
      omega
    · omega
  · rw [inf_eq_right.mpr hca, sup_eq_left.mpr hca]
    rcases le_total c b with hcb | hbc <;> rcases le_total b a with hba | hab
    · exact ⟨hcb, hba⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr hab),
        abs_of_nonneg (sub_nonneg.mpr (hca.trans hab)), abs_of_nonneg (sub_nonneg.mpr hca)] at hm
      omega
    · rw [abs_of_nonneg (sub_nonneg.mpr (hbc.trans hca)),
        abs_of_nonpos (sub_nonpos.mpr hbc), abs_of_nonneg (sub_nonneg.mpr hca)] at hm
      omega
    · omega

/-- Product stability of equivalence between lattice betweenness and metric betweenness. -/
theorem latticeBetween_iff_metricBetween_prod {A B : Type*} [ALMonoid A] [ALMonoid B]
    (hA : ∀ a b c : A, LatticeBetween a b c ↔ MetricBetween a b c)
    (hB : ∀ a b c : B, LatticeBetween a b c ↔ MetricBetween a b c) :
    ∀ x y z : A × B, LatticeBetween x y z ↔ MetricBetween x y z := by
  intro x y z
  rw [latticeBetween_prod_iff, metricBetween_prod_iff, hA x.1 y.1 z.1, hB x.2 y.2 z.2]

/-- In the non-chain infinite `ALMonoid` `ℤ × ℤ`, lattice betweenness and metric betweenness
coincide everywhere. -/
theorem latticeBetween_iff_metricBetween_intProd :
    ∀ x y z : ℤ × ℤ, LatticeBetween x y z ↔ MetricBetween x y z :=
  latticeBetween_iff_metricBetween_prod latticeBetween_iff_metricBetween_int
    latticeBetween_iff_metricBetween_int

/-- Intended-domain non-vacuity: the non-chain infinite `ALMonoid` `ℤ × ℤ` satisfies transitivity
$t_1$ for `MetricBetween` (and hence all four equivalent conditions of
`latticeBetween_iff_metricBetween_tfae`). -/
theorem hasTransitivityT1_metricBetween_intProd :
    HasTransitivityT1 (MetricBetween (A := ℤ × ℤ)) :=
  (latticeBetween_iff_metricBetween_iff_hasTransitivityT1 (ℤ × ℤ)).mp
    latticeBetween_iff_metricBetween_intProd

/-- Combined non-chain witness showing that `ℤ × ℤ` is not a chain yet satisfies all four
equivalent conditions `(1)–(4)`. -/
theorem intProd_four_way_witness :
    ¬ IsChain (· ≤ ·) (Set.univ : Set (ℤ × ℤ)) ∧
      (∀ x y z : ℤ × ℤ, LatticeBetween x y z ↔ MetricBetween x y z) ∧
      HasTransitivityT1 (MetricBetween (A := ℤ × ℤ)) ∧
      (∀ x y z : ℤ × ℤ, y ⊔ z ≤ x → x ⋆ z ≤ x ⋆ y → y ≤ z) ∧
      HasSpecialInnerProperty (MetricBetween (A := ℤ × ℤ)) := by
  have h1 := latticeBetween_iff_metricBetween_intProd
  have h2 := hasTransitivityT1_metricBetween_intProd
  have h3 := (latticeBetween_iff_metricBetween_iff_sup_le_imp_le (ℤ × ℤ)).mp h1
  have h4 := (latticeBetween_iff_metricBetween_iff_hasSpecialInnerProperty (ℤ × ℤ)).mp h1
  have hnc : ¬ IsChain (· ≤ ·) (Set.univ : Set (ℤ × ℤ)) := by
    intro hch
    have hcomp := hch (x := ((1 : ℤ), (0 : ℤ))) trivial (y := ((0 : ℤ), (1 : ℤ))) trivial
      (by decide)
    rcases hcomp with h | h <;> revert h <;> decide
  exact ⟨hnc, h1, h2, h3, h4⟩

/-! ### Metric convexity and autometric atoms -/

/-- A space `A` equipped with `+` and `⋆` is metrically convex if for any `a ≠ b` there exists
`x : A` strictly between `a` and `b` (`a ≠ x`, `x ≠ b`, and `MetricBetween a x b`). -/
def IsMetricallyConvex (A : Type*) [Add A] [HasAutometric A] : Prop :=
  ∀ a b : A, a ≠ b → ∃ x : A, a ≠ x ∧ x ≠ b ∧ MetricBetween a x b

/-- Definitional unfolding of `IsMetricallyConvex`. -/
theorem isMetricallyConvex_def (A : Type*) [Add A] [HasAutometric A] :
    IsMetricallyConvex A =
      ∀ a b : A, a ≠ b → ∃ x : A, a ≠ x ∧ x ≠ b ∧ MetricBetween a x b := rfl

/-- Universal characterization of `IsMetricallyConvex`. -/
@[simp, grind =]
theorem isMetricallyConvex_iff {A : Type*} [Add A] [HasAutometric A] :
    IsMetricallyConvex A ↔
      ∀ a b : A, a ≠ b → ∃ x : A, a ≠ x ∧ x ≠ b ∧ MetricBetween a x b := Iff.rfl

/-- A nonzero element `c` is an atom if there is no element `x` satisfying `0 < x ∧ x < c`. -/
def IsAutometricAtom {A : Type*} [Zero A] [LT A] (c : A) : Prop :=
  c ≠ 0 ∧ ¬ ∃ x : A, 0 < x ∧ x < c

/-- Definitional unfolding of `IsAutometricAtom`. -/
theorem isAutometricAtom_def {A : Type*} [Zero A] [LT A] (c : A) :
    IsAutometricAtom c = (c ≠ 0 ∧ ¬ ∃ x : A, 0 < x ∧ x < c) := rfl

/-- Order characterization of `IsAutometricAtom`. -/
@[simp, grind =]
theorem isAutometricAtom_iff {A : Type*} [Zero A] [LT A] {c : A} :
    IsAutometricAtom c ↔ c ≠ 0 ∧ ¬ ∃ x : A, 0 < x ∧ x < c := Iff.rfl

/-- `ℚ` is metrically convex (using the midpoint `(a + b) / 2`). -/
theorem isMetricallyConvex_rat : IsMetricallyConvex ℚ := by
  intro a b hab
  refine ⟨(a + b) / 2, ?_, ?_, ?_⟩
  · intro h
    apply hab
    linarith
  · intro h
    apply hab
    linarith
  · rw [metricBetween_iff, rat_autometric_eq, rat_autometric_eq, rat_autometric_eq]
    have h1 : a - (a + b) / 2 = (a - b) / 2 := by ring
    have h2 : (a + b) / 2 - b = (a - b) / 2 := by ring
    rw [h1, h2]
    rcases le_or_gt a b with hle | hlt
    · rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by norm_num)),
        abs_of_nonpos (sub_nonpos.mpr hle)]
      ring
    · rw [abs_of_pos (div_pos (sub_pos.mpr hlt) (by norm_num)),
        abs_of_pos (sub_pos.mpr hlt)]
      ring

/-- No positive rational number is an autometric atom. -/
theorem not_isAutometricAtom_rat_of_pos {c : ℚ} (hc : 0 < c) : ¬ IsAutometricAtom c := by
  rintro ⟨_, hno⟩
  exact hno ⟨c / 2, by linarith, by linarith⟩

/-- In `ℤ`, `1` is an autometric atom. -/
theorem isAutometricAtom_one_int : IsAutometricAtom (1 : ℤ) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨x, hx0, hx1⟩
  omega

/-- `ℤ` is not metrically convex (no integer lies strictly metrically between `0` and `1`). -/
theorem not_isMetricallyConvex_int : ¬ IsMetricallyConvex ℤ := by
  intro hconv
  obtain ⟨x, hx0, hx1, hm⟩ := hconv 0 1 (by decide)
  rw [metricBetween_iff, int_autometric_eq, int_autometric_eq, int_autometric_eq] at hm
  have h01 : |(0 : ℤ) - 1| = 1 := by decide
  rw [h01] at hm
  rcases le_total x 0 with hx | hx
  · rw [abs_of_nonneg (sub_nonneg.mpr hx),
      abs_of_nonpos (sub_nonpos.mpr (hx.trans (by decide)))] at hm
    omega
  · rcases le_total x 1 with hx' | hx'
    · omega
    · rw [abs_of_nonpos (sub_nonpos.mpr hx), abs_of_nonneg (sub_nonneg.mpr hx')] at hm
      omega

/-- In any metrically convex `ALMonoid` in which metric betweenness implies lattice betweenness,
no positive element is an atom. -/
theorem not_isAutometricAtom_of_pos_of_isMetricallyConvex {A : Type*} [ALMonoid A]
    (hconv : IsMetricallyConvex A)
    (himp : ∀ a b c : A, MetricBetween a b c → LatticeBetween a b c)
    {c : A} (hc : 0 < c) : ¬ IsAutometricAtom c := by
  rintro ⟨hc0, hno⟩
  obtain ⟨x, hx0, hxc, hm⟩ := hconv 0 c hc0.symm
  obtain ⟨h0x, hxc_le⟩ := himp 0 x c hm
  rw [inf_eq_left.mpr hc.le] at h0x
  rw [sup_eq_right.mpr hc.le] at hxc_le
  exact hno ⟨x, lt_of_le_of_ne h0x hx0, lt_of_le_of_ne hxc_le hxc⟩

/-! ### $B$-linearity and $D$-linearity -/

/-- An `n`-tuple `p : Fin n → A` is `B`-linear with respect to a ternary relation `B` if `n ≥ 3`,
the points of `p` are pairwise distinct, and some permutation `σ` satisfies `B (p (σ i)) (p (σ j))
(p (σ k))` for all `i < j < k`. -/
def IsBLinear {A : Type*} {n : ℕ} (B : A → A → A → Prop) (p : Fin n → A) : Prop :=
  Function.Injective p ∧ 3 ≤ n ∧
    ∃ σ : Equiv.Perm (Fin n), ∀ i j k : Fin n, i < j → j < k → B (p (σ i)) (p (σ j)) (p (σ k))

/-- Definitional unfolding of `IsBLinear`. -/
theorem isBLinear_def {A : Type*} {n : ℕ} (B : A → A → A → Prop) (p : Fin n → A) :
    IsBLinear B p =
      (Function.Injective p ∧ 3 ≤ n ∧
        ∃ σ : Equiv.Perm (Fin n),
          ∀ i j k : Fin n, i < j → j < k → B (p (σ i)) (p (σ j)) (p (σ k))) := rfl

/-- Characterization of `IsBLinear`. -/
@[simp, grind =]
theorem isBLinear_iff {A : Type*} {n : ℕ} {B : A → A → A → Prop} {p : Fin n → A} :
    IsBLinear B p ↔
      Function.Injective p ∧ 3 ≤ n ∧
        ∃ σ : Equiv.Perm (Fin n),
          ∀ i j k : Fin n, i < j → j < k → B (p (σ i)) (p (σ j)) (p (σ k)) := Iff.rfl

/-- Monotonicity of `IsBLinear` under implication of ternary betweenness relations. -/
theorem IsBLinear.mono {A : Type*} {B₁ B₂ : A → A → A → Prop}
    (hmono : ∀ a b c : A, B₁ a b c → B₂ a b c) {n : ℕ} {p : Fin n → A}
    (h : IsBLinear B₁ p) : IsBLinear B₂ p :=
  let ⟨hinj, hn, σ, hB⟩ := h
  ⟨hinj, hn, σ, fun i j k hij hjk => hmono _ _ _ (hB i j k hij hjk)⟩

/-- An `n`-tuple `p : Fin n → A` is `D`-linear if `n ≥ 3`, its points are pairwise distinct, and
some permutation `σ` satisfies `q 0 ⋆ q (n - 1) = ∑ i : Fin (n - 1), q i ⋆ q (i + 1)` where
`q := p ∘ σ`. -/
def IsDLinear {A : Type*} [AddCommMonoid A] [HasAutometric A] {n : ℕ} (p : Fin n → A) : Prop :=
  Function.Injective p ∧ ∃ hn : 3 ≤ n, ∃ σ : Equiv.Perm (Fin n),
    p (σ ⟨0, by omega⟩) ⋆ p (σ ⟨n - 1, by omega⟩) =
      ∑ i : Fin (n - 1), p (σ ⟨i.1, by omega⟩) ⋆ p (σ ⟨i.1 + 1, by omega⟩)

/-- Definitional unfolding of `IsDLinear`. -/
theorem isDLinear_def {A : Type*} [AddCommMonoid A] [HasAutometric A]
    {n : ℕ} (p : Fin n → A) :
    IsDLinear p =
      (Function.Injective p ∧ ∃ hn : 3 ≤ n, ∃ σ : Equiv.Perm (Fin n),
        p (σ ⟨0, by omega⟩) ⋆ p (σ ⟨n - 1, by omega⟩) =
          ∑ i : Fin (n - 1), p (σ ⟨i.1, by omega⟩) ⋆ p (σ ⟨i.1 + 1, by omega⟩)) := rfl

/-- Characterization of `IsDLinear`. -/
@[simp, grind =]
theorem isDLinear_iff {A : Type*} [AddCommMonoid A] [HasAutometric A]
    {n : ℕ} {p : Fin n → A} :
    IsDLinear p ↔
      Function.Injective p ∧ ∃ hn : 3 ≤ n, ∃ σ : Equiv.Perm (Fin n),
        p (σ ⟨0, by omega⟩) ⋆ p (σ ⟨n - 1, by omega⟩) =
          ∑ i : Fin (n - 1), p (σ ⟨i.1, by omega⟩) ⋆ p (σ ⟨i.1 + 1, by omega⟩) := Iff.rfl

private theorem metricBLinear_sum_eq {A : Type*} [LatticeAutometrizedAlgebra A]
    {n : ℕ} {q : Fin n → A}
    (hq : ∀ i j k : Fin n, i < j → j < k → MetricBetween (q i) (q j) (q k)) :
    ∀ m : ℕ, (hm : m < n) →
      q ⟨0, Nat.zero_lt_of_lt hm⟩ ⋆ q ⟨m, hm⟩ =
        ∑ i : Fin m,
          q ⟨i.1, Nat.lt_trans i.2 hm⟩ ⋆ q ⟨i.1 + 1, Nat.lt_of_le_of_lt i.2 hm⟩ := by
  intro m hm
  induction m with
  | zero =>
    simp [AutometrizedAlgebra.autometric_self]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hm_lt : m < n := Nat.lt_of_succ_lt hm
    have hprev := ih hm_lt
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← hprev]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [AutometrizedAlgebra.autometric_self, zero_add]
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      exact (metricBetween_iff.mp (hq ⟨0, Nat.zero_lt_of_lt hm⟩ ⟨m, hm_lt⟩ ⟨m + 1, hm⟩
        hm_pos (Nat.lt_succ_self m))).symm

/-- Metric `B`-linearity implies `D`-linearity in every `ALMonoid`. -/
theorem IsDLinear.of_isMetricBLinear {A : Type*} [ALMonoid A] {n : ℕ} {p : Fin n → A}
    (h : IsBLinear (MetricBetween (A := A)) p) : IsDLinear p := by
  rcases h with ⟨hinj, hn, σ, hB⟩
  refine ⟨hinj, hn, σ, ?_⟩
  have hm := metricBLinear_sum_eq (q := p ∘ σ) hB (n - 1) (by omega)
  exact hm

/-- Lattice `B`-linearity implies `D`-linearity in every `ALMonoid`. -/
theorem IsDLinear.of_isLatticeBLinear {A : Type*} [ALMonoid A] {n : ℕ} {p : Fin n → A}
    (h : IsBLinear (LatticeBetween (A := A)) p) : IsDLinear p :=
  IsDLinear.of_isMetricBLinear (h.mono fun _ _ _ => MetricBetween.of_latticeBetween)

private def fin4WitnessPerm : Equiv.Perm (Fin 4) where
  toFun := ![1, 3, 0, 2]
  invFun := ![2, 0, 3, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Concrete non-vacuity witness of length 4 on the non-chain `ALMonoid` `ℤ × ℤ`: the unordered
4-tuple `![(1, 2), (0, 0), (3, 2), (1, 0)]` is lattice `B`-linear, metric `B`-linear, and
`D`-linear. -/
theorem intProd_bLinear_dLinear_witness :
    let p : Fin 4 → ℤ × ℤ := ![((1 : ℤ), 2), (0, 0), (3, 2), (1, 0)]
    IsBLinear (LatticeBetween (A := ℤ × ℤ)) p ∧
      IsBLinear (MetricBetween (A := ℤ × ℤ)) p ∧
      IsDLinear p := by
  dsimp only
  set p : Fin 4 → ℤ × ℤ := ![((1 : ℤ), 2), (0, 0), (3, 2), (1, 0)]
  have hinj : Function.Injective p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [p] at hij <;>
      first | rfl | exact absurd hij (by decide)
  have hmono : Monotone (p ∘ fin4WitnessPerm) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | (dsimp only [Function.comp_apply, fin4WitnessPerm, p]; decide)
  have hlat : IsBLinear (LatticeBetween (A := ℤ × ℤ)) p :=
    ⟨hinj, by decide, fin4WitnessPerm, fun _ _ _ hij hjk =>
      latticeBetween_of_le_of_le (hmono hij.le) (hmono hjk.le)⟩
  have hmet : IsBLinear (MetricBetween (A := ℤ × ℤ)) p :=
    hlat.mono fun _ _ _ => MetricBetween.of_latticeBetween
  exact ⟨hlat, hmet, IsDLinear.of_isLatticeBLinear hlat⟩

end Papers.arxiv_2402_01907
