module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicanor Carrasco-Vargas, "On a Rice theorem
   for dynamical properties of SFTs on groups", arXiv:2401.10347,
   https://arxiv.org/abs/2401.10347, DOI: https://doi.org/10.1007/s00013-025-02125-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.ComputableAnalysis.CauchyReal
public import PaperLib.GroupTheory.Amenable.Elementary
public import Papers.arxiv_2401_10347.BergerRice

import Mathlib.Computability.PartrecCode

/-!
# Uncomputability and Undecidability of Dynamical Invariants of SFTs

Formalizes Section 4 of `arXiv:2401.10347` (`main.tex:301-338`):

1. Dynamical invariants `IsDynamicalInvariant`, class-restricted invariants
   `IsDynamicalInvariantOn`, presentation-level real computability
   `IsComputableRealFromPresentations` and partial class-restricted real computability
   `IsComputableRealFromPresentationsOn`, equivalence with the admissible Cauchy representation
   `Computability.cauchyRepReal` and arbitrary rational precision, and independence of the finite
   symmetric generating set.
2. Constancy of computable real-valued dynamical invariants monotone under disjoint unions and
   products with nonempty systems, both within a closed class `C`
   (`Remark computability-of-invariants-within-a-class`) and across all `G`-SFTs
   (`thm:invariants-monotone-by-products-and-unions-are-constants`), together with the nonempty-SFT
   variant and non-computability of topological entropy `MulSubshift.topEntropy` over amenable
   groups with undecidable domino problem.
3. Undecidability or triviality of upper and lower level sets (`≥ r`, `≤ r`, `> r`, `< r`) for
   poset-valued dynamical invariants that are non-increasing under factor maps and minimal at the
   empty subshift (`thm:undecidability=000020of=000020monotone=000020invariants`).

## Main declarations

* `Papers.arxiv_2401_10347.IsDynamicalInvariant`,
  `Papers.arxiv_2401_10347.IsDynamicalInvariantOn`,
  `Papers.arxiv_2401_10347.IsComputableRealFromPresentations`,
  `Papers.arxiv_2401_10347.IsComputableRealFromPresentationsOn`: dynamical invariants and
  computability from SFT presentations.
* `Papers.arxiv_2401_10347.sftPresentationRep`,
  `Papers.arxiv_2401_10347.isComputableRealFromPresentations_iff_cauchyRepReal`,
  `Papers.arxiv_2401_10347.isComputableRealFromPresentationsOn_iff_cauchyRepReal`,
  `Papers.arxiv_2401_10347.isComputableRealFromPresentations_iff_natRep_cauchyRepReal`,
  `Papers.arxiv_2401_10347.isComputableRealFromPresentationsOn_iff_rat_precision`,
  `Papers.arxiv_2401_10347.isComputableRealFromPresentations_iff_rat_precision`,
  `Papers.arxiv_2401_10347.isComputableRealFromPresentations_iff_of_isDynamicalInvariant`:
  Cauchy-representation, rational-precision, and generating-set invariance characterizations.
* `Papers.arxiv_2401_10347.eq_of_isComputableRealFromPresentationsOn`,
  `Papers.arxiv_2401_10347.eq_of_isComputableRealFromPresentations`,
  `Papers.arxiv_2401_10347.eq_of_isComputableRealFromPresentationsOn_nonempty`: Rice-type
  constancy theorems for monotone computable real-valued invariants.
* `Papers.arxiv_2401_10347.not_isComputableRealFromPresentationsOn_nonempty_topEntropy`,
  `Papers.arxiv_2401_10347.not_isComputableRealFromPresentations_topEntropy`: uncomputability of
  topological entropy from SFT presentations over amenable groups with undecidable domino problem.
* `Papers.arxiv_2401_10347.not_isNontrivialOnSFTs_or_not_decidableOnPresentations_le`,
  `Papers.arxiv_2401_10347.not_isNontrivialOnSFTs_or_not_decidableOnPresentations_lt`,
  `Papers.arxiv_2401_10347.not_isNontrivialOnSFTs_or_not_decidableOnPresentations_ge`,
  `Papers.arxiv_2401_10347.not_isNontrivialOnSFTs_or_not_decidableOnPresentations_gt`:
  triviality or undecidability of monotone poset-valued invariants.

## Source correspondence

* `main.tex` (`arXiv:2401.10347`):
  - Section 4 definitions (line 302),
  - `thm:invariants-monotone-by-products-and-unions-are-constants` (lines 311–318),
  - Topological entropy corollary and nonempty remark (line 319),
  - `Remark computability-of-invariants-within-a-class` (lines 320–324),
  - `thm:undecidability=000020of=000020monotone=000020invariants` (lines 328–338).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_10347

open Set Function SymbolicDynamics.FullShift
open scoped Topology
open scoped Papers.arxiv_2401_10347

/-! ### 1. Dynamical invariants and computability from presentations -/

section InvariantsAndComputability

/-- A **dynamical invariant** of `G`-subshifts over finite discrete alphabets taking values in `R`
is a map invariant under topological conjugacy (`MulSubshiftEquiv`). -/
def IsDynamicalInvariant (G R : Type*) [Monoid G]
    (I : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → R) : Prop :=
  ∀ {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {X : MulSubshift A G} {Y : MulSubshift B G},
    MulSubshiftEquiv X Y → I X = I Y

/-- Definitional equality for `IsDynamicalInvariant`. -/
theorem isDynamicalInvariant_def (G R : Type*) [Monoid G]
    (I : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → R) :
    IsDynamicalInvariant G R I =
      (∀ {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
        [TopologicalSpace B] [DiscreteTopology B] [Finite B]
        {X : MulSubshift A G} {Y : MulSubshift B G},
        MulSubshiftEquiv X Y → I X = I Y) := by rfl

/-- Unfolding equivalence for `IsDynamicalInvariant`. -/
@[simp]
theorem isDynamicalInvariant_iff {G R : Type*} [Monoid G]
    {I : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → R} :
    IsDynamicalInvariant G R I ↔
      ∀ {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
        [TopologicalSpace B] [DiscreteTopology B] [Finite B]
        {X : MulSubshift A G} {Y : MulSubshift B G},
        MulSubshiftEquiv X Y → I X = I Y := Iff.rfl

/-- Applying conjugacy invariance of an `IsDynamicalInvariant`. -/
theorem IsDynamicalInvariant.eq_of_equiv {G R : Type*} [Monoid G]
    {I : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → R}
    (hI : IsDynamicalInvariant G R I)
    {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {X : MulSubshift A G} {Y : MulSubshift B G} (e : MulSubshiftEquiv X Y) :
    I X = I Y :=
  hI e

/-- A **dynamical invariant on a class `C`** of `G`-subshifts over finite discrete alphabets is a
map invariant under topological conjugacy between members of `C`. -/
def IsDynamicalInvariantOn (G R : Type*) [Monoid G]
    (C : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop)
    (I : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → R) : Prop :=
  ∀ {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {X : MulSubshift A G} {Y : MulSubshift B G},
    C X → C Y → MulSubshiftEquiv X Y → I X = I Y

/-- Definitional equality for `IsDynamicalInvariantOn`. -/
theorem isDynamicalInvariantOn_def (G R : Type*) [Monoid G]
    (C : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop)
    (I : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → R) :
    IsDynamicalInvariantOn G R C I =
      (∀ {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
        [TopologicalSpace B] [DiscreteTopology B] [Finite B]
        {X : MulSubshift A G} {Y : MulSubshift B G},
        C X → C Y → MulSubshiftEquiv X Y → I X = I Y) := by rfl

/-- Unfolding equivalence for `IsDynamicalInvariantOn`. -/
@[simp]
theorem isDynamicalInvariantOn_iff {G R : Type*} [Monoid G]
    {C : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop}
    {I : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → R} :
    IsDynamicalInvariantOn G R C I ↔
      ∀ {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
        [TopologicalSpace B] [DiscreteTopology B] [Finite B]
        {X : MulSubshift A G} {Y : MulSubshift B G},
        C X → C Y → MulSubshiftEquiv X Y → I X = I Y := Iff.rfl

/-- Every global dynamical invariant restricts to a dynamical invariant on any class `C`. -/
theorem IsDynamicalInvariant.on {G R : Type*} [Monoid G]
    (C : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop)
    {I : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → R}
    (hI : IsDynamicalInvariant G R I) :
    IsDynamicalInvariantOn G R C I :=
  fun _ _ e ↦ hI e

/-- A real-valued invariant `I` is **computable from presentations** along `gen : ι → G` if there
exists a computable binary function `approx : SFTPresentation ι → ℕ → ℚ` approximating
`I (P.toSubshift gen)` within `2 ^ (-k)`. -/
def IsComputableRealFromPresentations {G : Type*} {ι : Type} [Group G] [DecidableEq ι]
    [Primcodable ι] (gen : ι → G)
    (I : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → ℝ) : Prop :=
  ∃ approx : SFTPresentation ι → ℕ → ℚ, Computable₂ approx ∧
    ∀ (P : SFTPresentation ι) (k : ℕ),
      |I (P.toSubshift gen) - (approx P k : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ))

/-- Definitional equality for `IsComputableRealFromPresentations`. -/
theorem isComputableRealFromPresentations_def {G : Type*} {ι : Type} [Group G] [DecidableEq ι]
    [Primcodable ι] (gen : ι → G)
    (I : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → ℝ) :
    IsComputableRealFromPresentations gen I =
      (∃ approx : SFTPresentation ι → ℕ → ℚ, Computable₂ approx ∧
        ∀ (P : SFTPresentation ι) (k : ℕ),
          |I (P.toSubshift gen) - (approx P k : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ))) := by rfl

/-- Unfolding equivalence for `IsComputableRealFromPresentations`. -/
@[simp]
theorem isComputableRealFromPresentations_iff {G : Type*} {ι : Type} [Group G] [DecidableEq ι]
    [Primcodable ι] {gen : ι → G}
    {I : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → ℝ} :
    IsComputableRealFromPresentations gen I ↔
      ∃ approx : SFTPresentation ι → ℕ → ℚ, Computable₂ approx ∧
        ∀ (P : SFTPresentation ι) (k : ℕ),
          |I (P.toSubshift gen) - (approx P k : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ)) := Iff.rfl

/-- A real-valued invariant `I` is **computable from presentations on `C`** along `gen : ι → G`
if there exists a partial computable binary approximator `approx : SFTPresentation ι → ℕ →. ℚ`
that halts and approximates `I (P.toSubshift gen)` within `2 ^ (-k)` whenever `P.toSubshift gen`
satisfies `C`. -/
def IsComputableRealFromPresentationsOn {G : Type*} {ι : Type} [Group G] [DecidableEq ι]
    [Primcodable ι] (gen : ι → G)
    (C : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop)
    (I : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → ℝ) : Prop :=
  ∃ approx : SFTPresentation ι → ℕ →. ℚ, Partrec₂ approx ∧
    ∀ (P : SFTPresentation ι) (k : ℕ), C (P.toSubshift gen) →
      ∃ r ∈ approx P k, |I (P.toSubshift gen) - (r : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ))

/-- Definitional equality for `IsComputableRealFromPresentationsOn`. -/
theorem isComputableRealFromPresentationsOn_def {G : Type*} {ι : Type} [Group G] [DecidableEq ι]
    [Primcodable ι] (gen : ι → G)
    (C : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop)
    (I : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → ℝ) :
    IsComputableRealFromPresentationsOn gen C I =
      (∃ approx : SFTPresentation ι → ℕ →. ℚ, Partrec₂ approx ∧
        ∀ (P : SFTPresentation ι) (k : ℕ), C (P.toSubshift gen) →
          ∃ r ∈ approx P k, |I (P.toSubshift gen) - (r : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ))) := by rfl

/-- Unfolding equivalence for `IsComputableRealFromPresentationsOn`. -/
@[simp]
theorem isComputableRealFromPresentationsOn_iff {G : Type*} {ι : Type} [Group G] [DecidableEq ι]
    [Primcodable ι] {gen : ι → G}
    {C : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop}
    {I : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → ℝ} :
    IsComputableRealFromPresentationsOn gen C I ↔
      ∃ approx : SFTPresentation ι → ℕ →. ℚ, Partrec₂ approx ∧
        ∀ (P : SFTPresentation ι) (k : ℕ), C (P.toSubshift gen) →
          ∃ r ∈ approx P k, |I (P.toSubshift gen) - (r : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ)) := Iff.rfl

/-- Global computability from presentations implies computability on any class `C`. -/
theorem IsComputableRealFromPresentations.on {G : Type*} {ι : Type} [Group G] [DecidableEq ι]
    [Primcodable ι] {gen : ι → G}
    (C : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop)
    {I : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → ℝ}
    (hI : IsComputableRealFromPresentations gen I) :
    IsComputableRealFromPresentationsOn gen C I :=
  let ⟨approx, hc, hb⟩ := hI
  ⟨fun P k ↦ Part.some (approx P k), hc.partrec,
    fun P k _ ↦ ⟨approx P k, Part.mem_some _, hb P k⟩⟩

/-- Global computability from presentations coincides with computability on the universal class. -/
theorem isComputableRealFromPresentations_iff_on_univ {G : Type*} {ι : Type} [Group G]
    [DecidableEq ι] [Primcodable ι] (gen : ι → G)
    (I : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → ℝ) :
    IsComputableRealFromPresentations gen I ↔
      IsComputableRealFromPresentationsOn gen (fun {_} _ _ ↦ True) I := by
  refine ⟨fun h ↦ h.on _, fun ⟨approx, hp, hb⟩ ↦ ?_⟩
  have hdom : ∀ q : SFTPresentation ι × ℕ, (approx q.1 q.2).Dom := fun q ↦ by
    obtain ⟨r, hr, _⟩ := hb q.1 q.2 trivial
    exact Part.dom_iff_mem.mpr ⟨r, hr⟩
  let f : SFTPresentation ι × ℕ → ℚ := fun q ↦ (approx q.1 q.2).get (hdom q)
  have hf : Computable f := Partrec.of_eq_tot hp fun q ↦ Part.get_mem (hdom q)
  refine ⟨fun P k ↦ f (P, k), hf.to₂, fun P k ↦ ?_⟩
  obtain ⟨r, hr, hle⟩ := hb P k trivial
  have heq : f (P, k) = r := Part.mem_unique (Part.get_mem (hdom (P, k))) hr
  dsimp only
  rwa [heq]

/-- Every `SFTPresentation ι` type is countably infinite. -/
theorem infinite_sftPresentation (ι : Type) [DecidableEq ι] : Infinite (SFTPresentation ι) := by
  refine Infinite.of_injective (fun n : ℕ ↦
      ({ alphabet := {n}
         forbidden := ∅
         pattern_mem_alphabet := fun _ hp ↦ False.elim (Finset.notMem_empty _ hp) } :
        SFTPresentation ι)) fun m n hmn ↦ ?_
  have h1 := congrArg SFTPresentation.alphabet hmn
  exact Finset.singleton_injective h1

/-- Canonical partial representation of `SFTPresentation ι` induced by its `Primcodable`
encoding via `Encodable.decode₂`. -/
def sftPresentationRep (ι : Type) [DecidableEq ι] [Primcodable ι] :
    Weihrauch.Representation (SFTPresentation ι) where
  toPFun p := ⟨(Encodable.decode₂ (SFTPresentation ι) (p 0)).isSome,
    fun h ↦ (Encodable.decode₂ (SFTPresentation ι) (p 0)).get h⟩
  surjective P := ⟨fun _ ↦ Encodable.encode P, by simp⟩

/-- Definitional equality for `sftPresentationRep`. -/
theorem sftPresentationRep_def (ι : Type) [DecidableEq ι] [Primcodable ι] (p : ℕ → ℕ) :
    sftPresentationRep ι p =
      ⟨(Encodable.decode₂ (SFTPresentation ι) (p 0)).isSome,
        fun h ↦ (Encodable.decode₂ (SFTPresentation ι) (p 0)).get h⟩ := by rfl

/-- Membership characterization for `sftPresentationRep`. -/
@[simp]
theorem mem_sftPresentationRep_iff {ι : Type} [DecidableEq ι] [Primcodable ι]
    {p : ℕ → ℕ} {P : SFTPresentation ι} :
    P ∈ sftPresentationRep ι p ↔ p 0 = Encodable.encode P := by
  rw [sftPresentationRep_def, Part.mem_mk_iff]
  constructor
  · rintro ⟨hs, hget⟩
    have hdec : Encodable.decode₂ (SFTPresentation ι) (p 0) = some P := by
      rw [← hget, Option.some_get]
    exact (Encodable.decode₂_eq_some.mp hdec).symm
  · intro hp
    have hdec : Encodable.decode₂ (SFTPresentation ι) (p 0) = some P :=
      Encodable.decode₂_eq_some.mpr hp.symm
    refine ⟨by simp [hdec], ?_⟩
    simp [hdec]

private lemma computable_prefixWord_const :
    Computable fun kn : ℕ × ℕ ↦ Computability.prefixWord (fun _ ↦ kn.1) kn.2 := by
  let step : ℕ × ℕ → ℕ × List ℕ → List ℕ := fun kn p ↦ p.2 ++ [kn.1]
  have hstep : Computable₂ step :=
    (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      (Computable.fst.comp Computable.fst)).to₂
  refine (Computable.nat_rec Computable.snd (Computable.const ([] : List ℕ)) hstep).of_eq
    fun kn ↦ ?_
  induction kn.2 with
  | zero => simp
  | succ n ih =>
    dsimp only at ih ⊢
    rw [Computability.prefixWord_succ, ih]

/-- An invariant `I` is computable from presentations along `gen` iff `P ↦ I (P.toSubshift gen)`
is `(sftPresentationRep ι, cauchyRepReal)`-computable. -/
theorem isComputableRealFromPresentations_iff_cauchyRepReal {G : Type*} {ι : Type} [Group G]
    [DecidableEq ι] [Primcodable ι] (gen : ι → G)
    (I : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → ℝ) :
    IsComputableRealFromPresentations gen I ↔
      Computability.IsComputableMap (sftPresentationRep ι) Computability.cauchyRepReal
        (((fun P : SFTPresentation ι ↦ I (P.toSubshift gen)) :
          SFTPresentation ι → ℝ) : SFTPresentation ι →. ℝ) := by
  constructor
  · rintro ⟨approx, happrox, hbnd⟩
    let opt : ℕ × ℕ → ℚ := fun p ↦
      Option.casesOn (motive := fun _ ↦ ℚ)
        (Encodable.decode₂ (SFTPresentation ι) p.1) (0 : ℚ) fun P ↦ approx P (p.2 + 1)
    let ψ : ℕ → ℕ → ℕ := fun n ℓ ↦ @Encodable.encode ℚ Primcodable.toEncodable (opt (n, ℓ))
    have hdec : Computable (Encodable.decode₂ (SFTPresentation ι)) :=
      Primrec.decode₂.to_comp
    have hopt : Computable opt :=
      Computable.option_casesOn (α := ℕ × ℕ) (β := SFTPresentation ι) (σ := ℚ)
        (hdec.comp Computable.fst) (Computable.const (0 : ℚ))
        (happrox.comp Computable.snd
          (Computable.succ.comp (Computable.snd.comp Computable.fst))).to₂
    have hψ : Computable₂ ψ := Computable₂.mk (Computable.encode.comp hopt)
    refine Computability.isComputableMap_iff.mpr
      ⟨fun p ↦ Part.some (ψ (p 0)), Computability.isType2Computable_apply_zero hψ,
        Computability.isRealizer_lift_iff.mpr fun p P hpP ↦ ?_⟩
    rw [mem_sftPresentationRep_iff] at hpP
    refine ⟨ψ (p 0), Part.mem_some _, Computability.mem_cauchyRepReal_of_abs_sub_le fun m ↦ ?_⟩
    have hψ_eq :
        ψ (p 0) m = @Encodable.encode ℚ Primcodable.toEncodable (approx P (m + 1)) := by
      simp [ψ, opt, hpP]
    have hof : Denumerable.ofNat ℚ (ψ (p 0) m) = approx P (m + 1) := by
      rw [hψ_eq, Denumerable.ofNat_encode]
    rw [hof]
    simpa [Nat.cast_add, Nat.cast_one] using hbnd P (m + 1)
  · intro hcomp
    obtain ⟨F, hF, hreal⟩ := Computability.isComputableMap_iff.mp hcomp
    obtain ⟨φ, hφ_comp, hφ_mono, rfl⟩ := Computability.isType2Computable_iff.mp hF
    have hspec : ∀ P : SFTPresentation ι,
        ∃ q ∈ Computability.evalWordMachine φ (fun _ ↦ Encodable.encode P),
          I (P.toSubshift gen) ∈ Computability.cauchyRepReal q := fun P ↦
      Computability.isRealizer_lift_iff.mp hreal (mem_sftPresentationRep_iff.mpr rfl)
    have hlen : ∀ Pk : SFTPresentation ι × ℕ,
        ∃ n : ℕ, Pk.2 < (φ (Computability.prefixWord (fun _ ↦ Encodable.encode Pk.1) n)).length :=
      fun Pk ↦
        let ⟨_, hq, _⟩ := hspec Pk.1
        (hφ_mono.mem_evalWordMachine_iff.mp hq).1 Pk.2
    have hφ_nat : Computable fun kn : ℕ × ℕ ↦
        φ (Computability.prefixWord (fun _ ↦ kn.1) kn.2) :=
      hφ_comp.comp computable_prefixWord_const
    have hlen_nat : ComputablePred fun p : (ℕ × ℕ) × ℕ ↦
        p.1.2 < (φ (Computability.prefixWord (fun _ ↦ p.1.1) p.2)).length :=
      ComputablePred.computable_of_manyOneReducible
        ⟨fun p ↦ (p.1.2, (φ (Computability.prefixWord (fun _ ↦ p.1.1) p.2)).length),
          (Computable.snd.comp Computable.fst).pair
            (Computable.list_length.comp
              (hφ_nat.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))),
          fun _ ↦ Iff.rfl⟩
        Primrec.nat_lt.computablePred
    have henc_fst : Computable fun p : (SFTPresentation ι × ℕ) × ℕ ↦ Encodable.encode p.1.1 :=
      Computable.encode.comp (Computable.fst.comp Computable.fst)
    have hP_comp : ComputablePred fun p : (SFTPresentation ι × ℕ) × ℕ ↦
        p.1.2 < (φ (Computability.prefixWord (fun _ ↦ Encodable.encode p.1.1) p.2)).length :=
      ComputablePred.computable_of_manyOneReducible
        ⟨fun p ↦ ((Encodable.encode p.1.1, p.1.2), p.2),
          (henc_fst.pair (Computable.snd.comp Computable.fst)).pair Computable.snd,
          fun _ ↦ Iff.rfl⟩
        hlen_nat
    have hfind : Computable fun Pk : SFTPresentation ι × ℕ ↦ Nat.find (hlen Pk) :=
      Computable.find hP_comp hlen
    let qNat : SFTPresentation ι × ℕ → ℕ := fun Pk ↦
      (φ (Computability.prefixWord (fun _ ↦ Encodable.encode Pk.1) (Nat.find (hlen Pk))))[Pk.2]'(
        Nat.find_spec (hlen Pk))
    have hφ_find : Computable fun Pk : SFTPresentation ι × ℕ ↦
        φ (Computability.prefixWord (fun _ ↦ Encodable.encode Pk.1) (Nat.find (hlen Pk))) :=
      hφ_nat.comp ((Computable.encode.comp Computable.fst).pair hfind)
    have hqNat : Computable qNat :=
      Computable.option_some_iff.mp
        ((Computable.list_getElem?.comp hφ_find Computable.snd).of_eq fun Pk ↦
          List.getElem?_eq_getElem (Nat.find_spec (hlen Pk)))
    refine ⟨fun P k ↦ Denumerable.ofNat ℚ (qNat (P, k)),
      ((Computable.ofNat ℚ).comp hqNat).to₂, fun P k ↦ ?_⟩
    obtain ⟨q, hq_eval, hq_cau⟩ := hspec P
    have hcyl := (hφ_mono.mem_evalWordMachine_iff.mp hq_eval).2 (Nat.find (hlen (P, k)))
    have hqk : q k = qNat (P, k) :=
      PiNat.mem_wordCylinder_iff.mp hcyl k (Nat.find_spec (hlen (P, k)))
    simpa [hqk] using Computability.abs_sub_ofNat_le_of_mem_cauchyRepReal hq_cau k

/-- Partial computability from presentations on `C` along `gen` is equivalent to Type-2
computability of the partial map `P ↦ ⟨C (P.toSubshift gen), fun _ ↦ I (P.toSubshift gen)⟩`
from `sftPresentationRep ι` to `cauchyRepReal`. -/
theorem isComputableRealFromPresentationsOn_iff_cauchyRepReal {G : Type*} {ι : Type} [Group G]
    [DecidableEq ι] [Primcodable ι] (gen : ι → G)
    (C : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop)
    (I : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → ℝ) :
    IsComputableRealFromPresentationsOn gen C I ↔
      Computability.IsComputableMap (sftPresentationRep ι) Computability.cauchyRepReal
        (fun P : SFTPresentation ι ↦ ⟨C (P.toSubshift gen), fun _ ↦ I (P.toSubshift gen)⟩) := by
  constructor
  · rintro ⟨approx, happrox, hbnd⟩
    let g : ℕ → ℕ →. ℕ := fun n₀ m ↦
      Part.bind (Encodable.decode₂ (SFTPresentation ι) n₀) fun P ↦
        (approx P m).map (@Encodable.encode ℚ Primcodable.toEncodable)
    have hdecPart : Partrec fun nm : ℕ × ℕ ↦
        (Encodable.decode₂ (SFTPresentation ι) nm.1 : Part (SFTPresentation ι)) :=
      Computable.ofOption (Primrec.decode₂.to_comp.comp Computable.fst)
    have happMap : Partrec₂ (fun (nm : ℕ × ℕ) (P : SFTPresentation ι) ↦
        (approx P nm.2).map (@Encodable.encode ℚ Primcodable.toEncodable)) :=
      Partrec.map (happrox.comp Computable.snd (Computable.snd.comp Computable.fst))
        (Computable.encode.comp Computable.snd).to₂
    have hg : Partrec₂ g := (Partrec.bind hdecPart happMap).to₂
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec₂.unpaired'.mpr hg)
    let step : List ℕ → ℕ → Option ℕ := fun w m ↦
      w.head?.bind fun n₀ ↦ Nat.Partrec.Code.evaln w.length c (Nat.pair n₀ (m + 1))
    have hevaln : Computable fun p : (List ℕ × ℕ) × ℕ ↦
        Nat.Partrec.Code.evaln p.1.1.length c (Nat.pair p.2 (p.1.2 + 1)) :=
      Nat.Partrec.Code.primrec_evaln.to_comp.comp
        (((Computable.list_length.comp (Computable.fst.comp Computable.fst)).pair
            (Computable.const c)).pair
          (Primrec₂.natPair.to_comp.comp Computable.snd
            (Computable.succ.comp (Computable.snd.comp Computable.fst))))
    have hstep_comp : Computable₂ step :=
      (Computable.option_bind (Primrec.list_head?.to_comp.comp Computable.fst) hevaln.to₂).to₂
    have hstep_cons : Computability.IsPrefixConsistent step :=
      Computability.isPrefixConsistent_iff.mpr fun u v huv m b hb ↦ by
        dsimp only [step] at hb ⊢
        rw [Option.bind_eq_some_iff] at hb ⊢
        rcases hb with ⟨n₀, hu_head, heval⟩
        rcases huv with ⟨t, rfl⟩
        cases u with
        | nil => simp at hu_head
        | cons a tl =>
          simp only [List.head?_cons, Option.some.injEq] at hu_head
          subst hu_head
          refine ⟨a, rfl, Nat.Partrec.Code.evaln_mono ?_ heval⟩
          simp
    refine Computability.isComputableMap_iff.mpr
      ⟨Computability.evalWordMachine (Computability.wordMachineOfStep step),
        Computability.isType2Computable_iff.mpr
          ⟨Computability.wordMachineOfStep step,
            Computability.computable_wordMachineOfStep hstep_comp,
            hstep_cons.isPrefixMonotone_wordMachineOfStep, rfl⟩,
        Computability.isRealizer_iff.mpr fun p P y hpP hy ↦ ?_⟩
    rw [mem_sftPresentationRep_iff] at hpP
    rw [Part.mem_mk_iff] at hy
    obtain ⟨hCP, rfl⟩ := hy
    have hex : ∀ m : ℕ, ∃ r : ℚ, r ∈ approx P (m + 1) ∧
        |I (P.toSubshift gen) - (r : ℝ)| ≤ (2 : ℝ) ^ (-((m : ℤ) + 1)) := fun m ↦ by
      simpa [Nat.cast_add, Nat.cast_one] using hbnd P (m + 1) hCP
    choose r hr_mem hr_err using hex
    let q : ℕ → ℕ := fun m ↦ @Encodable.encode ℚ Primcodable.toEncodable (r m)
    refine ⟨q, hstep_cons.mem_evalWordMachine_wordMachineOfStep_iff.mpr fun m ↦ ?_,
      Computability.mem_cauchyRepReal_of_abs_sub_le fun m ↦ ?_⟩
    · have hmem_c : q m ∈ c.eval (Nat.pair (Encodable.encode P) (m + 1)) := by
        rw [hc]
        simp only [Nat.unpaired, Nat.unpair_pair, g, Part.mem_bind_iff, Part.mem_coe,
          Option.mem_def, Encodable.decode₂_encode, Option.some.injEq, exists_eq_left',
          Part.mem_map_iff]
        exact ⟨r m, hr_mem m, rfl⟩
      obtain ⟨L, hL⟩ := Nat.Partrec.Code.evaln_complete.mp hmem_c
      cases L with
      | zero => simp [Nat.Partrec.Code.evaln] at hL
      | succ L =>
        refine ⟨L + 1, ?_⟩
        have hhead : (Computability.prefixWord p (L + 1)).head? = some (p 0) := by
          rw [Computability.prefixWord_def, List.ofFn_succ]
          rfl
        simpa [step, hhead, hpP] using Option.mem_def.mp hL
    · have hof : Denumerable.ofNat ℚ (q m) = r m := Denumerable.ofNat_encode (r m)
      rw [hof]
      exact hr_err m
  · intro hcomp
    obtain ⟨F, hF, hreal⟩ := Computability.isComputableMap_iff.mp hcomp
    obtain ⟨φ, hφ_comp, hφ_mono, rfl⟩ := Computability.isType2Computable_iff.mp hF
    let search : SFTPresentation ι × ℕ → ℕ → Option ℚ := fun Pk n ↦
      ((φ (Computability.prefixWord (fun _ ↦ Encodable.encode Pk.1) n))[Pk.2]?).map
        (Denumerable.ofNat ℚ)
    have hφ_nat : Computable fun Pkn : (SFTPresentation ι × ℕ) × ℕ ↦
        φ (Computability.prefixWord (fun _ ↦ Encodable.encode Pkn.1.1) Pkn.2) :=
      hφ_comp.comp (computable_prefixWord_const.comp
        ((Computable.encode.comp (Computable.fst.comp Computable.fst)).pair Computable.snd))
    have hsearch : Computable₂ search :=
      (Computable.option_map
        (Computable.list_getElem?.comp hφ_nat (Computable.snd.comp Computable.fst))
        ((Computable.ofNat ℚ).comp Computable.snd).to₂).to₂
    refine ⟨fun P k ↦ Nat.rfindOpt (search (P, k)), (Partrec.rfindOpt hsearch).to₂,
      fun P k hCP ↦ ?_⟩
    have hy : I (P.toSubshift gen) ∈
        (⟨C (P.toSubshift gen), fun _ ↦ I (P.toSubshift gen)⟩ : Part ℝ) :=
      Part.mem_mk_iff.mpr ⟨hCP, rfl⟩
    obtain ⟨q, hq_eval, hq_cau⟩ :=
      Computability.isRealizer_iff.mp hreal
        ((mem_sftPresentationRep_iff (p := fun _ ↦ Encodable.encode P)).mpr rfl) hy
    obtain ⟨n, hn⟩ := hφ_mono.mem_evalWordMachine_iff_exists_getElem?.mp hq_eval k
    have hmono : ∀ {a : ℚ} {u v : ℕ}, u ≤ v → a ∈ search (P, k) u → a ∈ search (P, k) v := by
      intro a u v huv ha
      dsimp only [search] at ha ⊢
      rw [Option.mem_def, Option.map_eq_some_iff] at ha ⊢
      rcases ha with ⟨b, hb, rfl⟩
      exact ⟨b, hφ_mono.getElem?_eq_some (Computability.prefixWord_isPrefix_iff.mpr huv) hb, rfl⟩
    have hmem_n : Denumerable.ofNat ℚ (q k) ∈ search (P, k) n := by
      simp [search, hn]
    exact ⟨Denumerable.ofNat ℚ (q k), (Nat.rfindOpt_mono hmono).mpr ⟨n, hmem_n⟩,
      Computability.abs_sub_ofNat_le_of_mem_cauchyRepReal hq_cau k⟩

/-- An invariant `I` is computable from presentations along `gen` iff the decoded sequence on
`ℕ` (defaulting to `0` on invalid codes) is `(Representation.natRep, cauchyRepReal)`-computable. -/
theorem isComputableRealFromPresentations_iff_natRep_cauchyRepReal {G : Type*} {ι : Type}
    [Group G] [DecidableEq ι] [Primcodable ι] (gen : ι → G)
    (I : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → ℝ) :
    IsComputableRealFromPresentations gen I ↔
      Computability.IsComputableMap Weihrauch.Representation.natRep Computability.cauchyRepReal
        (((fun n : ℕ ↦ match Encodable.decode₂ (SFTPresentation ι) n with
          | some P => I (P.toSubshift gen)
          | none => (0 : ℝ)) : ℕ → ℝ) : ℕ →. ℝ) := by
  rw [Computability.isComputableMap_nat_cauchyRepReal_iff]
  constructor
  · rintro ⟨approx, happrox, hbnd⟩
    let μ : ℕ → ℕ → ℚ := fun n ℓ ↦
      Option.casesOn (Encodable.decode₂ (SFTPresentation ι) n) 0 fun P ↦ approx P ℓ
    have hdec : Computable (Encodable.decode₂ (SFTPresentation ι)) := Primrec.decode₂.to_comp
    have hμ : Computable₂ μ :=
      (Computable.option_casesOn (hdec.comp Computable.fst) (Computable.const (0 : ℚ))
        (happrox.comp Computable.snd (Computable.snd.comp Computable.fst)).to₂).to₂
    refine ⟨μ, hμ, fun n ℓ ↦ ?_⟩
    cases h : Encodable.decode₂ (SFTPresentation ι) n with
    | none => simp [μ, h]
    | some P => simpa [μ, h] using hbnd P ℓ
  · rintro ⟨μ, hμ, hbnd⟩
    refine ⟨fun P ℓ ↦ μ (Encodable.encode P) ℓ,
      (hμ.comp (Computable.encode.comp Computable.fst) Computable.snd).to₂, fun P ℓ ↦ ?_⟩
    have h := hbnd (Encodable.encode P) ℓ
    simpa using h

private lemma exists_computable_dyadicIndex :
    ∃ idx : ℚ → ℕ, Computable idx ∧ ∀ ε : ℚ, 0 < ε → (2 : ℚ) ^ (-(idx ε : ℤ)) ≤ ε := by
  let pred : ℚ → ℕ → Prop := fun ε k ↦ ε ≤ 0 ∨ (2 : ℚ) ^ (-(k : ℤ)) ≤ ε
  have hex : ∀ ε : ℚ, ∃ k : ℕ, pred ε k := fun ε ↦ by
    by_cases hε : 0 < ε
    · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℚ) < 1 by norm_num)
      refine ⟨k, .inr (le_of_lt ?_)⟩
      simpa [zpow_neg, zpow_natCast, inv_pow, one_div] using hk
    · exact ⟨0, .inl (not_lt.mp hε)⟩
  have hzpow : Computable fun p : ℚ × ℕ ↦ (2 : ℚ) ^ (-(p.2 : ℤ)) :=
    Computability.computable_rat_zpow.comp (Computable.const (2 : ℚ))
      (Computability.primrec_int_neg.to_comp.comp
        (Computability.primrec_int_ofNat.to_comp.comp Computable.snd))
  have hpred : ComputablePred fun p : ℚ × ℕ ↦ pred p.1 p.2 := by
    have h₁ : ComputablePred fun p : ℚ × ℕ ↦ p.1 ≤ 0 :=
      ComputablePred.computable_of_manyOneReducible
        ⟨_, Computable.fst.pair (Computable.const (0 : ℚ)), fun _ ↦ Iff.rfl⟩
        Computability.computablePred_rat_le
    have h₂ : ComputablePred fun p : ℚ × ℕ ↦ (2 : ℚ) ^ (-(p.2 : ℤ)) ≤ p.1 :=
      ComputablePred.computable_of_manyOneReducible
        ⟨_, hzpow.pair Computable.fst, fun _ ↦ Iff.rfl⟩
        Computability.computablePred_rat_le
    obtain ⟨_, h₁⟩ := h₁
    obtain ⟨_, h₂⟩ := h₂
    exact Computable.computablePred <| (Primrec.or.to_comp.comp h₁ h₂).of_eq fun _ ↦ by
      simp [pred]
  refine ⟨fun ε ↦ Nat.find (hex ε), Computable.find hpred hex, fun ε hε ↦ ?_⟩
  exact (Nat.find_spec (hex ε)).resolve_left (not_le.mpr hε)

/-- Partial computability from presentations on a class `C` is equivalent to partial arbitrary
positive rational precision `ε : ℚ` approximations halting on `C`. -/
theorem isComputableRealFromPresentationsOn_iff_rat_precision {G : Type*} {ι : Type} [Group G]
    [DecidableEq ι] [Primcodable ι] (gen : ι → G)
    (C : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop)
    (I : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → ℝ) :
    IsComputableRealFromPresentationsOn gen C I ↔
      ∃ approx : SFTPresentation ι → ℚ →. ℚ, Partrec₂ approx ∧
        ∀ (P : SFTPresentation ι) (ε : ℚ), 0 < ε → C (P.toSubshift gen) →
          ∃ r ∈ approx P ε, |I (P.toSubshift gen) - (r : ℝ)| ≤ (ε : ℝ) := by
  constructor
  · rintro ⟨approx, happrox, hbnd⟩
    obtain ⟨idx, hidx, hidx_le⟩ := exists_computable_dyadicIndex
    refine ⟨fun P ε ↦ approx P (idx ε), happrox.comp Computable.fst (hidx.comp Computable.snd),
      fun P ε hε hCP ↦ ?_⟩
    obtain ⟨r, hr, hle⟩ := hbnd P (idx ε) hCP
    have hspecR : (2 : ℝ) ^ (-(idx ε : ℤ)) ≤ (ε : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr (hidx_le ε hε)
    exact ⟨r, hr, hle.trans hspecR⟩
  · rintro ⟨approx, happrox, hbnd⟩
    have hzpow : Computable fun k : ℕ ↦ (2 : ℚ) ^ (-(k : ℤ)) :=
      Computability.computable_rat_zpow.comp (Computable.const (2 : ℚ))
        (Computability.primrec_int_neg.to_comp.comp
          (Computability.primrec_int_ofNat.to_comp.comp Computable.id))
    refine ⟨fun P k ↦ approx P ((2 : ℚ) ^ (-(k : ℤ))),
      happrox.comp Computable.fst (hzpow.comp Computable.snd), fun P k hCP ↦ ?_⟩
    have hpos : (0 : ℚ) < (2 : ℚ) ^ (-(k : ℤ)) := zpow_pos (by positivity) _
    simpa using hbnd P ((2 : ℚ) ^ (-(k : ℤ))) hpos hCP

/-- Computability from presentations is equivalent to arbitrary positive rational precision
approximations. -/
theorem isComputableRealFromPresentations_iff_rat_precision {G : Type*} {ι : Type} [Group G]
    [DecidableEq ι] [Primcodable ι] (gen : ι → G)
    (I : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → ℝ) :
    IsComputableRealFromPresentations gen I ↔
      ∃ approx : SFTPresentation ι → ℚ → ℚ, Computable₂ approx ∧
        ∀ (P : SFTPresentation ι) (ε : ℚ), 0 < ε →
          |I (P.toSubshift gen) - (approx P ε : ℝ)| ≤ (ε : ℝ) := by
  constructor
  · rintro ⟨approx, happrox, hbnd⟩
    obtain ⟨idx, hidx, hidx_le⟩ := exists_computable_dyadicIndex
    refine ⟨fun P ε ↦ approx P (idx ε),
      (happrox.comp Computable.fst (hidx.comp Computable.snd)).to₂, fun P ε hε ↦ ?_⟩
    have hspecR : (2 : ℝ) ^ (-(idx ε : ℤ)) ≤ (ε : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr (hidx_le ε hε)
    exact (hbnd P (idx ε)).trans hspecR
  · rintro ⟨approx, happrox, hbnd⟩
    have hzpow : Computable fun k : ℕ ↦ (2 : ℚ) ^ (-(k : ℤ)) :=
      Computability.computable_rat_zpow.comp (Computable.const (2 : ℚ))
        (Computability.primrec_int_neg.to_comp.comp
          (Computability.primrec_int_ofNat.to_comp.comp Computable.id))
    refine ⟨fun P k ↦ approx P ((2 : ℚ) ^ (-(k : ℤ))),
      (happrox.comp Computable.fst (hzpow.comp Computable.snd)).to₂, fun P k ↦ ?_⟩
    have hpos : (0 : ℚ) < (2 : ℚ) ^ (-(k : ℤ)) := zpow_pos (by positivity) _
    simpa using hbnd P ((2 : ℚ) ^ (-(k : ℤ))) hpos

section GeneratingSetInvariance

private lemma listLookup_eq_some_of_keyConsistent {α β : Type} [DecidableEq α]
    {l : List (α × β)} (hcons : ∀ x ∈ l, ∀ y ∈ l, x.1 = y.1 → x.2 = y.2)
    {k : α} {v : β} (hmem : (k, v) ∈ l) : l.lookup k = some v := by
  induction l with
  | nil => simp at hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp [List.lookup]
    · by_cases hk : k = hd.1
      · have heq : v = hd.2 := hcons (k, v) (List.mem_cons_of_mem _ htl) hd
          List.mem_cons_self hk
        simp [List.lookup, hk, heq]
      · have hbeq : (k == hd.1) = false := beq_false_of_ne hk
        rw [List.lookup, hbeq]
        exact ih (fun x hx y hy hxy ↦
          hcons x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy) htl

private lemma ofList_config_of_keyConsistent {ι : Type} [DecidableEq ι]
    {l : List (FreeMonoid ι × ℕ)} (hcons : ∀ x ∈ l, ∀ y ∈ l, x.1 = y.1 → x.2 = y.2)
    {w : FreeMonoid ι} {a : ℕ} (hmem : (w, a) ∈ l) :
    (PatternPresentation.ofList l).config w = a := by
  rw [PatternPresentation.ofList_config, listLookup_eq_some_of_keyConsistent hcons hmem,
    Option.getD_some]

private noncomputable def liftWordOf {G : Type*} {ι₁ ι₂ : Type} [Group G]
    (gen₁ : ι₁ → G) (gen₂ : ι₂ → G)
    (hgen₂ : Group.IsSymmetricGeneratingSet (Set.range gen₂)) :
    FreeMonoid ι₁ →* FreeMonoid ι₂ :=
  FreeMonoid.lift fun i : ι₁ ↦ (evalWord_surjective hgen₂ (gen₁ i)).choose

private lemma evalWord_liftWordOf {G : Type*} {ι₁ ι₂ : Type} [Group G]
    (gen₁ : ι₁ → G) (gen₂ : ι₂ → G)
    (hgen₂ : Group.IsSymmetricGeneratingSet (Set.range gen₂)) (w : FreeMonoid ι₁) :
    evalWord gen₂ (liftWordOf gen₁ gen₂ hgen₂ w) = evalWord gen₁ w := by
  induction w using FreeMonoid.inductionOn with
  | one => simp
  | of i =>
    dsimp only [liftWordOf]
    rw [FreeMonoid.lift_eval_of, evalWord_of]
    exact (evalWord_surjective hgen₂ (gen₁ i)).choose_spec
  | mul u v ih₁ ih₂ => simp [map_mul, ih₁, ih₂]

private lemma primrec_of_finite {α β : Type} [Finite α] [Primcodable α]
    [Primcodable β] [Inhabited β] (f : α → β) : Primrec f := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let tbl : List (α × β) := (Finset.univ : Finset α).toList.map fun a ↦ (a, f a)
  have hcomp : Primrec fun a : α ↦ (tbl.lookup a).getD default :=
    Primrec.option_getD.comp (Primrec.listLookup.comp Primrec.id (Primrec.const tbl))
      (Primrec.const default)
  refine hcomp.of_eq fun a ↦ ?_
  have hcons : ∀ x ∈ tbl, ∀ y ∈ tbl, x.1 = y.1 → x.2 = y.2 := by
    rintro x hx y hy hxy
    rcases List.mem_map.mp hx with ⟨a₁, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨a₂, _, rfl⟩
    exact congrArg f hxy
  have hmem : (a, f a) ∈ tbl :=
    List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_univ a), rfl⟩
  rw [listLookup_eq_some_of_keyConsistent hcons hmem, Option.getD_some]

private lemma primrec_liftWordOf {G : Type*} {ι₁ ι₂ : Type} [Group G]
    [Finite ι₁] [Primcodable ι₁] [Primcodable ι₂] (gen₁ : ι₁ → G) (gen₂ : ι₂ → G)
    (hgen₂ : Group.IsSymmetricGeneratingSet (Set.range gen₂)) :
    Primrec (liftWordOf gen₁ gen₂ hgen₂) := by
  let wordOf (i : ι₁) : FreeMonoid ι₂ := (evalWord_surjective hgen₂ (gen₁ i)).choose
  have hwo : Primrec wordOf := primrec_of_finite wordOf
  have hflat : Primrec fun w : FreeMonoid ι₁ ↦
      FreeMonoid.ofList (w.toList.flatMap fun i ↦ (wordOf i).toList) :=
    FreeMonoid.primrec_ofList.comp
      (Primrec.list_flatMap FreeMonoid.primrec_toList
        ((FreeMonoid.primrec_toList.comp hwo).comp Primrec.snd).to₂)
  refine hflat.of_eq fun w ↦ ?_
  rcases w with ⟨l⟩
  induction l with
  | nil => rfl
  | cons i tl ih =>
    have hsplit : (⟨i :: tl⟩ : FreeMonoid ι₁) = FreeMonoid.of i * ⟨tl⟩ := rfl
    conv_rhs => rw [hsplit, map_mul]
    dsimp only [liftWordOf] at ih ⊢
    rw [FreeMonoid.lift_eval_of, ← ih]
    rfl

private def translatePattern {ι₁ ι₂ : Type} [DecidableEq ι₁] [Primcodable ι₁] [DecidableEq ι₂]
    (f : FreeMonoid ι₁ → FreeMonoid ι₂) (p : PatternPresentation ι₁) :
    Option (PatternPresentation ι₂) :=
  if p.toList.all fun x ↦ p.toList.all fun y ↦ decide (f x.1 = f y.1 → x.2 = y.2) then
    some (PatternPresentation.ofList (p.toList.map fun x ↦ (f x.1, x.2)))
  else none

private noncomputable def translatePres {G : Type*} {ι₁ ι₂ : Type} [Group G]
    [DecidableEq ι₁] [Primcodable ι₁] [DecidableEq ι₂] [Primcodable ι₂]
    (gen₁ : ι₁ → G) (gen₂ : ι₂ → G)
    (hgen₂ : Group.IsSymmetricGeneratingSet (Set.range gen₂)) (P : SFTPresentation ι₁) :
    SFTPresentation ι₂ :=
  SFTPresentation.ofLists P.alphabetList
    (P.forbiddenList.filterMap (translatePattern (liftWordOf gen₁ gen₂ hgen₂)))

private lemma primrec_translatePres {G : Type*} {ι₁ ι₂ : Type} [Group G]
    [Finite ι₁] [DecidableEq ι₁] [Primcodable ι₁] [DecidableEq ι₂] [Primcodable ι₂]
    (gen₁ : ι₁ → G) (gen₂ : ι₂ → G)
    (hgen₂ : Group.IsSymmetricGeneratingSet (Set.range gen₂)) :
    Primrec (translatePres gen₁ gen₂ hgen₂) := by
  let f := liftWordOf gen₁ gen₂ hgen₂
  have hf : Primrec f := primrec_liftWordOf gen₁ gen₂ hgen₂
  have heq : PrimrecRel (fun (y : FreeMonoid ι₁ × ℕ)
      (p : PatternPresentation ι₁ × (FreeMonoid ι₁ × ℕ)) ↦ f p.2.1 = f y.1 → p.2.2 = y.2) := by
    have h1 : PrimrecPred (fun q : (FreeMonoid ι₁ × ℕ) ×
        (PatternPresentation ι₁ × (FreeMonoid ι₁ × ℕ)) ↦ f q.2.2.1 = f q.1.1) :=
      Primrec.eq.comp (hf.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (hf.comp (Primrec.fst.comp Primrec.fst))
    have h2 : PrimrecPred (fun q : (FreeMonoid ι₁ × ℕ) ×
        (PatternPresentation ι₁ × (FreeMonoid ι₁ × ℕ)) ↦ q.2.2.2 = q.1.2) :=
      Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp Primrec.fst)
    exact (h1.not.or h2).of_eq fun _ ↦ imp_iff_not_or.symm
  have hall1 : PrimrecRel (fun (x : FreeMonoid ι₁ × ℕ) (p : PatternPresentation ι₁) ↦
      ∀ y ∈ p.toList, f x.1 = f y.1 → x.2 = y.2) :=
    (PrimrecRel.forall_mem_list heq).comp (PatternPresentation.primrec_toList.comp Primrec.snd)
      (Primrec.pair Primrec.snd Primrec.fst)
  have hcons : PrimrecPred fun p : PatternPresentation ι₁ ↦
      ∀ x ∈ p.toList, ∀ y ∈ p.toList, f x.1 = f y.1 → x.2 = y.2 :=
    (PrimrecRel.forall_mem_list hall1).comp PatternPresentation.primrec_toList Primrec.id
  have hmap : Primrec fun p : PatternPresentation ι₁ ↦
      PatternPresentation.ofList (p.toList.map fun x ↦ (f x.1, x.2)) :=
    PatternPresentation.primrec_ofList.comp
      (Primrec.list_map PatternPresentation.primrec_toList
        (Primrec.pair (hf.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp Primrec.snd)).to₂)
  have hpat : Primrec (translatePattern f) := by
    refine (Primrec.ite hcons (Primrec.option_some.comp hmap) (Primrec.const none)).of_eq
      fun p ↦ ?_
    dsimp only [translatePattern]
    simp only [List.all_eq_true, decide_eq_true_eq]
  exact SFTPresentation.primrec_ofLists.comp SFTPresentation.primrec_alphabetList
    (Primrec.listFilterMap SFTPresentation.primrec_forbiddenList (hpat.comp Primrec.snd).to₂)

private lemma translatePres_toNatSet_eq {G : Type*} {ι₁ ι₂ : Type} [Group G]
    [DecidableEq ι₁] [Primcodable ι₁] [DecidableEq ι₂] [Primcodable ι₂]
    (gen₁ : ι₁ → G) (gen₂ : ι₂ → G)
    (hgen₂ : Group.IsSymmetricGeneratingSet (Set.range gen₂)) (P : SFTPresentation ι₁) :
    (translatePres gen₁ gen₂ hgen₂ P).toNatSet gen₂ = P.toNatSet gen₁ := by
  let f := liftWordOf gen₁ gen₂ hgen₂
  have halph : (translatePres gen₁ gen₂ hgen₂ P).alphabet = P.alphabet := by
    ext a; simp [translatePres, SFTPresentation.mem_alphabetList_iff]
  have hmap_cons : ∀ p : PatternPresentation ι₁,
      (∀ x ∈ p.toList, ∀ y ∈ p.toList, f x.1 = f y.1 → x.2 = y.2) →
      ∀ x ∈ p.toList.map fun u ↦ (f u.1, u.2),
      ∀ y ∈ p.toList.map fun u ↦ (f u.1, u.2), x.1 = y.1 → x.2 = y.2 := by
    rintro p hc _ hx _ hy hxy
    rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
    exact hc a ha b hb hxy
  ext x
  simp only [SFTPresentation.mem_toNatSet_iff, halph]
  refine and_congr Iff.rfl ⟨fun h p hp g hoc ↦ ?_, fun h q hq g hoc ↦ ?_⟩
  · by_cases hcons : ∀ a ∈ p.toList, ∀ b ∈ p.toList, f a.1 = f b.1 → a.2 = b.2
    · let q : PatternPresentation ι₂ :=
        PatternPresentation.ofList (p.toList.map fun xy ↦ (f xy.1, xy.2))
      have htrans : translatePattern f p = some q := by
        dsimp only [translatePattern]
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd (List.all_eq_true.mpr fun a ha ↦
          List.all_eq_true.mpr fun b hb ↦ decide_eq_true (hcons a ha b hb)) hn]
      have hqcons := hmap_cons p hcons
      have hqmem : q ∈ (translatePres gen₁ gen₂ hgen₂ P).forbidden := by
        rw [translatePres, SFTPresentation.mem_ofLists_forbidden_iff]
        refine ⟨List.mem_filterMap.mpr ⟨p, SFTPresentation.mem_forbiddenList_iff.mpr hp, htrans⟩,
          fun xy hxy ↦ ?_⟩
        rw [PatternPresentation.mem_toList_iff] at hxy
        simp only [q, PatternPresentation.ofList_support, List.mem_toFinset, List.mem_map] at hxy
        rcases hxy.1 with ⟨_, ⟨⟨w, a⟩, hwa, rfl⟩, hxy1⟩
        dsimp only at hxy1; rw [← hxy1] at hxy
        rw [ofList_config_of_keyConsistent hqcons
          (List.mem_map.mpr ⟨(w, a), hwa, rfl⟩)] at hxy
        rw [PatternPresentation.mem_toList_iff] at hwa
        rw [hxy.2, hwa.2]
        exact SFTPresentation.mem_alphabetList_iff.mpr
          (P.pattern_mem_alphabet p hp w hwa.1)
      refine h q hqmem g (PatternPresentation.occursIn_iff.mpr fun w₂ hw₂ ↦ ?_)
      simp only [q, PatternPresentation.ofList_support, List.mem_toFinset, List.mem_map] at hw₂
      rcases hw₂ with ⟨_, ⟨⟨w₁, a⟩, hwa, rfl⟩, rfl⟩
      rw [ofList_config_of_keyConsistent hqcons (List.mem_map.mpr ⟨(w₁, a), hwa, rfl⟩)]
      rw [PatternPresentation.mem_toList_iff] at hwa
      dsimp only at hwa ⊢
      rw [hwa.2, evalWord_liftWordOf gen₁ gen₂ hgen₂ w₁]
      exact PatternPresentation.occursIn_iff.mp hoc w₁ hwa.1
    · push Not at hcons
      rcases hcons with ⟨u₁, hu₁, u₂, hu₂, hfeq, hne⟩
      rw [PatternPresentation.mem_toList_iff] at hu₁ hu₂
      have hev : evalWord gen₁ u₁.1 = evalWord gen₁ u₂.1 := by
        rw [← evalWord_liftWordOf gen₁ gen₂ hgen₂ u₁.1,
          ← evalWord_liftWordOf gen₁ gen₂ hgen₂ u₂.1, hfeq]
      rw [PatternPresentation.occursIn_iff] at hoc
      exact hne (hu₁.2.trans ((hoc u₁.1 hu₁.1).symm.trans (by
        rw [hev, hoc u₂.1 hu₂.1, ← hu₂.2])))
  · rw [translatePres, SFTPresentation.mem_ofLists_forbidden_iff, List.mem_filterMap] at hq
    rcases hq with ⟨⟨p, hp, htrans⟩, _⟩
    rw [SFTPresentation.mem_forbiddenList_iff] at hp
    dsimp only [translatePattern] at htrans
    simp only [List.all_eq_true, decide_eq_true_eq] at htrans
    split_ifs at htrans with hcons
    have hqeq : q = PatternPresentation.ofList (p.toList.map fun xy ↦ (f xy.1, xy.2)) :=
      (Option.some.inj htrans).symm
    subst hqeq
    have hqcons := hmap_cons p hcons
    refine h p hp g (PatternPresentation.occursIn_iff.mpr fun w₁ hw₁ ↦ ?_)
    have hwa : (w₁, p.config w₁) ∈ p.toList := PatternPresentation.mem_toList_iff.mpr ⟨hw₁, rfl⟩
    have hw₂ : f w₁ ∈
        (PatternPresentation.ofList (p.toList.map fun xy ↦ (f xy.1, xy.2))).support := by
      rw [PatternPresentation.ofList_support, List.mem_toFinset, List.mem_map]
      exact ⟨(f w₁, p.config w₁), List.mem_map.mpr ⟨(w₁, p.config w₁), hwa, rfl⟩, rfl⟩
    have hoc2 := PatternPresentation.occursIn_iff.mp hoc (f w₁) hw₂
    rw [ofList_config_of_keyConsistent hqcons
      (List.mem_map.mpr ⟨(w₁, p.config w₁), hwa, rfl⟩)] at hoc2
    rwa [evalWord_liftWordOf gen₁ gen₂ hgen₂ w₁] at hoc2

private noncomputable def translatePresEquiv {G : Type*} {ι₁ ι₂ : Type} [Group G]
    [DecidableEq ι₁] [Primcodable ι₁] [DecidableEq ι₂] [Primcodable ι₂]
    (gen₁ : ι₁ → G) (gen₂ : ι₂ → G)
    (hgen₂ : Group.IsSymmetricGeneratingSet (Set.range gen₂)) (P : SFTPresentation ι₁) :
    MulSubshiftEquiv (P.toSubshift gen₁) ((translatePres gen₁ gen₂ hgen₂ P).toSubshift gen₂) := by
  have halph : (translatePres gen₁ gen₂ hgen₂ P).alphabet = P.alphabet := by
    ext a; simp [translatePres, SFTPresentation.mem_alphabetList_iff]
  have hnat := translatePres_toNatSet_eq gen₁ gen₂ hgen₂ P
  let mapA : Alphabet P.alphabet → Alphabet (translatePres gen₁ gen₂ hgen₂ P).alphabet :=
    fun a ↦ ⟨a.val, by rw [halph]; exact a.mem⟩
  let invA : Alphabet (translatePres gen₁ gen₂ hgen₂ P).alphabet → Alphabet P.alphabet :=
    fun a ↦ ⟨a.val, by rw [← halph]; exact a.mem⟩
  have hmem : ∀ x : G → Alphabet P.alphabet,
      x ∈ P.toSubshift gen₁ ↔
        (fun g ↦ mapA (x g)) ∈ (translatePres gen₁ gen₂ hgen₂ P).toSubshift gen₂ := fun x ↦ by
    constructor
    · intro hx
      have hxnat : (fun g ↦ (x g).val) ∈ P.toNatSet gen₁ :=
        SFTPresentation.mem_toNatSet_iff.mpr
          ⟨fun g ↦ (x g).mem, SFTPresentation.mem_toSubshift_iff.mp hx⟩
      rw [← hnat] at hxnat
      exact SFTPresentation.mem_toSubshift_iff.mpr
        (SFTPresentation.mem_toNatSet_iff.mp hxnat).2
    · intro hx
      have hxnat : (fun g ↦ (mapA (x g)).val) ∈
          (translatePres gen₁ gen₂ hgen₂ P).toNatSet gen₂ :=
        SFTPresentation.mem_toNatSet_iff.mpr
          ⟨fun g ↦ (mapA (x g)).mem, SFTPresentation.mem_toSubshift_iff.mp hx⟩
      rw [hnat] at hxnat
      exact SFTPresentation.mem_toSubshift_iff.mpr
        (SFTPresentation.mem_toNatSet_iff.mp hxnat).2
  let eqv : P.toSubshift gen₁ ≃ (translatePres gen₁ gen₂ hgen₂ P).toSubshift gen₂ :=
    { toFun := fun x ↦ ⟨fun g ↦ mapA (x.1 g), (hmem x.1).mp x.2⟩
      invFun := fun y ↦ ⟨fun g ↦ invA (y.1 g), (hmem (fun g ↦ invA (y.1 g))).mpr (by
        have hcomp : (fun g ↦ mapA (invA (y.1 g))) = y.1 := funext fun g ↦ Alphabet.ext rfl
        rw [hcomp]; exact y.2)⟩
      left_inv := fun x ↦ Subtype.ext (funext fun g ↦ Alphabet.ext rfl)
      right_inv := fun y ↦ Subtype.ext (funext fun g ↦ Alphabet.ext rfl) }
  have hcont1 : Continuous eqv :=
    ((continuous_pi fun g ↦ (continuous_of_discreteTopology (f := mapA)).comp
      ((continuous_apply g).comp continuous_subtype_val)).subtype_mk _)
  have hcont2 : Continuous eqv.symm :=
    ((continuous_pi fun g ↦ (continuous_of_discreteTopology (f := invA)).comp
      ((continuous_apply g).comp continuous_subtype_val)).subtype_mk _)
  exact MulSubshiftEquiv.ofEquiv eqv hcont1 hcont2 fun _ _ ↦ rfl

/-- Computability from presentations on a dynamical class `C` for a dynamical invariant `I` on
`C` is independent of the choice of finite symmetric generating map. -/
theorem isComputableRealFromPresentationsOn_iff_of_isDynamicalInvariant {G : Type*} [Group G]
    {ι₁ ι₂ : Type} [Finite ι₁] [DecidableEq ι₁] [Primcodable ι₁]
    [Finite ι₂] [DecidableEq ι₂] [Primcodable ι₂]
    (gen₁ : ι₁ → G) (hgen₁ : Group.IsSymmetricGeneratingSet (Set.range gen₁))
    (gen₂ : ι₂ → G) (hgen₂ : Group.IsSymmetricGeneratingSet (Set.range gen₂))
    {C : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop}
    (hC : IsDynamicalProperty G C)
    {I : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → ℝ}
    (hI : IsDynamicalInvariantOn G ℝ C I) :
    IsComputableRealFromPresentationsOn gen₁ C I ↔
      IsComputableRealFromPresentationsOn gen₂ C I := by
  have himp : ∀ {ιa ιb : Type} [Finite ιa] [DecidableEq ιa] [Primcodable ιa]
      [DecidableEq ιb] [Primcodable ιb] (ga : ιa → G) (gb : ιb → G),
      Group.IsSymmetricGeneratingSet (Set.range gb) →
      IsComputableRealFromPresentationsOn gb C I →
      IsComputableRealFromPresentationsOn ga C I := by
    rintro ιa ιb _ _ _ _ _ ga gb hgb ⟨approx, happrox, hbnd⟩
    have htr : Computable (translatePres ga gb hgb) := (primrec_translatePres ga gb hgb).to_comp
    refine ⟨fun P k ↦ approx (translatePres ga gb hgb P) k,
      happrox.comp (htr.comp Computable.fst) Computable.snd, fun P k hCP ↦ ?_⟩
    have e := translatePresEquiv ga gb hgb P
    have hC' : C ((translatePres ga gb hgb P).toSubshift gb) := (hC.iff_of_equiv e).mp hCP
    rw [hI hCP hC' e]
    exact hbnd (translatePres ga gb hgb P) k hC'
  exact ⟨fun h ↦ himp gen₂ gen₁ hgen₁ h, fun h ↦ himp gen₁ gen₂ hgen₂ h⟩

/-- Computability from presentations of a dynamical invariant `I` is independent of the choice of
finite symmetric generating map. -/
theorem isComputableRealFromPresentations_iff_of_isDynamicalInvariant {G : Type*} [Group G]
    {ι₁ ι₂ : Type} [Finite ι₁] [DecidableEq ι₁] [Primcodable ι₁]
    [Finite ι₂] [DecidableEq ι₂] [Primcodable ι₂]
    (gen₁ : ι₁ → G) (hgen₁ : Group.IsSymmetricGeneratingSet (Set.range gen₁))
    (gen₂ : ι₂ → G) (hgen₂ : Group.IsSymmetricGeneratingSet (Set.range gen₂))
    {I : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → ℝ}
    (hI : IsDynamicalInvariant G ℝ I) :
    IsComputableRealFromPresentations gen₁ I ↔ IsComputableRealFromPresentations gen₂ I := by
  rw [isComputableRealFromPresentations_iff_on_univ, isComputableRealFromPresentations_iff_on_univ]
  exact isComputableRealFromPresentationsOn_iff_of_isDynamicalInvariant gen₁ hgen₁ gen₂ hgen₂
    ((isDynamicalProperty_def G (fun {_} _ _ ↦ True)).mpr fun _ h ↦ h)
    (hI.on (fun {_} _ _ ↦ True))

end GeneratingSetInvariance

end InvariantsAndComputability

/-! ### 2. Constancy of monotone computable real-valued invariants -/

section MonotoneRealInvariants

private lemma mulSubshift_prod_bot {A B G : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [Monoid G] (X : MulSubshift A G) :
    X.prod (⊥ : MulSubshift B G) = ⊥ :=
  MulSubshift.ext fun _ ↦
    ⟨fun hz ↦ False.elim ((MulSubshift.mem_prod_iff.mp hz).2), fun hz ↦ False.elim hz⟩

private lemma not_lt_of_isComputableRealFromPresentationsOn {G : Type*} {ι : Type} [Group G]
    [Finite ι] [DecidableEq ι] [Primcodable ι] (gen : ι → G)
    (hgen : Group.IsSymmetricGeneratingSet (Set.range gen))
    (hG : HasUndecidableDominoProblem G)
    {C : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop}
    (hC : IsDynamicalProperty G C)
    (hCprod : ∀ {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
      [TopologicalSpace B] [DiscreteTopology B] [Finite B]
      {X : MulSubshift A G} {Y : MulSubshift B G},
      IsSFT X → IsSFT Y → C X → (Y : Set (G → B)).Nonempty → C (X.prod Y))
    (hCsum : ∀ {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
      [TopologicalSpace B] [DiscreteTopology B] [Finite B]
      {X : MulSubshift A G} {Y : MulSubshift B G},
      IsSFT X → IsSFT Y → C X → C Y → C (X.sum Y))
    {I : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → ℝ}
    (hI : IsDynamicalInvariantOn G ℝ C I)
    (hcomp : IsComputableRealFromPresentationsOn gen C I)
    (hsum : ∀ {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
      [TopologicalSpace B] [DiscreteTopology B] [Finite B]
      {X : MulSubshift A G} {Y : MulSubshift B G},
      IsSFT X → IsSFT Y → C X → C Y → I X ≤ I (X.sum Y) ∧ I Y ≤ I (X.sum Y))
    (hprod : ∀ {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
      [TopologicalSpace B] [DiscreteTopology B] [Finite B]
      {X : MulSubshift A G} {Y : MulSubshift B G},
      IsSFT X → IsSFT Y → C X → (Y : Set (G → B)).Nonempty → I X ≤ I (X.prod Y))
    {A₀ B₀ : Type} [TopologicalSpace A₀] [DiscreteTopology A₀] [Finite A₀]
    [TopologicalSpace B₀] [DiscreteTopology B₀] [Finite B₀]
    {X₀ : MulSubshift A₀ G} {Y₀ : MulSubshift B₀ G}
    (hX₀ : IsSFT X₀) (hY₀ : IsSFT Y₀) (hCX₀ : C X₀) (hCY₀ : C Y₀) :
    ¬ I X₀ < I Y₀ := by
  intro hlt
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hlt
  have hgap : 0 < min ((q : ℝ) - I X₀) (I Y₀ - (q : ℝ)) :=
    lt_min (sub_pos.mpr hq₁) (sub_pos.mpr hq₂)
  have htend : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ))) Filter.atTop (𝓝 0) := by
    simpa only [zpow_neg, zpow_natCast, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)
  obtain ⟨k₀, hk₀⟩ := (htend.eventually (gt_mem_nhds hgap)).exists
  obtain ⟨approx, happrox, hbnd⟩ := hcomp
  obtain ⟨P_X0, ⟨e_X0⟩⟩ := exists_sftPresentation_equiv (ι := ι) hgen hX₀
  obtain ⟨P_Y0, ⟨e_Y0⟩⟩ := exists_sftPresentation_equiv (ι := ι) hgen hY₀
  let f : SFTPresentation ι → SFTPresentation ι :=
    fun P ↦ P_X0.sumPresentation (P_Y0.prodPresentation P)
  have hf_comp : Computable f :=
    (SFTPresentation.primrec₂_sumPresentation.comp (Primrec.const P_X0)
      (SFTPresentation.primrec₂_prodPresentation.comp (Primrec.const P_Y0) Primrec.id)).to_comp
  let e_main_of (P : SFTPresentation ι) :
      MulSubshiftEquiv ((f P).toSubshift gen) (X₀.sum (Y₀.prod (P.toSubshift gen))) :=
    (SFTPresentation.toSubshift_sumPresentation_equiv hgen.closure_eq_top P_X0
      (P_Y0.prodPresentation P)).trans
      (mulSubshiftEquivSumCongr e_X0.symm
        ((SFTPresentation.toSubshift_prodPresentation_equiv gen P_Y0 P).trans
          (mulSubshiftEquivProdCongr e_Y0.symm (MulSubshiftEquiv.refl _))))
  have hCf_all : ∀ P : SFTPresentation ι, C ((f P).toSubshift gen) := fun P ↦ by
    by_cases hdp : dominoProblem gen P
    · rw [dominoProblem_iff] at hdp
      have hbot : Y₀.prod (P.toSubshift gen) = ⊥ := by
        rw [hdp]
        exact mulSubshift_prod_bot Y₀
      have e_bot : MulSubshiftEquiv ((f P).toSubshift gen) X₀ := by
        refine (e_main_of P).trans ?_
        rw [hbot]
        exact MulSubshift.sumBotEquiv X₀
      exact (hC.iff_of_equiv e_bot).mpr hCX₀
    · rw [dominoProblem_def, ← Set.not_nonempty_iff_eq_empty, not_not] at hdp
      have hPne : ((P.toSubshift gen : MulSubshift (Alphabet P.alphabet) G) :
          Set (G → Alphabet P.alphabet)).Nonempty := hdp
      have hPsft : IsSFT (P.toSubshift gen) := SFTPresentation.toSubshift_isSFT gen P
      exact (hC.iff_of_equiv (e_main_of P)).mpr
        (hCsum hX₀ (hY₀.prod hPsft) hCX₀ (hCprod hY₀ hPsft hCY₀ hPne))
  have hdom : ∀ P : SFTPresentation ι, (approx (f P) k₀).Dom := fun P ↦ by
    obtain ⟨r, hr, _⟩ := hbnd (f P) k₀ (hCf_all P)
    exact Part.dom_iff_mem.mpr ⟨r, hr⟩
  let g : SFTPresentation ι → ℚ := fun P ↦ (approx (f P) k₀).get (hdom P)
  have hg_comp : Computable g :=
    Partrec.of_eq_tot (happrox.comp hf_comp (Computable.const k₀)) fun P ↦ Part.get_mem (hdom P)
  have hdecPred : ComputablePred fun P : SFTPresentation ι ↦ g P < q :=
    ComputablePred.computable_of_manyOneReducible
      ⟨fun P ↦ (g P, q), hg_comp.pair (Computable.const q), fun _ ↦ Iff.rfl⟩
      Computability.computablePred_rat_lt
  have hdp_eq : ∀ P : SFTPresentation ι, dominoProblem gen P ↔ g P < q := fun P ↦ by
    have e_main := e_main_of P
    have herr_g : ∀ hCf : C ((f P).toSubshift gen),
        |I ((f P).toSubshift gen) - (g P : ℝ)| ≤ (2 : ℝ) ^ (-(k₀ : ℤ)) := fun hCf ↦ by
      obtain ⟨r, hr, herr_r⟩ := hbnd (f P) k₀ hCf
      dsimp only [g]
      rwa [Part.mem_unique (Part.get_mem (hdom P)) hr]
    constructor
    · intro hdp
      rw [dominoProblem_iff] at hdp
      have hbot : Y₀.prod (P.toSubshift gen) = ⊥ := by
        rw [hdp]
        exact mulSubshift_prod_bot Y₀
      have e_bot : MulSubshiftEquiv ((f P).toSubshift gen) X₀ := by
        refine e_main.trans ?_
        rw [hbot]
        exact MulSubshift.sumBotEquiv X₀
      have hCf : C ((f P).toSubshift gen) := (hC.iff_of_equiv e_bot).mpr hCX₀
      have hIf : I ((f P).toSubshift gen) = I X₀ := hI hCf hCX₀ e_bot
      have herr := abs_le.mp (herr_g hCf)
      have hmin : (2 : ℝ) ^ (-(k₀ : ℤ)) < (q : ℝ) - I X₀ := lt_of_lt_of_le hk₀ (min_le_left _ _)
      exact_mod_cast (show (g P : ℝ) < (q : ℝ) by linarith)
    · intro haplt
      by_contra hne
      rw [dominoProblem_def, ← Set.not_nonempty_iff_eq_empty, not_not] at hne
      have hPne : ((P.toSubshift gen : MulSubshift (Alphabet P.alphabet) G) :
          Set (G → Alphabet P.alphabet)).Nonempty := hne
      have hPsft : IsSFT (P.toSubshift gen) := SFTPresentation.toSubshift_isSFT gen P
      have hCY0P : C (Y₀.prod (P.toSubshift gen)) := hCprod hY₀ hPsft hCY₀ hPne
      have hY0Psft : IsSFT (Y₀.prod (P.toSubshift gen)) := hY₀.prod hPsft
      have hCZ : C (X₀.sum (Y₀.prod (P.toSubshift gen))) :=
        hCsum hX₀ hY0Psft hCX₀ hCY0P
      have hCf : C ((f P).toSubshift gen) := (hC.iff_of_equiv e_main).mpr hCZ
      have hIf : I ((f P).toSubshift gen) = I (X₀.sum (Y₀.prod (P.toSubshift gen))) :=
        hI hCf hCZ e_main
      have hle_prod : I Y₀ ≤ I (Y₀.prod (P.toSubshift gen)) := hprod hY₀ hPsft hCY₀ hPne
      have hle_sum : I (Y₀.prod (P.toSubshift gen)) ≤ I (X₀.sum (Y₀.prod (P.toSubshift gen))) :=
        (hsum hX₀ hY0Psft hCX₀ hCY0P).2
      have herr := abs_le.mp (herr_g hCf)
      have hmin : (2 : ℝ) ^ (-(k₀ : ℤ)) < I Y₀ - (q : ℝ) := lt_of_lt_of_le hk₀ (min_le_right _ _)
      have hqlt : (q : ℝ) < (g P : ℝ) := by linarith
      have hqlt' : q < g P := by exact_mod_cast hqlt
      exact (lt_asymm haplt hqlt').elim
  have hdp : ComputablePred (dominoProblem gen) := hdecPred.of_eq fun P ↦ (hdp_eq P).symm
  have _ := hG.fg
  exact hasUndecidableDominoProblem_iff.mp hG gen hgen hdp

/-- Remark (`computability-of-invariants-within-a-class`): if `G` has undecidable domino problem
and `C` is a conjugacy-invariant class of `G`-SFTs closed under products with nonempty SFTs and
disjoint unions, then every computable real-valued dynamical invariant on `C` that is nondecreasing
under disjoint unions and products with nonempty SFTs is constant on SFTs in `C`. -/
theorem eq_of_isComputableRealFromPresentationsOn {G : Type*} {ι : Type} [Group G] [Finite ι]
    [DecidableEq ι] [Primcodable ι] (gen : ι → G)
    (hgen : Group.IsSymmetricGeneratingSet (Set.range gen))
    (hG : HasUndecidableDominoProblem G)
    {C : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop}
    (hC : IsDynamicalProperty G C)
    (hCprod : ∀ {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
      [TopologicalSpace B] [DiscreteTopology B] [Finite B]
      {X : MulSubshift A G} {Y : MulSubshift B G},
      IsSFT X → IsSFT Y → C X → (Y : Set (G → B)).Nonempty → C (X.prod Y))
    (hCsum : ∀ {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
      [TopologicalSpace B] [DiscreteTopology B] [Finite B]
      {X : MulSubshift A G} {Y : MulSubshift B G},
      IsSFT X → IsSFT Y → C X → C Y → C (X.sum Y))
    {I : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → ℝ}
    (hI : IsDynamicalInvariantOn G ℝ C I)
    (hcomp : IsComputableRealFromPresentationsOn gen C I)
    (hsum : ∀ {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
      [TopologicalSpace B] [DiscreteTopology B] [Finite B]
      {X : MulSubshift A G} {Y : MulSubshift B G},
      IsSFT X → IsSFT Y → C X → C Y → I X ≤ I (X.sum Y) ∧ I Y ≤ I (X.sum Y))
    (hprod : ∀ {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
      [TopologicalSpace B] [DiscreteTopology B] [Finite B]
      {X : MulSubshift A G} {Y : MulSubshift B G},
      IsSFT X → IsSFT Y → C X → (Y : Set (G → B)).Nonempty → I X ≤ I (X.prod Y))
    {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {X : MulSubshift A G} {Y : MulSubshift B G}
    (hX : IsSFT X) (hY : IsSFT Y) (hCX : C X) (hCY : C Y) :
    I X = I Y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_lt_of_isComputableRealFromPresentationsOn gen hgen hG hC hCprod hCsum hI hcomp
      hsum hprod hX hY hCX hCY hlt
  · exact not_lt_of_isComputableRealFromPresentationsOn gen hgen hG hC hCprod hCsum hI hcomp
      hsum hprod hY hX hCY hCX hgt

/-- Theorem (`thm:invariants-monotone-by-products-and-unions-are-constants`): if `G` has
undecidable domino problem, then every computable real-valued dynamical invariant for `G`-SFTs
that is nondecreasing under disjoint unions and products with nonempty SFTs is constant on all
`G`-SFTs. -/
theorem eq_of_isComputableRealFromPresentations {G : Type*} {ι : Type} [Group G] [Finite ι]
    [DecidableEq ι] [Primcodable ι] (gen : ι → G)
    (hgen : Group.IsSymmetricGeneratingSet (Set.range gen))
    (hG : HasUndecidableDominoProblem G)
    {I : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → ℝ}
    (hI : IsDynamicalInvariant G ℝ I) (hcomp : IsComputableRealFromPresentations gen I)
    (hsum : ∀ {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
      [TopologicalSpace B] [DiscreteTopology B] [Finite B]
      {X : MulSubshift A G} {Y : MulSubshift B G},
      IsSFT X → IsSFT Y → I X ≤ I (X.sum Y) ∧ I Y ≤ I (X.sum Y))
    (hprod : ∀ {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
      [TopologicalSpace B] [DiscreteTopology B] [Finite B]
      {X : MulSubshift A G} {Y : MulSubshift B G},
      IsSFT X → IsSFT Y → (Y : Set (G → B)).Nonempty → I X ≤ I (X.prod Y))
    {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {X : MulSubshift A G} {Y : MulSubshift B G} (hX : IsSFT X) (hY : IsSFT Y) :
    I X = I Y := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let S : Finset G := Finset.univ.image gen
  have hS : Group.IsSymmetricGeneratingSet (S : Set G) := by
    simpa [S] using hgen
  let C : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop :=
    fun {A} _ X ↦ ∃ _ : DiscreteTopology A, IsSFT X
  exact eq_of_isComputableRealFromPresentationsOn gen hgen hG (C := C)
    ((isDynamicalProperty_def G C).mpr fun {A B} _ _ _ _ _ _ {X Y} e ⟨_, hXs⟩ ↦
      ⟨inferInstance, IsSFT.congr e hXs⟩)
    (fun hXs hYs _ _ ↦ ⟨inferInstance, hXs.prod hYs⟩)
    (fun hXs hYs _ _ ↦ ⟨inferInstance, hXs.sum hS hYs⟩)
    (hI.on C) (hcomp.on C)
    (fun hXs hYs _ _ ↦ hsum hXs hYs)
    (fun hXs hYs _ hYne ↦ hprod hXs hYs hYne)
    hX hY ⟨inferInstance, hX⟩ ⟨inferInstance, hY⟩

/-- Nonempty-SFT variant of `thm:invariants-monotone-by-products-and-unions-are-constants`: the
constancy theorem still holds when the invariant is only defined, conjugacy-invariant, computable,
and monotone on nonempty `G`-SFTs. -/
theorem eq_of_isComputableRealFromPresentationsOn_nonempty {G : Type*} {ι : Type} [Group G]
    [Finite ι] [DecidableEq ι] [Primcodable ι] (gen : ι → G)
    (hgen : Group.IsSymmetricGeneratingSet (Set.range gen))
    (hG : HasUndecidableDominoProblem G)
    {I : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → ℝ}
    (hI : IsDynamicalInvariantOn G ℝ
      (fun {A} _ X ↦ ∃ _ : DiscreteTopology A, IsSFT X ∧ (X : Set (G → A)).Nonempty) I)
    (hcomp : IsComputableRealFromPresentationsOn gen
      (fun {A} _ X ↦ ∃ _ : DiscreteTopology A, IsSFT X ∧ (X : Set (G → A)).Nonempty) I)
    (hsum : ∀ {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
      [TopologicalSpace B] [DiscreteTopology B] [Finite B]
      {X : MulSubshift A G} {Y : MulSubshift B G},
      IsSFT X → IsSFT Y → (X : Set (G → A)).Nonempty → (Y : Set (G → B)).Nonempty →
      I X ≤ I (X.sum Y) ∧ I Y ≤ I (X.sum Y))
    (hprod : ∀ {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
      [TopologicalSpace B] [DiscreteTopology B] [Finite B]
      {X : MulSubshift A G} {Y : MulSubshift B G},
      IsSFT X → IsSFT Y → (X : Set (G → A)).Nonempty → (Y : Set (G → B)).Nonempty →
      I X ≤ I (X.prod Y))
    {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {X : MulSubshift A G} {Y : MulSubshift B G}
    (hX : IsSFT X) (hY : IsSFT Y)
    (hXne : (X : Set (G → A)).Nonempty) (hYne : (Y : Set (G → B)).Nonempty) :
    I X = I Y := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let S : Finset G := Finset.univ.image gen
  have hS : Group.IsSymmetricGeneratingSet (S : Set G) := by
    simpa [S] using hgen
  let C : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop :=
    fun {A} _ X ↦ ∃ _ : DiscreteTopology A, IsSFT X ∧ (X : Set (G → A)).Nonempty
  refine eq_of_isComputableRealFromPresentationsOn gen hgen hG (C := C)
    ?_ ?_ ?_ hI hcomp ?_ ?_ hX hY ⟨inferInstance, hX, hXne⟩ ⟨inferInstance, hY, hYne⟩
  · exact (isDynamicalProperty_def G C).mpr fun {A B} _ _ _ _ _ _ {X Y} e ⟨_, hXs, x, hx⟩ ↦
      ⟨inferInstance, IsSFT.congr e hXs, (e ⟨x, hx⟩).1, (e ⟨x, hx⟩).2⟩
  · exact fun hXs hYs ⟨_, _, x, hx⟩ ⟨y, hy⟩ ↦
      ⟨inferInstance, hXs.prod hYs, MulSubshift.prod_nonempty_iff.mpr ⟨⟨x, hx⟩, ⟨y, hy⟩⟩⟩
  · exact fun hXs hYs ⟨_, _, hXne'⟩ _ ↦
      ⟨inferInstance, hXs.sum hS hYs, MulSubshift.sum_nonempty_iff.mpr (.inl hXne')⟩
  · exact fun hXs hYs ⟨_, _, hXne'⟩ ⟨_, _, hYne'⟩ ↦ hsum hXs hYs hXne' hYne'
  · exact fun hXs hYs ⟨_, _, hXne'⟩ hYne' ↦ hprod hXs hYs hXne' hYne'

/-- Corollary (`main.tex`): for every amenable group with undecidable domino problem, topological
entropy is not computable from presentations even when restricted to nonempty `G`-SFTs. -/
theorem not_isComputableRealFromPresentationsOn_nonempty_topEntropy {G : Type*} {ι : Type}
    [Group G] [Finite ι] [DecidableEq ι] [Primcodable ι] (gen : ι → G)
    (hgen : Group.IsSymmetricGeneratingSet (Set.range gen))
    (hG : HasUndecidableDominoProblem G) (hFoelner : TauCeti.HasFoelnerSets G) :
    ¬ IsComputableRealFromPresentationsOn gen
      (fun {A} _ X ↦ ∃ _ : DiscreteTopology A, IsSFT X ∧ (X : Set (G → A)).Nonempty)
      (fun {A} _ (X : MulSubshift A G) ↦ X.topEntropy) := by
  intro hcomp
  have _ : Countable G := (evalWord_surjective hgen).countable
  have hI_ent : IsDynamicalInvariantOn G ℝ
      (fun {A} _ X ↦ ∃ _ : DiscreteTopology A, IsSFT X ∧ (X : Set (G → A)).Nonempty)
      (fun {A} _ (X : MulSubshift A G) ↦ X.topEntropy) := by
    rw [isDynamicalInvariantOn_iff]
    exact fun _ _ e ↦ MulSubshiftEquiv.topEntropy_eq hFoelner e
  have heq := eq_of_isComputableRealFromPresentationsOn_nonempty gen hgen hG
    (I := fun {A} _ (X : MulSubshift A G) ↦ X.topEntropy)
    hI_ent
    hcomp
    (fun _ _ _ _ ↦ ⟨MulSubshift.topEntropy_le_sum_left _ _,
      MulSubshift.topEntropy_le_sum_right _ _⟩)
    (fun _ _ _ hYne ↦ MulSubshift.topEntropy_le_prod_left hFoelner _ hYne)
    (X := (⊤ : MulSubshift PUnit G)) (Y := (⊤ : MulSubshift Bool G))
    isSFT_top isSFT_top ⟨fun _ ↦ PUnit.unit, trivial⟩ ⟨fun _ ↦ false, trivial⟩
  have h0 : (⊤ : MulSubshift PUnit G).topEntropy = 0 := by simp [MulSubshift.topEntropy_top]
  have h1 : (⊤ : MulSubshift Bool G).topEntropy = Real.log 2 := by
    simp [MulSubshift.topEntropy_top, Nat.card_eq_fintype_card]
  rw [h0, h1] at heq
  exact (Real.log_pos one_lt_two).ne heq

/-- Corollary (`main.tex`): for every amenable group with undecidable domino problem, topological
entropy of `G`-SFTs is not computable from presentations. -/
theorem not_isComputableRealFromPresentations_topEntropy {G : Type*} {ι : Type} [Group G]
    [Finite ι] [DecidableEq ι] [Primcodable ι] (gen : ι → G)
    (hgen : Group.IsSymmetricGeneratingSet (Set.range gen))
    (hG : HasUndecidableDominoProblem G) (hFoelner : TauCeti.HasFoelnerSets G) :
    ¬ IsComputableRealFromPresentations gen (fun {A} _ (X : MulSubshift A G) ↦ X.topEntropy) :=
  fun hcomp ↦
    not_isComputableRealFromPresentationsOn_nonempty_topEntropy gen hgen hG hFoelner
      (hcomp.on _)

end MonotoneRealInvariants

/-! ### 3. Undecidability of monotone poset-valued invariants -/

section MonotonePosetInvariants

private lemma not_isNontrivialOnSFTs_or_not_decidableOnPresentations_of_sftFactors {G : Type*}
    {ι : Type} [Group G] [Finite ι] [DecidableEq ι] [Primcodable ι] (gen : ι → G)
    (hgen : Group.IsSymmetricGeneratingSet (Set.range gen))
    (hG : HasUndecidableDominoProblem G)
    {P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop}
    (hdyn : IsDynamicalProperty G P) (hfac : PreservedBySFTFactors G P)
    (hbot : P (⊥ : MulSubshift PUnit G)) :
    (¬ IsNontrivialOnSFTs G P) ∨ ¬ DecidableOnPresentations gen P := by
  by_cases hnt : IsNontrivialOnSFTs G P
  · exact .inr (not_decidableOnPresentations_of_preservedByFactors_of_bot
      gen hgen hG hdyn hnt hfac hbot)
  · exact .inl hnt

private lemma not_isNontrivialOnSFTs_or_not_decidableOnPresentations_of_sftExtensions {G : Type*}
    {ι : Type} [Group G] [Finite ι] [DecidableEq ι] [Primcodable ι] (gen : ι → G)
    (hgen : Group.IsSymmetricGeneratingSet (Set.range gen))
    (hG : HasUndecidableDominoProblem G)
    {P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop}
    (hdyn : IsDynamicalProperty G P) (hext : PreservedBySFTExtensions G P)
    (hnbot : ¬ P (⊥ : MulSubshift PUnit G)) :
    (¬ IsNontrivialOnSFTs G P) ∨ ¬ DecidableOnPresentations gen P := by
  by_cases hnt : IsNontrivialOnSFTs G P
  · exact .inr (not_decidableOnPresentations_of_preservedByExtensions_of_not_bot
      gen hgen hG hdyn hnt hext hnbot)
  · exact .inl hnt

/-- Theorem (`thm:undecidability=000020of=000020monotone=000020invariants`, `≤ r` case): if `G`
has undecidable domino problem and `I` is a poset-valued dynamical invariant non-increasing under
SFT factor maps and minimal at the empty subshift, then `I X ≤ r` is trivial on SFTs or
undecidable from presentations. -/
theorem not_isNontrivialOnSFTs_or_not_decidableOnPresentations_le {G R : Type*} {ι : Type}
    [Group G] [PartialOrder R] [Finite ι] [DecidableEq ι] [Primcodable ι] (gen : ι → G)
    (hgen : Group.IsSymmetricGeneratingSet (Set.range gen))
    (hG : HasUndecidableDominoProblem G)
    {I : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → R}
    (hI : IsDynamicalInvariant G R I)
    (hfac : ∀ {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
      [TopologicalSpace B] [DiscreteTopology B] [Finite B]
      {X : MulSubshift A G} {Y : MulSubshift B G} {Φ : X → Y},
      IsSFT X → IsSFT Y → X.IsFactorMap Y Φ → I Y ≤ I X)
    (hmin : ∀ {A : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
      (X : MulSubshift A G), IsSFT X → I (⊥ : MulSubshift PUnit G) ≤ I X)
    (r : R) :
    (¬ IsNontrivialOnSFTs G (fun {_} _ X ↦ I X ≤ r)) ∨
      ¬ DecidableOnPresentations gen (fun {_} _ X ↦ I X ≤ r) := by
  by_cases hbot : I (⊥ : MulSubshift PUnit G) ≤ r
  · exact not_isNontrivialOnSFTs_or_not_decidableOnPresentations_of_sftFactors gen hgen hG
      ((isDynamicalProperty_def G _).mpr fun e hX ↦ by rw [← hI.eq_of_equiv e]; exact hX)
      (preservedBySFTFactors_iff.mpr fun hX hY hΦ hXr ↦ (hfac hX hY hΦ).trans hXr) hbot
  · refine .inl fun hnt ↦ ?_
    rw [isNontrivialOnSFTs_def] at hnt
    rcases hnt.1 with ⟨_, _, _, _, X, hXsft, hXr⟩
    exact hbot ((hmin X hXsft).trans hXr)

/-- Theorem (`thm:undecidability=000020of=000020monotone=000020invariants`, `< r` case): if `G`
has undecidable domino problem and `I` is a poset-valued dynamical invariant non-increasing under
SFT factor maps and minimal at the empty subshift, then `I X < r` is trivial on SFTs or
undecidable from presentations. -/
theorem not_isNontrivialOnSFTs_or_not_decidableOnPresentations_lt {G R : Type*} {ι : Type}
    [Group G] [PartialOrder R] [Finite ι] [DecidableEq ι] [Primcodable ι] (gen : ι → G)
    (hgen : Group.IsSymmetricGeneratingSet (Set.range gen))
    (hG : HasUndecidableDominoProblem G)
    {I : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → R}
    (hI : IsDynamicalInvariant G R I)
    (hfac : ∀ {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
      [TopologicalSpace B] [DiscreteTopology B] [Finite B]
      {X : MulSubshift A G} {Y : MulSubshift B G} {Φ : X → Y},
      IsSFT X → IsSFT Y → X.IsFactorMap Y Φ → I Y ≤ I X)
    (hmin : ∀ {A : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
      (X : MulSubshift A G), IsSFT X → I (⊥ : MulSubshift PUnit G) ≤ I X)
    (r : R) :
    (¬ IsNontrivialOnSFTs G (fun {_} _ X ↦ I X < r)) ∨
      ¬ DecidableOnPresentations gen (fun {_} _ X ↦ I X < r) := by
  by_cases hbot : I (⊥ : MulSubshift PUnit G) < r
  · exact not_isNontrivialOnSFTs_or_not_decidableOnPresentations_of_sftFactors gen hgen hG
      ((isDynamicalProperty_def G _).mpr fun e hX ↦ by rw [← hI.eq_of_equiv e]; exact hX)
      (preservedBySFTFactors_iff.mpr fun hX hY hΦ hXr ↦ lt_of_le_of_lt (hfac hX hY hΦ) hXr) hbot
  · refine .inl fun hnt ↦ ?_
    rw [isNontrivialOnSFTs_def] at hnt
    rcases hnt.1 with ⟨_, _, _, _, X, hXsft, hXr⟩
    exact hbot (lt_of_le_of_lt (hmin X hXsft) hXr)

/-- Theorem (`thm:undecidability=000020of=000020monotone=000020invariants`, `≥ r` case): if `G`
has undecidable domino problem and `I` is a poset-valued dynamical invariant non-increasing under
SFT factor maps and minimal at the empty subshift, then `r ≤ I X` is trivial on SFTs or
undecidable from presentations. -/
theorem not_isNontrivialOnSFTs_or_not_decidableOnPresentations_ge {G R : Type*} {ι : Type}
    [Group G] [PartialOrder R] [Finite ι] [DecidableEq ι] [Primcodable ι] (gen : ι → G)
    (hgen : Group.IsSymmetricGeneratingSet (Set.range gen))
    (hG : HasUndecidableDominoProblem G)
    {I : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → R}
    (hI : IsDynamicalInvariant G R I)
    (hfac : ∀ {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
      [TopologicalSpace B] [DiscreteTopology B] [Finite B]
      {X : MulSubshift A G} {Y : MulSubshift B G} {Φ : X → Y},
      IsSFT X → IsSFT Y → X.IsFactorMap Y Φ → I Y ≤ I X)
    (hmin : ∀ {A : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
      (X : MulSubshift A G), IsSFT X → I (⊥ : MulSubshift PUnit G) ≤ I X)
    (r : R) :
    (¬ IsNontrivialOnSFTs G (fun {_} _ X ↦ r ≤ I X)) ∨
      ¬ DecidableOnPresentations gen (fun {_} _ X ↦ r ≤ I X) := by
  by_cases hbot : r ≤ I (⊥ : MulSubshift PUnit G)
  · refine .inl fun hnt ↦ ?_
    rw [isNontrivialOnSFTs_def] at hnt
    rcases hnt.2 with ⟨_, _, _, _, X, hXsft, hnXr⟩
    exact hnXr (hbot.trans (hmin X hXsft))
  · exact not_isNontrivialOnSFTs_or_not_decidableOnPresentations_of_sftExtensions gen hgen hG
      ((isDynamicalProperty_def G _).mpr fun e hX ↦ by rw [← hI.eq_of_equiv e]; exact hX)
      (preservedBySFTExtensions_iff.mpr fun hX hY hΦ hrY ↦ hrY.trans (hfac hX hY hΦ)) hbot

/-- Theorem (`thm:undecidability=000020of=000020monotone=000020invariants`, `> r` case): if `G`
has undecidable domino problem and `I` is a poset-valued dynamical invariant non-increasing under
SFT factor maps and minimal at the empty subshift, then `r < I X` is trivial on SFTs or
undecidable from presentations. -/
theorem not_isNontrivialOnSFTs_or_not_decidableOnPresentations_gt {G R : Type*} {ι : Type}
    [Group G] [PartialOrder R] [Finite ι] [DecidableEq ι] [Primcodable ι] (gen : ι → G)
    (hgen : Group.IsSymmetricGeneratingSet (Set.range gen))
    (hG : HasUndecidableDominoProblem G)
    {I : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → R}
    (hI : IsDynamicalInvariant G R I)
    (hfac : ∀ {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
      [TopologicalSpace B] [DiscreteTopology B] [Finite B]
      {X : MulSubshift A G} {Y : MulSubshift B G} {Φ : X → Y},
      IsSFT X → IsSFT Y → X.IsFactorMap Y Φ → I Y ≤ I X)
    (hmin : ∀ {A : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
      (X : MulSubshift A G), IsSFT X → I (⊥ : MulSubshift PUnit G) ≤ I X)
    (r : R) :
    (¬ IsNontrivialOnSFTs G (fun {_} _ X ↦ r < I X)) ∨
      ¬ DecidableOnPresentations gen (fun {_} _ X ↦ r < I X) := by
  by_cases hbot : r < I (⊥ : MulSubshift PUnit G)
  · refine .inl fun hnt ↦ ?_
    rw [isNontrivialOnSFTs_def] at hnt
    rcases hnt.2 with ⟨_, _, _, _, X, hXsft, hnXr⟩
    exact hnXr (lt_of_lt_of_le hbot (hmin X hXsft))
  · exact not_isNontrivialOnSFTs_or_not_decidableOnPresentations_of_sftExtensions gen hgen hG
      ((isDynamicalProperty_def G _).mpr fun e hX ↦ by rw [← hI.eq_of_equiv e]; exact hX)
      (preservedBySFTExtensions_iff.mpr fun hX hY hΦ hrY ↦ lt_of_lt_of_le hrY (hfac hX hY hΦ))
      hbot

end MonotonePosetInvariants

end Papers.arxiv_2401_10347
