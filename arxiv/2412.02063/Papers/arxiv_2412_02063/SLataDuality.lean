module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Gimenez, G. Pelaitay, W. Zuluaga, "A
   Stone-type duality for semilattices with adjunctions", arXiv:2412.02063v1,
   https://arxiv.org/abs/2412.02063v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_02063.Defs
public import PaperLib.Order.Lattice.MonotoneSemilatticeDuality

/-!
# Topological and Categorical Duality for SLatas

Formalizes Theorems 2.1–2.2 and Section 3's topological/categorical duality for semilattices
with an adjunction (SLatas) from `arXiv:2412.02063v1` (`main.tex`
lines 146–179 and 237–400), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence

- `main.tex` L146–148, L177–179 (Theorems 2.1–2.2): `theorem_2_1`, `theorem_2_2`.
- `main.tex` L246–254 (Definition 3.2): `IsSLataSpace`, `SLataSpace`.
- `main.tex` L255–261 (Proposition 3.1):
  `isSLataSpace_iff_galoisConnection`, `prop_3_1`.
- `main.tex` L262–270 (Proposition 3.2): `prop_3_2_iff`,
  `prop_3_2_counterexample_bool`, `SLata.dualSLataSpace`.
- `main.tex` L283–300 (Definition 3.4 & $\mathsf{SLataSp}$): `IsSLataRelation`, `SLataSpCat`.
- `main.tex` L301–357 (Propositions 3.3–3.4 & Theorem 3.1): `SLata.betaEquiv`, `prop_3_3`,
  `slataHom_iff_isSLataRelation_dualHomRel`, `isSLataRelation_counitMeetRel`,
  `isSLataRelation_counitMeetRelInv`, `prop_3_4`, `SLataCat.toSLataSpCat`,
  `SLataSpCat.toSLataCat`, `slataDualityUnit`, `slataDualityCounit`, `slataDuality`, `theorem_3_1`.
- `main.tex` L360–399 (Lemmas 3.1–3.2): `SLataSpace.isoOfBijective`, `lemma_3_1`,
  `SLataSpace.ofBijectiveMSpace`, `lemma_3_2`.

## Formalization notes

- Proposition 3.2 (`main.tex` L262–270): the literal statement omits monotonicity of `i` and `d`.
  On `Bool` (`false < true`), `i _ := false` and `d := Bool.not` make
  `(dualSSpace Bool, dualMultirel i, dualMultirel d)` an SLata-space while `¬ GaloisConnection i d`
  (`prop_3_2_counterexample_bool`). `prop_3_2_iff` adds `Monotone i` and `Monotone d`.
-/

public section

namespace Papers.arxiv_2412_02063

open CategoryTheory

universe u v w

/-! ### Semilattice and monotone-semilattice dualities -/

/-- Dual categorical equivalence between meet-semilattices with top and $S$-spaces. -/
noncomputable def theorem_2_1 : Order.InfTopSemilatticeCat.{u}ᵒᵖ ≌ Order.SSpaceCat.{u} :=
  Order.semilatticeDuality

/-- Dual categorical equivalence between monotone meet-semilattices with top and $mS$-spaces. -/
noncomputable def theorem_2_2 : Order.MonotoneSemilatticeCat.{u}ᵒᵖ ≌ Order.MSpaceCat.{u} :=
  Order.monotoneSemilatticeDuality

/-! ### SLata-spaces and correspondence with SLatas on `S(X)` -/

/-- Predicate expressing that `(S, I, D)` is an SLata-space. -/
def IsSLataSpace {X : Type*} [TopologicalSpace X] (S : Order.SSpace X)
    (I D : Set (X × Set X)) : Prop :=
  Order.IsMSpace S I ∧ Order.IsMSpace S D ∧
    (∀ U ∈ Order.subbasicCompls S.subbase, ∀ x ∈ U, ∀ Z, (x, Z) ∈ D →
      ∃ w ∈ Z, ∀ W, (w, W) ∈ I → W ∈ Order.hitSubbasicIntersections S.subbase U) ∧
    (∀ U ∈ Order.subbasicCompls S.subbase, ∀ x : X,
      (∀ Z, (x, Z) ∈ I → ∃ y ∈ Z, ∀ W, (y, W) ∈ D →
        W ∈ Order.hitSubbasicIntersections S.subbase U) → x ∈ U)

/-- Definitional unfolding of `IsSLataSpace`. -/
theorem isSLataSpace_def {X : Type*} [TopologicalSpace X] (S : Order.SSpace X)
    (I D : Set (X × Set X)) :
    IsSLataSpace S I D =
      (Order.IsMSpace S I ∧ Order.IsMSpace S D ∧
        (∀ U ∈ Order.subbasicCompls S.subbase, ∀ x ∈ U, ∀ Z, (x, Z) ∈ D →
          ∃ w ∈ Z, ∀ W, (w, W) ∈ I → W ∈ Order.hitSubbasicIntersections S.subbase U) ∧
        (∀ U ∈ Order.subbasicCompls S.subbase, ∀ x : X,
          (∀ Z, (x, Z) ∈ I → ∃ y ∈ Z, ∀ W, (y, W) ∈ D →
            W ∈ Order.hitSubbasicIntersections S.subbase U) → x ∈ U)) := by rfl

@[simp] theorem isSLataSpace_iff {X : Type*} [TopologicalSpace X] {S : Order.SSpace X}
    {I D : Set (X × Set X)} :
    IsSLataSpace S I D ↔
      Order.IsMSpace S I ∧ Order.IsMSpace S D ∧
        (∀ U ∈ Order.subbasicCompls S.subbase, ∀ x ∈ U, ∀ Z, (x, Z) ∈ D →
          ∃ w ∈ Z, ∀ W, (w, W) ∈ I → W ∈ Order.hitSubbasicIntersections S.subbase U) ∧
        (∀ U ∈ Order.subbasicCompls S.subbase, ∀ x : X,
          (∀ Z, (x, Z) ∈ I → ∃ y ∈ Z, ∀ W, (y, W) ∈ D →
            W ∈ Order.hitSubbasicIntersections S.subbase U) → x ∈ U) := by rfl

/-- Given `mS`-space structures for `I` and `D`, `IsSLataSpace S I D` holds iff `modalOp` for `I`
is left adjoint to `modalOp` for `D` on `S.DualSemilattice`. -/
theorem isSLataSpace_iff_galoisConnection_of_isMSpace {X : Type*} [TopologicalSpace X]
    (S : Order.SSpace X) (I D : Set (X × Set X))
    (hI : Order.IsMSpace S I) (hD : Order.IsMSpace S D) :
    IsSLataSpace S I D ↔
      GaloisConnection
        (fun U : S.DualSemilattice ↦
          ⟨Order.modalOp S.subbase I U, (Order.isMSpace_iff.mp hI).2.1 U.2⟩)
        (fun U : S.DualSemilattice ↦
          ⟨Order.modalOp S.subbase D U, (Order.isMSpace_iff.mp hD).2.1 U.2⟩) := by
  have hI' := Order.isMSpace_iff.mp hI; have hD' := Order.isMSpace_iff.mp hD
  let mI : S.DualSemilattice → S.DualSemilattice :=
    fun U ↦ ⟨Order.modalOp S.subbase I U, hI'.2.1 U.2⟩
  let mD : S.DualSemilattice → S.DualSemilattice :=
    fun U ↦ ⟨Order.modalOp S.subbase D U, hD'.2.1 U.2⟩
  rw [galoisConnection_iff_monotone_and_unit_counit]
  refine ⟨fun hSL ↦ ⟨fun _ _ h ↦ Order.modalOp_mono S.subbase I h,
      fun _ _ h ↦ Order.modalOp_mono S.subbase D h, fun U ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩,
    fun ⟨_, _, huc⟩ ↦ isSLataSpace_iff.mpr ⟨hI, hD, fun U hU x hx Z hxZ ↦ ?_,
      fun U hU x hall ↦ ?_⟩⟩
  · refine (isSLataSpace_iff.mp hSL).2.2.2 U.1 U.2 x fun Z hxZ ↦ ?_
    obtain ⟨y, hyZ, hyD⟩ :=
      (Order.mem_hitSubbasicIntersections_iff.mp ((Order.mem_modalOp_iff.mp hx) Z hxZ)).2
    exact ⟨y, hyZ, fun W hW ↦ (Order.mem_modalOp_iff.mp hyD) W hW⟩
  · refine Order.mem_modalOp_iff.mpr fun Z hxZ ↦ Order.mem_hitSubbasicIntersections_iff.mpr
      ⟨hD'.1 hxZ, ?_⟩
    obtain ⟨w, hwZ, hwI⟩ := (isSLataSpace_iff.mp hSL).2.2.1 U.1 U.2 x hx Z hxZ
    exact ⟨w, hwZ, Order.mem_modalOp_iff.mpr hwI⟩
  · have hx' : x ∈ mD (mI ⟨U, hU⟩) := (huc ⟨U, hU⟩).2 hx
    obtain ⟨w, hwZ, hwI⟩ :=
      (Order.mem_hitSubbasicIntersections_iff.mp ((Order.mem_modalOp_iff.mp hx') Z hxZ)).2
    exact ⟨w, hwZ, fun W hW ↦ (Order.mem_modalOp_iff.mp hwI) W hW⟩
  · refine (huc ⟨U, hU⟩).1 (Order.mem_modalOp_iff.mpr fun Z hxZ ↦ ?_)
    obtain ⟨y, hyZ, hyD⟩ := hall Z hxZ
    exact Order.mem_hitSubbasicIntersections_iff.mpr
      ⟨hI'.1 hxZ, y, hyZ, Order.mem_modalOp_iff.mpr hyD⟩

/-- An SLata-space structure is equivalent to `(S, I)` and `(S, D)` being $mS$-spaces whose modal
operators form a Galois connection `m_I ⊣ m_D` on `S.DualSemilattice`. -/
theorem isSLataSpace_iff_galoisConnection {X : Type*} [TopologicalSpace X]
    (S : Order.SSpace X) (I D : Set (X × Set X)) :
    IsSLataSpace S I D ↔
      ∃ (hI : Order.IsMSpace S I) (hD : Order.IsMSpace S D),
        GaloisConnection
          (fun U : S.DualSemilattice ↦
            ⟨Order.modalOp S.subbase I U, (Order.isMSpace_iff.mp hI).2.1 U.2⟩)
          (fun U : S.DualSemilattice ↦
            ⟨Order.modalOp S.subbase D U, (Order.isMSpace_iff.mp hD).2.1 U.2⟩) :=
  ⟨fun h ↦ let h' := isSLataSpace_iff.mp h
    ⟨h'.1, h'.2.1, (isSLataSpace_iff_galoisConnection_of_isMSpace S I D h'.1 h'.2.1).mp h⟩,
   fun ⟨hI, hD, hgc⟩ ↦ (isSLataSpace_iff_galoisConnection_of_isMSpace S I D hI hD).mpr hgc⟩

/-- Characterization of `IsSLataSpace` via the adjunction `m_I ⊣ m_D` on `S.DualSemilattice`. -/
theorem prop_3_1 {X : Type*} [TopologicalSpace X] (S : Order.SSpace X) (I D : Set (X × Set X)) :
    IsSLataSpace S I D ↔
      ∃ (hI : Order.IsMSpace S I) (hD : Order.IsMSpace S D),
        GaloisConnection
          (fun U : S.DualSemilattice ↦
            ⟨Order.modalOp S.subbase I U, (Order.isMSpace_iff.mp hI).2.1 U.2⟩)
          (fun U : S.DualSemilattice ↦
            ⟨Order.modalOp S.subbase D U, (Order.isMSpace_iff.mp hD).2.1 U.2⟩) :=
  isSLataSpace_iff_galoisConnection S I D

/-- An SLata-space: an $S$-space equipped with multirelations `relI` and `relD` satisfying
`IsSLataSpace`. -/
structure SLataSpace (X : Type u) [TopologicalSpace X] : Type u where
  /-- Underlying $S$-space structure. -/
  toSSpace : Order.SSpace X
  /-- Left-adjoint multirelation `I ⊆ X × Set X`. -/
  relI : Set (X × Set X)
  /-- Right-adjoint multirelation `D ⊆ X × Set X`. -/
  relD : Set (X × Set X)
  /-- Proof that `(toSSpace, relI, relD)` satisfies the SLata-space axioms. -/
  isSLataSpace : IsSLataSpace toSSpace relI relD

namespace SLataSpace
variable {X : Type u} [TopologicalSpace X] (M : SLataSpace X)

theorem isMSpaceI : Order.IsMSpace M.toSSpace M.relI := (isSLataSpace_iff.mp M.isSLataSpace).1
theorem isMSpaceD : Order.IsMSpace M.toSSpace M.relD := (isSLataSpace_iff.mp M.isSLataSpace).2.1

/-- Left-adjoint $mS$-space projection `(M.toSSpace, M.relI)`. -/
@[expose] def toMSpaceI : Order.MSpace X := ⟨M.toSSpace, M.relI, M.isMSpaceI⟩
/-- Right-adjoint $mS$-space projection `(M.toSSpace, M.relD)`. -/
@[expose] def toMSpaceD : Order.MSpace X := ⟨M.toSSpace, M.relD, M.isMSpaceD⟩

@[simp] theorem toMSpaceI_toSSpace : M.toMSpaceI.toSSpace = M.toSSpace := by rfl
@[simp] theorem toMSpaceI_rel : M.toMSpaceI.rel = M.relI := by rfl
@[simp] theorem toMSpaceD_toSSpace : M.toMSpaceD.toSSpace = M.toSSpace := by rfl
@[simp] theorem toMSpaceD_rel : M.toMSpaceD.rel = M.relD := by rfl

/-- Dual SLata structure on `M.toSSpace.DualSemilattice` with `i = m_I` and `d = m_D`. -/
def dualSLata : SLata M.toSSpace.DualSemilattice where
  i U := ⟨Order.modalOp M.toSSpace.subbase M.relI U, (Order.isMSpace_iff.mp M.isMSpaceI).2.1 U.2⟩
  d U := ⟨Order.modalOp M.toSSpace.subbase M.relD U, (Order.isMSpace_iff.mp M.isMSpaceD).2.1 U.2⟩
  gc := (isSLataSpace_iff_galoisConnection_of_isMSpace M.toSSpace M.relI M.relD
    M.isMSpaceI M.isMSpaceD).mp M.isSLataSpace

@[simp] theorem coe_dualSLata_i (U : M.toSSpace.DualSemilattice) :
    ((M.dualSLata.i U : M.toSSpace.DualSemilattice) : Set X) =
      Order.modalOp M.toSSpace.subbase M.relI U := by rfl
@[simp] theorem coe_dualSLata_d (U : M.toSSpace.DualSemilattice) :
    ((M.dualSLata.d U : M.toSSpace.DualSemilattice) : Set X) =
      Order.modalOp M.toSSpace.subbase M.relD U := by rfl

theorem dualSLata_i_eq (U : M.toSSpace.DualSemilattice) :
    M.dualSLata.i U = M.toMSpaceI.DualMonotoneSemilattice.op U :=
  Subtype.ext ((M.coe_dualSLata_i U).trans
    (Order.MSpace.coe_dualMonotoneSemilattice_op M.toMSpaceI U).symm)
theorem dualSLata_d_eq (U : M.toSSpace.DualSemilattice) :
    M.dualSLata.d U = M.toMSpaceD.DualMonotoneSemilattice.op U :=
  Subtype.ext ((M.coe_dualSLata_d U).trans
    (Order.MSpace.coe_dualMonotoneSemilattice_op M.toMSpaceD U).symm)
end SLataSpace

/-! ### Spectral SLata-space and Proposition 3.2 (with `Bool` counterexample) -/

private theorem false_notMem_bool_spectrum (P : Order.SemilatticeSpectrum Bool) :
    false ∉ P := fun hfalse ↦
  let ⟨b, hb⟩ := P.exists_notMem; hb (P.mem_of_le (Bool.false_le b) hfalse)

private theorem beta_false_eq_empty : Order.SemilatticeSpectrum.beta (false : Bool) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr false_notMem_bool_spectrum

/-- Counterexample on `Bool` showing monotonicity of `i` and `d` cannot be omitted in the
spectral characterization of SLatas. -/
theorem prop_3_2_counterexample_bool :
    IsSLataSpace (Order.SemilatticeSpectrum.dualSSpace Bool)
      (Order.dualMultirel fun _ : Bool ↦ false) (Order.dualMultirel Bool.not) ∧
    ¬ GaloisConnection (fun _ : Bool ↦ false) Bool.not := by
  let S := Order.SemilatticeSpectrum.dualSSpace Bool
  let I := Order.dualMultirel (fun _ : Bool ↦ false)
  let D := Order.dualMultirel Bool.not
  have hI : Order.IsMSpace S I := Order.isMSpace_dualMultirel fun _ _ _ ↦ le_rfl
  have hD_empty : D = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun ⟨P, Z⟩ hmem ↦ ?_
    have hdisj := (Order.mem_dualMultirel_iff.mp hmem).2
    have hfid : false ∈ Order.specIdeal Bool Z := by
      rw [Order.mem_specIdeal_iff, beta_false_eq_empty]; exact disjoint_bot_left
    exact Set.disjoint_left.mp hdisj P.top_mem hfid
  have hmodD (U : Set (Order.SemilatticeSpectrum Bool)) : Order.modalOp S.subbase D U = Set.univ :=
    by ext P; simp [hD_empty]
  have hD : Order.IsMSpace S D := by
    rw [Order.isMSpace_iff]
    refine ⟨(fun _ _ h ↦ by rw [hD_empty] at h; cases h), (fun U _ ↦ ?_), (fun P Z ↦ ?_)⟩
    · rw [hmodD U, Order.SemilatticeSpectrum.dualSSpace_subbase,
        ← Order.SemilatticeSpectrum.beta_top]
      exact Order.SemilatticeSpectrum.beta_mem_subbasicCompls ⊤
    · refine ⟨(fun h ↦ by rw [hD_empty] at h; cases h), fun ⟨_, hall⟩ ↦ ?_⟩
      have hU : Order.SemilatticeSpectrum.beta (false : Bool) ∈ Order.subbasicCompls S.subbase := by
        rw [Order.SemilatticeSpectrum.dualSSpace_subbase]
        exact Order.SemilatticeSpectrum.beta_mem_subbasicCompls false
      have hP : P ∈ Order.modalOp S.subbase D (Order.SemilatticeSpectrum.beta false) := by
        rw [hmodD]; trivial
      obtain ⟨_, _, hQ⟩ := (Order.mem_hitSubbasicIntersections_iff.mp
        (hall (Order.SemilatticeSpectrum.beta false) hU hP)).2
      rw [beta_false_eq_empty] at hQ; exact False.elim hQ
  have hI_empty (U : Set (Order.SemilatticeSpectrum Bool)) : Order.modalOp S.subbase I U = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun P hP ↦ ?_
    have hbot : (Order.SemilatticeSpectrum.beta (⊤ : Bool))ᶜ = ∅ := by
      rw [Order.SemilatticeSpectrum.beta_top, Set.compl_univ]
    have hmem : (P, (∅ : Set (Order.SemilatticeSpectrum Bool))) ∈ I :=
      Order.mem_dualMultirel_iff.mpr
        ⟨Order.subset_subbasicIntersections _ ⟨⊤, hbot⟩,
          Set.disjoint_left.mpr fun b hb _ ↦ false_notMem_bool_spectrum P hb⟩
    obtain ⟨_, hQ, _⟩ := (Order.mem_hitSubbasicIntersections_iff.mp
      ((Order.mem_modalOp_iff.mp hP) ∅ hmem)).2
    exact False.elim hQ
  refine ⟨(isSLataSpace_iff_galoisConnection_of_isMSpace S I D hI hD).mpr fun U V ↦ ?_,
    fun hgc ↦ absurd ((hgc true true).mp (by decide)) (by decide)⟩
  exact ⟨fun _ ↦ show (U : Set _) ⊆ Order.modalOp S.subbase D V by
      rw [hmodD]; exact Set.subset_univ _,
    fun _ ↦ show Order.modalOp S.subbase I U ⊆ (V : Set _) by
      rw [hI_empty]; exact Set.empty_subset _⟩

private lemma modalOp_dualMultirel_beta_eq {A : Type*} [SemilatticeInf A] [OrderTop A]
    {f g : A → A} (hf : Monotone f) (hg : Monotone g) {U : Set (Order.SemilatticeSpectrum A)}
    {a : A} (hU : U = Order.SemilatticeSpectrum.beta a) :
    Order.modalOp (Order.SemilatticeSpectrum.dualSSpace A).subbase (Order.dualMultirel f)
      (Order.modalOp (Order.SemilatticeSpectrum.dualSSpace A).subbase (Order.dualMultirel g) U) =
      Order.SemilatticeSpectrum.beta (f (g a)) := by
  rw [hU, Order.SemilatticeSpectrum.dualSSpace_subbase, Order.modalOp_dualMultirel_beta hg a,
    Order.modalOp_dualMultirel_beta hf (g a)]

/-- Sharp spectral characterization of SLatas: for monotone `i, d : A → A`, `i ⊣ d` iff
`(dualSSpace A, dualMultirel i, dualMultirel d)` is an SLata-space. -/
theorem prop_3_2_iff {A : Type*} [SemilatticeInf A] [OrderTop A]
    {i d : A → A} (hi : Monotone i) (hd : Monotone d) :
    GaloisConnection i d ↔
      IsSLataSpace (Order.SemilatticeSpectrum.dualSSpace A)
        (Order.dualMultirel i) (Order.dualMultirel d) := by
  let S := Order.SemilatticeSpectrum.dualSSpace A
  have hI : Order.IsMSpace S (Order.dualMultirel i) := Order.isMSpace_dualMultirel hi
  have hD : Order.IsMSpace S (Order.dualMultirel d) := Order.isMSpace_dualMultirel hd
  rw [isSLataSpace_iff_galoisConnection_of_isMSpace S _ _ hI hD,
    galoisConnection_iff_monotone_and_unit_counit, galoisConnection_iff_monotone_and_unit_counit]
  refine ⟨fun ⟨_, _, huc⟩ ↦ ⟨fun _ _ h ↦ Order.modalOp_mono S.subbase _ h,
      fun _ _ h ↦ Order.modalOp_mono S.subbase _ h, fun U ↦ ?_⟩,
    fun ⟨_, _, huc⟩ ↦ ⟨hi, hd, fun a ↦ ?_⟩⟩
  · have hU : (U : Set (Order.SemilatticeSpectrum A)) =
        Order.SemilatticeSpectrum.beta ((Order.SemilatticeSpectrum.betaOrderIso A).symm U) :=
      (Order.SemilatticeSpectrum.beta_betaOrderIso_symm A U).symm
    refine ⟨?_, ?_⟩
    · change Order.modalOp S.subbase (Order.dualMultirel i)
          (Order.modalOp S.subbase (Order.dualMultirel d) U) ⊆ (U : Set _)
      rw [modalOp_dualMultirel_beta_eq hi hd hU, hU, Order.SemilatticeSpectrum.beta_subset_beta_iff]
      exact (huc _).1
    · change (U : Set _) ⊆ Order.modalOp S.subbase (Order.dualMultirel d)
          (Order.modalOp S.subbase (Order.dualMultirel i) U)
      rw [modalOp_dualMultirel_beta_eq hd hi hU, hU, Order.SemilatticeSpectrum.beta_subset_beta_iff]
      exact (huc _).2
  · let U := Order.SemilatticeSpectrum.betaOrderIso A a
    have hU : (U : Set (Order.SemilatticeSpectrum A)) = Order.SemilatticeSpectrum.beta a :=
      Order.SemilatticeSpectrum.coe_betaOrderIso_apply A a
    have h₁ : Order.modalOp S.subbase (Order.dualMultirel i)
        (Order.modalOp S.subbase (Order.dualMultirel d) U) ⊆ (U : Set _) := (huc U).1
    have h₂ : (U : Set _) ⊆ Order.modalOp S.subbase (Order.dualMultirel d)
        (Order.modalOp S.subbase (Order.dualMultirel i) U) := (huc U).2
    rw [modalOp_dualMultirel_beta_eq hi hd hU, hU,
      Order.SemilatticeSpectrum.beta_subset_beta_iff] at h₁
    rw [modalOp_dualMultirel_beta_eq hd hi hU, hU,
      Order.SemilatticeSpectrum.beta_subset_beta_iff] at h₂
    exact ⟨h₁, h₂⟩

/-- Dual SLata-space of an SLata `L : SLata A`. -/
@[expose] def SLata.dualSLataSpace {A : Type u} [SemilatticeInf A] [OrderTop A] (L : SLata A) :
    SLataSpace (Order.SemilatticeSpectrum A) where
  toSSpace := Order.SemilatticeSpectrum.dualSSpace A
  relI := Order.dualMultirel L.i
  relD := Order.dualMultirel L.d
  isSLataSpace := (prop_3_2_iff L.monotone_i L.monotone_d).mp L.gc

@[simp] theorem SLata.dualSLataSpace_toSSpace {A : Type u} [SemilatticeInf A] [OrderTop A]
    (L : SLata A) : L.dualSLataSpace.toSSpace = Order.SemilatticeSpectrum.dualSSpace A := by rfl
@[simp] theorem SLata.dualSLataSpace_relI {A : Type u} [SemilatticeInf A] [OrderTop A]
    (L : SLata A) : L.dualSLataSpace.relI = Order.dualMultirel L.i := by rfl
@[simp] theorem SLata.dualSLataSpace_relD {A : Type u} [SemilatticeInf A] [OrderTop A]
    (L : SLata A) : L.dualSLataSpace.relD = Order.dualMultirel L.d := by rfl

/-! ### SLata-relations and the category `SLataSpCat` -/

/-- A binary relation `T ⊆ X₁ × X₂` is an SLata-relation between `M₁` and `M₂` if it is a
monotone meet-relation for both `toMSpaceI` and `toMSpaceD`. -/
def IsSLataRelation {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    (M₁ : SLataSpace X₁) (M₂ : SLataSpace X₂) (T : Set (X₁ × X₂)) : Prop :=
  Order.IsMonotoneMeetRelation M₁.toMSpaceI M₂.toMSpaceI T ∧
    Order.IsMonotoneMeetRelation M₁.toMSpaceD M₂.toMSpaceD T

/-- Definitional unfolding of `IsSLataRelation`. -/
theorem isSLataRelation_def {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    (M₁ : SLataSpace X₁) (M₂ : SLataSpace X₂) (T : Set (X₁ × X₂)) :
    IsSLataRelation M₁ M₂ T =
      (Order.IsMonotoneMeetRelation M₁.toMSpaceI M₂.toMSpaceI T ∧
        Order.IsMonotoneMeetRelation M₁.toMSpaceD M₂.toMSpaceD T) := by rfl

@[simp] theorem isSLataRelation_iff {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {M₁ : SLataSpace X₁} {M₂ : SLataSpace X₂} {T : Set (X₁ × X₂)} :
    IsSLataRelation M₁ M₂ T ↔
      Order.IsMonotoneMeetRelation M₁.toMSpaceI M₂.toMSpaceI T ∧
        Order.IsMonotoneMeetRelation M₁.toMSpaceD M₂.toMSpaceD T := by rfl

namespace IsSLataRelation

/-- Forgetful projection from `IsSLataRelation` to `Order.IsMeetRelation`. -/
theorem isMeetRelation {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {M₁ : SLataSpace X₁} {M₂ : SLataSpace X₂} {T : Set (X₁ × X₂)}
    (hT : IsSLataRelation M₁ M₂ T) : Order.IsMeetRelation M₁.toSSpace M₂.toSSpace T :=
  (isSLataRelation_iff.mp hT).1.isMeetRelation

/-- Dual SLata morphism `boxOp T : M₂.dualSLata → M₁.dualSLata` induced by an SLata-relation. -/
def boxHom {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {M₁ : SLataSpace X₁} {M₂ : SLataSpace X₂} {T : Set (X₁ × X₂)}
    (hT : IsSLataRelation M₁ M₂ T) : SLataHom M₂.dualSLata M₁.dualSLata where
  toInfTopHom := hT.isMeetRelation.boxHom
  map_i' U := Subtype.ext <| by
    have hI := (Order.isMonotoneMeetRelation_iff.mp (isSLataRelation_iff.mp hT).1).2 U U.2
    change ((hT.isMeetRelation.boxHom (M₂.dualSLata.i U) :
        M₁.toSSpace.DualSemilattice) : Set X₁) =
      ((M₁.dualSLata.i (hT.isMeetRelation.boxHom U) :
        M₁.toSSpace.DualSemilattice) : Set X₁)
    rw [Order.IsMeetRelation.coe_boxHom_apply, M₂.coe_dualSLata_i, M₁.coe_dualSLata_i,
      Order.IsMeetRelation.coe_boxHom_apply]
    exact hI
  map_d' U := Subtype.ext <| by
    have hD := (Order.isMonotoneMeetRelation_iff.mp (isSLataRelation_iff.mp hT).2).2 U U.2
    change ((hT.isMeetRelation.boxHom (M₂.dualSLata.d U) :
        M₁.toSSpace.DualSemilattice) : Set X₁) =
      ((M₁.dualSLata.d (hT.isMeetRelation.boxHom U) :
        M₁.toSSpace.DualSemilattice) : Set X₁)
    rw [Order.IsMeetRelation.coe_boxHom_apply, M₂.coe_dualSLata_d, M₁.coe_dualSLata_d,
      Order.IsMeetRelation.coe_boxHom_apply]
    exact hD

@[simp] theorem coe_boxHom_apply {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {M₁ : SLataSpace X₁} {M₂ : SLataSpace X₂} {T : Set (X₁ × X₂)}
    (hT : IsSLataRelation M₁ M₂ T) (U : M₂.toSSpace.DualSemilattice) :
    ((hT.boxHom U : M₁.toSSpace.DualSemilattice) : Set X₁) = Order.boxOp T U :=
  Order.IsMeetRelation.coe_boxHom_apply hT.isMeetRelation U

/-- Two SLata-relations with the same dual SLata homomorphism `boxHom` are equal. -/
theorem ext {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {M₁ : SLataSpace X₁} {M₂ : SLataSpace X₂} {T₁ T₂ : Set (X₁ × X₂)}
    (h₁ : IsSLataRelation M₁ M₂ T₁) (h₂ : IsSLataRelation M₁ M₂ T₂)
    (h : h₁.boxHom = h₂.boxHom) : T₁ = T₂ :=
  h₁.isMeetRelation.ext h₂.isMeetRelation (congrArg SLataHom.toInfTopHom h)

/-- The dual specialization relation `Order.dualSpecRel X` is an SLata-relation on `M`. -/
theorem dualSpecRel {X : Type*} [TopologicalSpace X] (M : SLataSpace X) :
    IsSLataRelation M M (Order.dualSpecRel X) :=
  isSLataRelation_iff.mpr ⟨Order.IsMonotoneMeetRelation.dualSpecRel M.toMSpaceI,
    Order.IsMonotoneMeetRelation.dualSpecRel M.toMSpaceD⟩

/-- Composition of SLata-relations via `Order.meetRelComp` is again an SLata-relation. -/
theorem comp {X₁ X₂ X₃ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace X₃]
    {M₁ : SLataSpace X₁} {M₂ : SLataSpace X₂} {M₃ : SLataSpace X₃}
    {T : Set (X₂ × X₃)} {R : Set (X₁ × X₂)}
    (hT : IsSLataRelation M₂ M₃ T) (hR : IsSLataRelation M₁ M₂ R) :
    IsSLataRelation M₁ M₃ (Order.meetRelComp M₃.toSSpace T R) :=
  isSLataRelation_iff.mpr ⟨(isSLataRelation_iff.mp hT).1.comp (isSLataRelation_iff.mp hR).1,
    (isSLataRelation_iff.mp hT).2.comp (isSLataRelation_iff.mp hR).2⟩

end IsSLataRelation

/-- Category `SLataSpCat.{u}` of SLata-spaces and SLata-relations. -/
structure SLataSpCat : Type (u + 1) where
  /-- Underlying topological space of the SLata-space. -/
  carrier : Type u
  /-- Topological space instance on `carrier`. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- Distinguished SLata-space structure on `carrier`. -/
  str : SLataSpace carrier

namespace SLataSpCat

instance instCoeSort : CoeSort SLataSpCat.{u} (Type u) := ⟨carrier⟩
attribute [coe] SLataSpCat.carrier
instance instTopologicalSpace (X : SLataSpCat.{u}) : TopologicalSpace X := X.topologicalSpace

/-- Wrap an `SLataSpace X` into `SLataSpCat`. -/
@[expose] def of (X : Type u) [TopologicalSpace X] (M : SLataSpace X) : SLataSpCat.{u} := ⟨X, M⟩

@[simp] theorem coe_of (X : Type u) [TopologicalSpace X] (M : SLataSpace X) :
    (of X M : Type u) = X := by rfl
@[simp] theorem str_of (X : Type u) [TopologicalSpace X] (M : SLataSpace X) :
    (of X M).str = M := by rfl

instance instCategory : Category SLataSpCat.{u} where
  Hom X Y := {T : Set (X × Y) // IsSLataRelation X.str Y.str T}
  id X := ⟨Order.dualSpecRel X, IsSLataRelation.dualSpecRel X.str⟩
  comp R T := ⟨Order.meetRelComp _ T.1 R.1, T.2.comp R.2⟩
  id_comp f := Subtype.ext (Order.meetRelComp_dualSpecRel
    (f : {U : Set _ // IsSLataRelation _ _ U}).2.isMeetRelation)
  comp_id f := Subtype.ext (Order.dualSpecRel_meetRelComp
    (f : {U : Set _ // IsSLataRelation _ _ U}).2.isMeetRelation)
  assoc R T W := Subtype.ext (Order.meetRelComp_assoc
    (W : {U : Set _ // IsSLataRelation _ _ U}).2.isMeetRelation
    (T : {U : Set _ // IsSLataRelation _ _ U}).2.isMeetRelation
    (R : {U : Set _ // IsSLataRelation _ _ U}).2.isMeetRelation)

/-- Underlying binary relation of a morphism in `SLataSpCat`. -/
@[expose] def homRel {X Y : SLataSpCat.{u}} (R : X ⟶ Y) : Set (X × Y) :=
  (R : {T : Set (X × Y) // IsSLataRelation X.str Y.str T}).1

/-- Proof that a morphism in `SLataSpCat` is an SLata-relation. -/
theorem hom_isSLataRelation {X Y : SLataSpCat.{u}} (R : X ⟶ Y) :
    IsSLataRelation X.str Y.str (homRel R) :=
  (R : {T : Set (X × Y) // IsSLataRelation X.str Y.str T}).2

/-- Construct a morphism in `SLataSpCat` from an SLata-relation. -/
@[expose] def homMk {X Y : SLataSpCat.{u}} (T : Set (X × Y))
    (hT : IsSLataRelation X.str Y.str T) : X ⟶ Y :=
  show {R : Set (X × Y) // IsSLataRelation X.str Y.str R} from ⟨T, hT⟩

/-- Extensionality for morphisms in `SLataSpCat` via `homRel`. -/
@[ext] theorem hom_ext {X Y : SLataSpCat.{u}} {R T : X ⟶ Y} (h : homRel R = homRel T) : R = T :=
  Subtype.ext h

@[simp] theorem id_rel (X : SLataSpCat.{u}) : homRel (𝟙 X) = Order.dualSpecRel X := by rfl
@[simp] theorem comp_rel {X Y Z : SLataSpCat.{u}} (R : X ⟶ Y) (T : Y ⟶ Z) :
    homRel (R ≫ T) = Order.meetRelComp Z.str.toSSpace (homRel T) (homRel R) := by rfl
@[simp] theorem homRel_homMk {X Y : SLataSpCat.{u}} (T : Set (X × Y))
    (hT : IsSLataRelation X.str Y.str T) : homRel (homMk T hT) = T := by rfl
theorem homMk_homRel {X Y : SLataSpCat.{u}} (R : X ⟶ Y) :
    homMk (homRel R) (hom_isSLataRelation R) = R := by rfl

end SLataSpCat

/-! ### Unit, counit, and categorical dual equivalence `SLataCatᵒᵖ ≌ SLataSpCat` -/

private lemma dualSLataSpace_modalOp_beta {A : Type*} [SemilatticeInf A] [OrderTop A]
    {S : Order.SSpace (Order.SemilatticeSpectrum A)}
    (hS : S = Order.SemilatticeSpectrum.dualSSpace A)
    {R : Set (Order.SemilatticeSpectrum A × Set (Order.SemilatticeSpectrum A))}
    {f : A → A} (hf : Monotone f) (hR : R = Order.dualMultirel f) (a : A) :
    Order.modalOp S.subbase R
        ((Order.SemilatticeSpectrum.betaOrderIso A a :
          (Order.SemilatticeSpectrum.dualSSpace A).DualSemilattice) :
          Set (Order.SemilatticeSpectrum A)) =
      Order.SemilatticeSpectrum.beta (f a) := by
  subst hS hR
  rw [Order.SemilatticeSpectrum.coe_betaOrderIso_apply,
    Order.SemilatticeSpectrum.dualSSpace_subbase]
  exact Order.modalOp_dualMultirel_beta hf a

/-- Canonical SLata isomorphism `L ≃ L.dualSLataSpace.dualSLata` induced by `beta`. -/
noncomputable def SLata.betaEquiv {A : Type u} [SemilatticeInf A] [OrderTop A] (L : SLata A) :
    SLataEquiv L L.dualSLataSpace.dualSLata where
  toRelIso := Order.SemilatticeSpectrum.betaOrderIso A
  map_i' a := Subtype.ext <| (Order.SemilatticeSpectrum.coe_betaOrderIso_apply A (L.i a)).trans
    ((L.dualSLataSpace.coe_dualSLata_i _).trans
      (dualSLataSpace_modalOp_beta L.dualSLataSpace_toSSpace L.monotone_i
        L.dualSLataSpace_relI a)).symm
  map_d' a := Subtype.ext <| (Order.SemilatticeSpectrum.coe_betaOrderIso_apply A (L.d a)).trans
    ((L.dualSLataSpace.coe_dualSLata_d _).trans
      (dualSLataSpace_modalOp_beta L.dualSLataSpace_toSSpace L.monotone_d
        L.dualSLataSpace_relD a)).symm

@[simp] theorem SLata.coe_betaEquiv_apply {A : Type u} [SemilatticeInf A] [OrderTop A]
    (L : SLata A) (a : A) :
    ((L.betaEquiv a : (Order.SemilatticeSpectrum.dualSSpace A).DualSemilattice) :
      Set (Order.SemilatticeSpectrum A)) = Order.SemilatticeSpectrum.beta a :=
  Order.SemilatticeSpectrum.coe_betaOrderIso_apply A a

/-- Unit isomorphism `L ≃ L.dualSLataSpace.dualSLata` via `beta`. -/
noncomputable def prop_3_3 {A : Type u} [SemilatticeInf A] [OrderTop A] (L : SLata A) :
    SLataEquiv L L.dualSLataSpace.dualSLata := L.betaEquiv

/-- An `InfTopHom` commutes with `i` and `d` iff its dual relation `Order.dualHomRel h` is an
SLata-relation between the dual SLata-spaces. -/
theorem slataHom_iff_isSLataRelation_dualHomRel {A₁ A₂ : Type*}
    [SemilatticeInf A₁] [OrderTop A₁] [SemilatticeInf A₂] [OrderTop A₂]
    (L₁ : SLata A₁) (L₂ : SLata A₂) (h : InfTopHom A₁ A₂) :
    ((∀ a : A₁, h (L₁.i a) = L₂.i (h a)) ∧ (∀ a : A₁, h (L₁.d a) = L₂.d (h a))) ↔
      IsSLataRelation L₂.dualSLataSpace L₁.dualSLataSpace (Order.dualHomRel h) :=
  and_congr
    (Order.monotoneSemilatticeHom_iff_isMonotoneMeetRelation_dualHomRel
      ⟨L₁.i, L₁.monotone_i⟩ ⟨L₂.i, L₂.monotone_i⟩ h)
    (Order.monotoneSemilatticeHom_iff_isMonotoneMeetRelation_dualHomRel
      ⟨L₁.d, L₁.monotone_d⟩ ⟨L₂.d, L₂.monotone_d⟩ h)

theorem dualHomRel_id {A : Type u} [SemilatticeInf A] [OrderTop A] (L : SLata A) :
    Order.dualHomRel (SLataHom.id L).toInfTopHom =
      Order.dualSpecRel (Order.SemilatticeSpectrum A) := by
  have hid : (SLataHom.id L).toInfTopHom = InfTopHom.id A := InfTopHom.ext fun a ↦ by simp
  rw [hid]; exact Order.dualHomRel_id A

theorem dualHomRel_comp {A₁ A₂ A₃ : Type*} [SemilatticeInf A₁] [OrderTop A₁]
    [SemilatticeInf A₂] [OrderTop A₂] [SemilatticeInf A₃] [OrderTop A₃]
    {L₁ : SLata A₁} {L₂ : SLata A₂} {L₃ : SLata A₃}
    (g : SLataHom L₂ L₃) (f : SLataHom L₁ L₂) :
    Order.dualHomRel (g.comp f).toInfTopHom =
      Order.meetRelComp (Order.SemilatticeSpectrum.dualSSpace A₁)
        (Order.dualHomRel f.toInfTopHom) (Order.dualHomRel g.toInfTopHom) := by
  have hcomp : (g.comp f).toInfTopHom = g.toInfTopHom.comp f.toInfTopHom :=
    InfTopHom.ext fun a ↦ by simp
  rw [hcomp]; exact Order.dualHomRel_comp g.toInfTopHom f.toInfTopHom

/-- The counit meet-relation `Order.counitMeetRel M.toSSpace` is an SLata-relation. -/
theorem isSLataRelation_counitMeetRel {X : Type u} [TopologicalSpace X] (M : SLataSpace X) :
    IsSLataRelation M.dualSLata.dualSLataSpace M (Order.counitMeetRel M.toSSpace) := by
  refine isSLataRelation_iff.mpr
    ⟨Order.isMonotoneMeetRelation_iff.mpr ⟨Order.isMeetRelation_counitMeetRel M.toSSpace,
      fun U hU ↦ ?_⟩,
     Order.isMonotoneMeetRelation_iff.mpr ⟨Order.isMeetRelation_counitMeetRel M.toSSpace,
      fun U hU ↦ ?_⟩⟩
  · let u : M.toSSpace.DualSemilattice := ⟨U, hU⟩
    simp only [SLataSpace.toMSpaceI_toSSpace, SLataSpace.toMSpaceI_rel,
      SLata.dualSLataSpace_toSSpace, Order.SemilatticeSpectrum.dualSSpace_subbase,
      SLata.dualSLataSpace_relI]
    rw [Order.boxOp_counitMeetRel M.toSSpace u,
      Order.modalOp_dualMultirel_beta M.dualSLata.monotone_i u]
    exact Order.boxOp_counitMeetRel M.toSSpace (M.dualSLata.i u)
  · let u : M.toSSpace.DualSemilattice := ⟨U, hU⟩
    simp only [SLataSpace.toMSpaceD_toSSpace, SLataSpace.toMSpaceD_rel,
      SLata.dualSLataSpace_toSSpace, Order.SemilatticeSpectrum.dualSSpace_subbase,
      SLata.dualSLataSpace_relD]
    rw [Order.boxOp_counitMeetRel M.toSSpace u,
      Order.modalOp_dualMultirel_beta M.dualSLata.monotone_d u]
    exact Order.boxOp_counitMeetRel M.toSSpace (M.dualSLata.d u)

/-- The inverse counit meet-relation `Order.counitMeetRelInv M.toSSpace` is an SLata-relation. -/
theorem isSLataRelation_counitMeetRelInv {X : Type u} [TopologicalSpace X] (M : SLataSpace X) :
    IsSLataRelation M M.dualSLata.dualSLataSpace (Order.counitMeetRelInv M.toSSpace) := by
  refine isSLataRelation_iff.mpr
    ⟨Order.isMonotoneMeetRelation_iff.mpr ⟨Order.isMeetRelation_counitMeetRelInv M.toSSpace,
      fun V hV ↦ ?_⟩,
     Order.isMonotoneMeetRelation_iff.mpr ⟨Order.isMeetRelation_counitMeetRelInv M.toSSpace,
      fun V hV ↦ ?_⟩⟩
  · simp only [SLataSpace.toMSpaceI_toSSpace, SLataSpace.toMSpaceI_rel,
      SLata.dualSLataSpace_toSSpace, Order.SemilatticeSpectrum.dualSSpace_subbase,
      SLata.dualSLataSpace_relI] at hV ⊢
    obtain ⟨u, rfl⟩ := Order.SemilatticeSpectrum.mem_subbasicCompls_subbasicOpens_iff.mp hV
    rw [Order.modalOp_dualMultirel_beta M.dualSLata.monotone_i u,
      Order.boxOp_counitMeetRelInv M.toSSpace (M.dualSLata.i u),
      Order.boxOp_counitMeetRelInv M.toSSpace u, M.coe_dualSLata_i]
  · simp only [SLataSpace.toMSpaceD_toSSpace, SLataSpace.toMSpaceD_rel,
      SLata.dualSLataSpace_toSSpace, Order.SemilatticeSpectrum.dualSSpace_subbase,
      SLata.dualSLataSpace_relD] at hV ⊢
    obtain ⟨u, rfl⟩ := Order.SemilatticeSpectrum.mem_subbasicCompls_subbasicOpens_iff.mp hV
    rw [Order.modalOp_dualMultirel_beta M.dualSLata.monotone_d u,
      Order.boxOp_counitMeetRelInv M.toSSpace (M.dualSLata.d u),
      Order.boxOp_counitMeetRelInv M.toSSpace u, M.coe_dualSLata_d]

/-- Counit isomorphism in `SLataSpCat` between `M.dualSLata.dualSLataSpace` and `M`. -/
def prop_3_4 {X : Type u} [TopologicalSpace X] (M : SLataSpace X) :
    SLataSpCat.of (Order.SemilatticeSpectrum M.toSSpace.DualSemilattice)
      M.dualSLata.dualSLataSpace ≅ SLataSpCat.of X M where
  hom := SLataSpCat.homMk (Order.counitMeetRel M.toSSpace) (isSLataRelation_counitMeetRel M)
  inv := SLataSpCat.homMk (Order.counitMeetRelInv M.toSSpace) (isSLataRelation_counitMeetRelInv M)
  hom_inv_id := SLataSpCat.hom_ext (by
    rw [SLataSpCat.comp_rel, SLataSpCat.id_rel]; dsimp only [SLataSpCat.homRel, SLataSpCat.homMk]
    exact Order.counitMeetRelInv_comp M.toSSpace)
  inv_hom_id := SLataSpCat.hom_ext (by
    rw [SLataSpCat.comp_rel, SLataSpCat.id_rel]; dsimp only [SLataSpCat.homRel, SLataSpCat.homMk]
    exact Order.counitMeetRel_comp_inv M.toSSpace)

private lemma slataCat_hom_eq_of_toHom {X Y : SLataCat.{u}} {f g : X ⟶ Y}
    (h : SLataCat.toHom f = SLataCat.toHom g) : f = g := by
  rw [← SLataCat.ofHom_toHom f, ← SLataCat.ofHom_toHom g, h]

/-- Contravariant spectral functor `SLataCat.{u}ᵒᵖ ⥤ SLataSpCat.{u}` sending `L` to
`L.dualSLataSpace` and `h` to `Order.dualHomRel h.toInfTopHom`. -/
def SLataCat.toSLataSpCat : SLataCat.{u}ᵒᵖ ⥤ SLataSpCat.{u} where
  obj A := SLataSpCat.of (Order.SemilatticeSpectrum A.unop) A.unop.str.dualSLataSpace
  map h := SLataSpCat.homMk (Order.dualHomRel (SLataCat.toHom h.unop).toInfTopHom)
    ((slataHom_iff_isSLataRelation_dualHomRel _ _ (SLataCat.toHom h.unop).toInfTopHom).mp
      ⟨(SLataCat.toHom h.unop).map_i, (SLataCat.toHom h.unop).map_d⟩)
  map_id A := SLataSpCat.hom_ext (by
    rw [SLataSpCat.id_rel]; dsimp only [SLataSpCat.homRel, SLataSpCat.homMk]
    rw [CategoryTheory.unop_id, SLataCat.toHom_id]; exact dualHomRel_id A.unop.str)
  map_comp f g := SLataSpCat.hom_ext (by
    rw [SLataSpCat.comp_rel]; dsimp only [SLataSpCat.homRel, SLataSpCat.homMk]
    rw [CategoryTheory.unop_comp, SLataCat.toHom_comp]
    exact dualHomRel_comp (SLataCat.toHom f.unop) (SLataCat.toHom g.unop))

/-- Contravariant functor `SLataSpCat.{u} ⥤ SLataCat.{u}ᵒᵖ` sending `X` to `X.str.dualSLata`
and `T` to `boxHom T`. -/
def SLataSpCat.toSLataCat : SLataSpCat.{u} ⥤ SLataCat.{u}ᵒᵖ where
  obj X := Opposite.op (SLataCat.of X.str.toSSpace.DualSemilattice X.str.dualSLata)
  map T := Quiver.Hom.op (SLataCat.ofHom (SLataSpCat.hom_isSLataRelation T).boxHom)
  map_id X := Quiver.Hom.unop_inj (by
    rw [CategoryTheory.unop_id, Quiver.Hom.unop_op, ← SLataCat.ofHom_id]
    exact congrArg SLataCat.ofHom (SLataHom.ext fun U ↦ Subtype.ext <| by
      let U' : X.str.toSSpace.DualSemilattice := U
      have h1 : (((SLataSpCat.hom_isSLataRelation (𝟙 X)).boxHom U' :
          X.str.toSSpace.DualSemilattice) : Set X) = Order.boxOp (Order.dualSpecRel X) U' := by
        rw [IsSLataRelation.coe_boxHom_apply, SLataSpCat.id_rel]
      rw [SLataHom.id_apply]; exact h1.trans (Order.boxOp_dualSpecRel X.str.toSSpace U'.2)))
  map_comp {X Y Z} R T := Quiver.Hom.unop_inj (by
    rw [CategoryTheory.unop_comp, Quiver.Hom.unop_op, Quiver.Hom.unop_op,
      Quiver.Hom.unop_op, ← SLataCat.ofHom_comp]
    exact congrArg SLataCat.ofHom (SLataHom.ext fun U ↦ Subtype.ext <| by
      let U' : Z.str.toSSpace.DualSemilattice := U
      have h1 : (((SLataSpCat.hom_isSLataRelation (R ≫ T)).boxHom U' :
          X.str.toSSpace.DualSemilattice) : Set X) = Order.boxOp
            (Order.meetRelComp Z.str.toSSpace (SLataSpCat.homRel T) (SLataSpCat.homRel R)) U' := by
        rw [IsSLataRelation.coe_boxHom_apply, SLataSpCat.comp_rel]
      have h2 : (((SLataSpCat.hom_isSLataRelation R).boxHom
          ((SLataSpCat.hom_isSLataRelation T).boxHom U') :
          X.str.toSSpace.DualSemilattice) : Set X) =
          Order.boxOp (SLataSpCat.homRel R) (Order.boxOp (SLataSpCat.homRel T) U') := by
        rw [IsSLataRelation.coe_boxHom_apply, IsSLataRelation.coe_boxHom_apply]
      rw [SLataHom.comp_apply]
      exact h1.trans ((Order.boxOp_meetRelComp Z.str.toSSpace (SLataSpCat.homRel T)
        (SLataSpCat.homRel R) U'.2).trans h2.symm)))

/-- Unit natural isomorphism `𝟭 SLataCatᵒᵖ ≅ toSLataSpCat ⋙ toSLataCat` induced by
`SLata.betaEquiv`. -/
noncomputable def slataDualityUnit :
    𝟭 SLataCat.{u}ᵒᵖ ≅ SLataCat.toSLataSpCat.{u} ⋙ SLataSpCat.toSLataCat.{u} :=
  NatIso.ofComponents
    (fun A ↦ (SLataCat.Iso.mk (X := A.unop)
      (Y := SLataCat.of _ A.unop.str.dualSLataSpace.dualSLata)
      A.unop.str.betaEquiv).op.symm)
    fun {A B} h ↦ Quiver.Hom.unop_inj (slataCat_hom_eq_of_toHom (by
      dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
        SLataCat.toSLataSpCat, SLataSpCat.toSLataCat, SLataSpCat.of, Opposite.unop_op]
      simp only [CategoryTheory.unop_comp, Iso.symm_hom, Iso.op_inv, SLataCat.Iso.mk_inv,
        Quiver.Hom.unop_op, SLataCat.toHom_comp, SLataCat.toHom_ofHom]
      exact SLataHom.ext fun U ↦ by
        let f : SLataHom B.unop.str A.unop.str := SLataCat.toHom h.unop
        rw [SLataHom.comp_apply, SLataHom.comp_apply, SLataEquiv.toSLataHom_apply,
          SLataEquiv.toSLataHom_apply]
        apply Order.SemilatticeSpectrum.beta_injective
        rw [← SLataHom.coe_toInfTopHom f, ← Order.boxOp_dualHomRel_beta,
          ← SLata.coe_betaEquiv_apply B.unop.str, SLataEquiv.apply_symm_apply,
          ← SLata.coe_betaEquiv_apply A.unop.str, SLataEquiv.apply_symm_apply]
        exact (IsSLataRelation.coe_boxHom_apply _ U).symm))

/-- Counit natural isomorphism `toSLataCat ⋙ toSLataSpCat ≅ 𝟭 SLataSpCat` induced by
`Order.counitMeetRel`. -/
def slataDualityCounit :
    SLataSpCat.toSLataCat.{u} ⋙ SLataCat.toSLataSpCat.{u} ≅ 𝟭 SLataSpCat.{u} :=
  NatIso.ofComponents (fun X ↦ prop_3_4 X.str) fun {X Y} T ↦ SLataSpCat.hom_ext (by
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
      SLataCat.toSLataSpCat, SLataSpCat.toSLataCat, SLataSpCat.of, prop_3_4, Quiver.Hom.unop_op]
    rw [SLataSpCat.comp_rel, SLataSpCat.comp_rel, SLataSpCat.homRel_homMk,
      SLataSpCat.homRel_homMk, SLataSpCat.homRel_homMk, SLataCat.toHom_ofHom]
    exact ((Order.isMeetRelation_counitMeetRel Y.str.toSSpace).comp
      (Order.isMeetRelation_dualHomRel
        (SLataSpCat.hom_isSLataRelation T).boxHom.toInfTopHom)).ext
      ((SLataSpCat.hom_isSLataRelation T).isMeetRelation.comp
        (Order.isMeetRelation_counitMeetRel X.str.toSSpace))
      (InfTopHom.ext fun U ↦ Subtype.ext <| by
        let U' : Y.str.toSSpace.DualSemilattice := U
        rw [Order.IsMeetRelation.coe_boxHom_apply, Order.IsMeetRelation.coe_boxHom_apply,
          Order.boxOp_meetRelComp _ _ _ U'.2, Order.boxOp_meetRelComp _ _ _ U'.2,
          Order.boxOp_counitMeetRel, Order.boxOp_dualHomRel_beta, SLataHom.coe_toInfTopHom,
          ← IsSLataRelation.coe_boxHom_apply (SLataSpCat.hom_isSLataRelation T) U',
          Order.boxOp_counitMeetRel]))

/-- Categorical dual equivalence `SLataCat.{u}ᵒᵖ ≌ SLataSpCat.{u}` between SLatas and
SLata-spaces. -/
noncomputable def slataDuality : SLataCat.{u}ᵒᵖ ≌ SLataSpCat.{u} :=
  CategoryTheory.Equivalence.mk SLataCat.toSLataSpCat SLataSpCat.toSLataCat
    slataDualityUnit slataDualityCounit

/-- Categorical dual equivalence between `SLataCat` and `SLataSpCat`. -/
noncomputable def theorem_3_1 : SLataCat.{u}ᵒᵖ ≌ SLataSpCat.{u} := slataDuality

/-! ### Bijective transport of SLata-spaces -/

/-- A subbase-preserving bijection `e : X₁ ≃ X₂` preserving `relI` and `relD` induces an
SLata-relation `Order.bijectiveMeetRel e`. -/
theorem isSLataRelation_bijectiveMeetRel {X₁ : Type u} {X₂ : Type v}
    [TopologicalSpace X₁] [TopologicalSpace X₂] (M₁ : SLataSpace X₁) (M₂ : SLataSpace X₂)
    (e : X₁ ≃ X₂) (hK : M₂.toSSpace.subbase = (fun V ↦ e '' V) '' M₁.toSSpace.subbase)
    (hI : ∀ x Z, Z ∈ Order.subbasicIntersections M₁.toSSpace.subbase →
      ((x, Z) ∈ M₁.relI ↔ (e x, e '' Z) ∈ M₂.relI))
    (hD : ∀ x Z, Z ∈ Order.subbasicIntersections M₁.toSSpace.subbase →
      ((x, Z) ∈ M₁.relD ↔ (e x, e '' Z) ∈ M₂.relD)) :
    IsSLataRelation M₁ M₂ (Order.bijectiveMeetRel e) :=
  isSLataRelation_iff.mpr
    ⟨Order.isMonotoneMeetRelation_bijectiveMeetRel M₁.toMSpaceI M₂.toMSpaceI e hK hI,
     Order.isMonotoneMeetRelation_bijectiveMeetRel M₁.toMSpaceD M₂.toMSpaceD e hK hD⟩

/-- Symmetric direction of `isSLataRelation_bijectiveMeetRel` for `e.symm`. -/
theorem isSLataRelation_bijectiveMeetRel_symm {X₁ : Type u} {X₂ : Type v}
    [TopologicalSpace X₁] [TopologicalSpace X₂] (M₁ : SLataSpace X₁) (M₂ : SLataSpace X₂)
    (e : X₁ ≃ X₂) (hK : M₂.toSSpace.subbase = (fun V ↦ e '' V) '' M₁.toSSpace.subbase)
    (hI : ∀ x Z, Z ∈ Order.subbasicIntersections M₁.toSSpace.subbase →
      ((x, Z) ∈ M₁.relI ↔ (e x, e '' Z) ∈ M₂.relI))
    (hD : ∀ x Z, Z ∈ Order.subbasicIntersections M₁.toSSpace.subbase →
      ((x, Z) ∈ M₁.relD ↔ (e x, e '' Z) ∈ M₂.relD)) :
    IsSLataRelation M₂ M₁ (Order.bijectiveMeetRel e.symm) :=
  isSLataRelation_iff.mpr
    ⟨Order.isMonotoneMeetRelation_bijectiveMeetRel_symm M₁.toMSpaceI M₂.toMSpaceI e hK hI,
     Order.isMonotoneMeetRelation_bijectiveMeetRel_symm M₁.toMSpaceD M₂.toMSpaceD e hK hD⟩

/-- Categorical isomorphism in `SLataSpCat` induced by a subbase- and relation-preserving
bijection `e : X₁ ≃ X₂`. -/
noncomputable def SLataSpace.isoOfBijective {X₁ X₂ : Type u} [TopologicalSpace X₁]
    [TopologicalSpace X₂] (M₁ : SLataSpace X₁) (M₂ : SLataSpace X₂) (e : X₁ ≃ X₂)
    (hK : M₂.toSSpace.subbase = (fun V ↦ e '' V) '' M₁.toSSpace.subbase)
    (hI : ∀ x Z, Z ∈ Order.subbasicIntersections M₁.toSSpace.subbase →
      ((x, Z) ∈ M₁.relI ↔ (e x, e '' Z) ∈ M₂.relI))
    (hD : ∀ x Z, Z ∈ Order.subbasicIntersections M₁.toSSpace.subbase →
      ((x, Z) ∈ M₁.relD ↔ (e x, e '' Z) ∈ M₂.relD)) :
    SLataSpCat.of X₁ M₁ ≅ SLataSpCat.of X₂ M₂ where
  hom := SLataSpCat.homMk (Order.bijectiveMeetRel e)
    (isSLataRelation_bijectiveMeetRel M₁ M₂ e hK hI hD)
  inv := SLataSpCat.homMk (Order.bijectiveMeetRel e.symm)
    (isSLataRelation_bijectiveMeetRel_symm M₁ M₂ e hK hI hD)
  hom_inv_id := SLataSpCat.hom_ext (by
    rw [SLataSpCat.comp_rel, SLataSpCat.id_rel]; dsimp only [SLataSpCat.homRel, SLataSpCat.homMk]
    exact Order.bijectiveMeetRel_comp_symm M₁.toSSpace M₂.toSSpace e hK)
  inv_hom_id := SLataSpCat.hom_ext (by
    rw [SLataSpCat.comp_rel, SLataSpCat.id_rel]; dsimp only [SLataSpCat.homRel, SLataSpCat.homMk]
    exact Order.symm_comp_bijectiveMeetRel M₁.toSSpace M₂.toSSpace e hK)

/-- Isomorphism of SLata-spaces induced by a subbase- and relation-preserving bijection. -/
noncomputable def lemma_3_1 {X₁ X₂ : Type u} [TopologicalSpace X₁] [TopologicalSpace X₂]
    (M₁ : SLataSpace X₁) (M₂ : SLataSpace X₂) (h : X₁ ≃ X₂)
    (hK : M₂.toSSpace.subbase = (fun V ↦ h '' V) '' M₁.toSSpace.subbase)
    (hI : ∀ x Z, Z ∈ Order.subbasicIntersections M₁.toSSpace.subbase →
      ((x, Z) ∈ M₁.relI ↔ (h x, h '' Z) ∈ M₂.relI))
    (hD : ∀ x Z, Z ∈ Order.subbasicIntersections M₁.toSSpace.subbase →
      ((x, Z) ∈ M₁.relD ↔ (h x, h '' Z) ∈ M₂.relD)) :
    SLataSpCat.of X₁ M₁ ≅ SLataSpCat.of X₂ M₂ :=
  SLataSpace.isoOfBijective M₁ M₂ h hK hI hD

private lemma preimage_mem_subbasicIntersections_iff' {X₁ X₂ : Type*} (e : X₁ ≃ X₂)
    {K₁ : Set (Set X₁)} {K₂ : Set (Set X₂)} (hK : K₂ = (fun V ↦ e '' V) '' K₁) {Z : Set X₂} :
    e ⁻¹' Z ∈ Order.subbasicIntersections K₁ ↔ Z ∈ Order.subbasicIntersections K₂ := by
  simp only [Order.mem_subbasicIntersections_iff]
  refine ⟨fun ⟨𝒜₁, h𝒜₁, hZ⟩ ↦ ⟨(fun V ↦ e '' V) '' 𝒜₁, hK ▸ Set.image_mono h𝒜₁, ?_⟩,
    fun ⟨𝒜₂, h𝒜₂, hZ⟩ ↦ ⟨(fun W ↦ e ⁻¹' W) '' 𝒜₂, ?_, by ext x; simp [hZ]⟩⟩
  · ext y; have hy : e.symm y ∈ e ⁻¹' Z ↔ y ∈ Z := by simp
    rw [← hy, hZ]
    simp only [Set.mem_sInter, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    exact forall₂_congr fun V _ ↦ ⟨fun hV ↦ ⟨e.symm y, hV, e.apply_symm_apply y⟩,
      fun ⟨x, hxV, hxy⟩ ↦ by rwa [← e.symm_apply_eq.mpr hxy.symm] at hxV⟩
  · rintro _ ⟨W, hW, rfl⟩; obtain ⟨V, hV, rfl⟩ := hK ▸ h𝒜₂ hW
    simpa [Set.preimage_image_eq _ e.injective] using hV

private lemma preimage_mem_subbasicCompls_iff' {X₁ X₂ : Type*} (e : X₁ ≃ X₂)
    {K₁ : Set (Set X₁)} {K₂ : Set (Set X₂)} (hK : K₂ = (fun V ↦ e '' V) '' K₁) {U : Set X₂} :
    e ⁻¹' U ∈ Order.subbasicCompls K₁ ↔ U ∈ Order.subbasicCompls K₂ := by
  rw [Order.mem_subbasicCompls_iff, Order.mem_subbasicCompls_iff, hK]
  refine ⟨fun hV ↦ ⟨e ⁻¹' Uᶜ, hV, Set.image_preimage_eq _ e.surjective⟩,
    fun ⟨V, hV, hVU⟩ ↦ ?_⟩
  rw [← Set.preimage_compl, ← hVU, Set.preimage_image_eq _ e.injective]; exact hV

private lemma preimage_mem_hitSubbasicIntersections_iff' {X₁ X₂ : Type*} (e : X₁ ≃ X₂)
    {K₁ : Set (Set X₁)} {K₂ : Set (Set X₂)} (hK : K₂ = (fun V ↦ e '' V) '' K₁) {U Z : Set X₂} :
    e ⁻¹' Z ∈ Order.hitSubbasicIntersections K₁ (e ⁻¹' U) ↔
      Z ∈ Order.hitSubbasicIntersections K₂ U := by
  simp only [Order.mem_hitSubbasicIntersections_iff, preimage_mem_subbasicIntersections_iff' e hK]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨x, hxZ, hxU⟩ ↦ ⟨e x, hxZ, hxU⟩, fun ⟨y, hyZ, hyU⟩ ↦ ⟨e.symm y, by simpa, by simpa⟩⟩

/-- Transport of `IsSLataSpace` from an SLata-space `M₁` onto an $mS$-space `T_space` along a
subbase- and `I`-preserving bijection `e : X₁ ≃ X₂`. -/
theorem isSLataSpace_ofBijectiveMSpace {X₁ : Type u} {X₂ : Type v}
    [TopologicalSpace X₁] [TopologicalSpace X₂] (M₁ : SLataSpace X₁) (T_space : Order.MSpace X₂)
    (e : X₁ ≃ X₂) (hK : T_space.toSSpace.subbase = (fun V ↦ e '' V) '' M₁.toSSpace.subbase)
    (hI : ∀ x Z, Z ∈ Order.subbasicIntersections M₁.toSSpace.subbase →
      ((x, Z) ∈ M₁.relI ↔ (e x, e '' Z) ∈ T_space.rel)) :
    IsSLataSpace T_space.toSSpace T_space.rel
      {p : X₂ × Set X₂ | (e.symm p.1, e ⁻¹' p.2) ∈ M₁.relD} := by
  let T₂ : Set (X₂ × Set X₂) := {p | (e.symm p.1, e ⁻¹' p.2) ∈ M₁.relD}
  have hT₂ : Order.IsMSpace T_space.toSSpace T₂ := by
    have hK' : T_space.toSSpace.subbase = (fun V ↦ e '' V) '' M₁.toMSpaceD.toSSpace.subbase := hK
    have hbij := Order.IsMSpace.ofBijective M₁.toMSpaceD e T_space.toSSpace.subbase
      T_space.toSSpace.eq_generateFrom hK'
    rw [Order.isMSpace_iff, Order.SSpace.ofBijective_subbase] at hbij
    exact Order.isMSpace_iff.mpr hbij
  have hT_ms := Order.isMSpace_iff.mp T_space.isMSpace
  have hM₁_ms := Order.isMSpace_iff.mp M₁.isMSpaceI
  have hSL₁ := isSLataSpace_iff.mp M₁.isSLataSpace
  refine isSLataSpace_iff.mpr ⟨T_space.isMSpace, hT₂, fun U hU y hy W hW ↦ ?_, fun U hU y hy ↦ ?_⟩
  · have hU₁ := (preimage_mem_subbasicCompls_iff' e hK).mpr hU
    obtain ⟨w, hwW, hwI⟩ := hSL₁.2.2.1 (e ⁻¹' U) hU₁ (e.symm y) (by simpa using hy) (e ⁻¹' W) hW
    refine ⟨e w, hwW, fun V₂ hV₂ ↦ ?_⟩
    have hV₁Z := (preimage_mem_subbasicIntersections_iff' e hK).mpr (hT_ms.1 hV₂)
    have hV₁ := (hI w (e ⁻¹' V₂) hV₁Z).mpr (by rwa [Set.image_preimage_eq _ e.surjective])
    exact (preimage_mem_hitSubbasicIntersections_iff' e hK).mp (hwI (e ⁻¹' V₂) hV₁)
  · have hU₁ := (preimage_mem_subbasicCompls_iff' e hK).mpr hU
    suffices hmem : e.symm y ∈ e ⁻¹' U by simpa using hmem
    refine hSL₁.2.2.2 (e ⁻¹' U) hU₁ (e.symm y) fun Z hZ ↦ ?_
    have heZ : (y, e '' Z) ∈ T_space.rel := by
      have htmp := (hI (e.symm y) Z (hM₁_ms.1 hZ)).mp hZ; rwa [e.apply_symm_apply] at htmp
    obtain ⟨_, ⟨w, hwZ, rfl⟩, huT₂⟩ := hy (e '' Z) heZ
    refine ⟨w, hwZ, fun V₁ hV₁ ↦ ?_⟩
    have heV₁ : (e w, e '' V₁) ∈ T₂ := by
      change (e.symm (e w), e ⁻¹' (e '' V₁)) ∈ M₁.relD
      rwa [e.symm_apply_apply, Set.preimage_image_eq _ e.injective]
    have hhit := huT₂ (e '' V₁) heV₁
    rwa [← preimage_mem_hitSubbasicIntersections_iff' e hK,
      Set.preimage_image_eq _ e.injective] at hhit

/-- Construct an `SLataSpace X₂` from an SLata-space `M₁` and an $mS$-space `T_space` along a
subbase- and `I`-preserving bijection `e : X₁ ≃ X₂`. -/
def SLataSpace.ofBijectiveMSpace {X₁ : Type u} {X₂ : Type v}
    [TopologicalSpace X₁] [TopologicalSpace X₂] (M₁ : SLataSpace X₁) (T_space : Order.MSpace X₂)
    (e : X₁ ≃ X₂) (hK : T_space.toSSpace.subbase = (fun V ↦ e '' V) '' M₁.toSSpace.subbase)
    (hI : ∀ x Z, Z ∈ Order.subbasicIntersections M₁.toSSpace.subbase →
      ((x, Z) ∈ M₁.relI ↔ (e x, e '' Z) ∈ T_space.rel)) : SLataSpace X₂ where
  toSSpace := T_space.toSSpace; relI := T_space.rel
  relD := {p : X₂ × Set X₂ | (e.symm p.1, e ⁻¹' p.2) ∈ M₁.relD}
  isSLataSpace := isSLataSpace_ofBijectiveMSpace M₁ T_space e hK hI

@[simp] theorem SLataSpace.ofBijectiveMSpace_toSSpace {X₁ : Type u} {X₂ : Type v}
    [TopologicalSpace X₁] [TopologicalSpace X₂] (M₁ : SLataSpace X₁) (T_space : Order.MSpace X₂)
    (e : X₁ ≃ X₂) (hK : T_space.toSSpace.subbase = (fun V ↦ e '' V) '' M₁.toSSpace.subbase)
    (hI : ∀ x Z, Z ∈ Order.subbasicIntersections M₁.toSSpace.subbase →
      ((x, Z) ∈ M₁.relI ↔ (e x, e '' Z) ∈ T_space.rel)) :
    (M₁.ofBijectiveMSpace T_space e hK hI).toSSpace = T_space.toSSpace := by rfl

@[simp] theorem SLataSpace.ofBijectiveMSpace_relI {X₁ : Type u} {X₂ : Type v}
    [TopologicalSpace X₁] [TopologicalSpace X₂] (M₁ : SLataSpace X₁) (T_space : Order.MSpace X₂)
    (e : X₁ ≃ X₂) (hK : T_space.toSSpace.subbase = (fun V ↦ e '' V) '' M₁.toSSpace.subbase)
    (hI : ∀ x Z, Z ∈ Order.subbasicIntersections M₁.toSSpace.subbase →
      ((x, Z) ∈ M₁.relI ↔ (e x, e '' Z) ∈ T_space.rel)) :
    (M₁.ofBijectiveMSpace T_space e hK hI).relI = T_space.rel := by rfl

@[simp] theorem SLataSpace.ofBijectiveMSpace_relD {X₁ : Type u} {X₂ : Type v}
    [TopologicalSpace X₁] [TopologicalSpace X₂] (M₁ : SLataSpace X₁) (T_space : Order.MSpace X₂)
    (e : X₁ ≃ X₂) (hK : T_space.toSSpace.subbase = (fun V ↦ e '' V) '' M₁.toSSpace.subbase)
    (hI : ∀ x Z, Z ∈ Order.subbasicIntersections M₁.toSSpace.subbase →
      ((x, Z) ∈ M₁.relI ↔ (e x, e '' Z) ∈ T_space.rel)) :
    (M₁.ofBijectiveMSpace T_space e hK hI).relD =
      {p : X₂ × Set X₂ | (e.symm p.1, e ⁻¹' p.2) ∈ M₁.relD} := by rfl

/-- Categorical isomorphism in `SLataSpCat` extending an $mS$-space isomorphism to an
SLata-space isomorphism via `Order.bijectiveMeetRel`. -/
noncomputable def lemma_3_2 {X₁ X₂ : Type u} [TopologicalSpace X₁] [TopologicalSpace X₂]
    (M₁ : SLataSpace X₁) (T_space : Order.MSpace X₂) (e : X₁ ≃ X₂)
    (hK : T_space.toSSpace.subbase = (fun V ↦ e '' V) '' M₁.toSSpace.subbase)
    (hI : ∀ x Z, Z ∈ Order.subbasicIntersections M₁.toSSpace.subbase →
      ((x, Z) ∈ M₁.relI ↔ (e x, e '' Z) ∈ T_space.rel)) :
    SLataSpCat.of X₁ M₁ ≅ SLataSpCat.of X₂ (M₁.ofBijectiveMSpace T_space e hK hI) :=
  SLataSpace.isoOfBijective M₁ (M₁.ofBijectiveMSpace T_space e hK hI) e hK hI fun x Z _ ↦ by
    change (x, Z) ∈ M₁.relD ↔ (e.symm (e x), e ⁻¹' (e '' Z)) ∈ M₁.relD
    rw [e.symm_apply_apply, Set.preimage_image_eq _ e.injective]

/-- Non-vacuity witness: `SLataSpCat.{0}` contains an SLata-space with nonempty carrier. -/
theorem exists_nonempty_slataSpace : ∃ X : SLataSpCat.{0}, Nonempty X :=
  ⟨SLataSpCat.of (Order.SemilatticeSpectrum Bool) (idSLata Bool).dualSLataSpace,
    Order.nonempty_semilatticeSpectrum_bool⟩

end Papers.arxiv_2412_02063
