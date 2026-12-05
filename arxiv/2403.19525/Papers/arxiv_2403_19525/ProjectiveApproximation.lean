module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Mojtahedi, Konstantinos
   Papafilippou, "Projectivity meets Uniform Post-Interpolant: Classical and Intuitionistic
   Logic", arXiv:2403.19525, https://arxiv.org/abs/2403.19525. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19525.Admissibility
public import Papers.arxiv_2403_19525.Classical
public import Papers.arxiv_2403_19525.IntuitionisticKripke
public import Papers.arxiv_2403_19525.Unification
public import Papers.arxiv_2403_19525.UniformInterpolant

import Mathlib.Data.Finset.Image

/-!
# Projective Approximation, Finitary Unification, and Primality Separation for Extensions of IPC

Completion of Section 5 (`\label{sec-rel-proj-approximation}`), the Section 2–4 synthesis on
`A ↔ ⌈A⌉_par`, and the Section 6 weak-extendability and primality observations of
`arXiv:2403.19525` (`arXiv:2403.19525v1`) under standard Lean axioms:

- Exact equivalence between `par`-projectivity of `A` and standard Ghilardi projectivity of
  `A ↔ upwardApproxPar A` (in IPC) and `A ↔ upwardApproxParCPC A` (in CPC).
- Exact equivalence between class-level `B`-extendability (and `Γ`-extendability) of a formula's
  model class `{K | K.Valid A}` and formula-level `B`-extendability (`IsBExtendable`,
  `IsGammaExtendable`), together with sharpness of `1 ≤ n` on `Var ⊕ Par`
  (`not_exists_impDepth_zero_and_mod_eq_univ_par`,
  `not_exists_impDepth_zero_and_mod_eq_univ_fin1`).
- **Projective Approximation Relative to `Γ`** (`exists_finset_gammaProjective_approx`,
  `\label{par-proj-approx-general}`): over a finite atom type `Var ⊕ Par`, for every finite
  formula set `Γ` and every formula `A`, there exists a finite set `Π : Finset` of `Γ`-projective
  formulas in IPC such that `∅ ⊢_IPC (⋁ Π) → A` and `GammaAdmissibleSet Γ A ↑Π`.
- **Finitary Unification of Parametric Extensions of IPC** (`hasFinitaryUnification_ipcExt` and
  `hasFinitaryUnification_ipc`, `\label{par-proj-approx}`): over a finite atom type `Var ⊕ Par`,
  every parametric extension `ipcExt E` (`E ∈ ℒ(par)`) of intuitionistic propositional logic — and
  in particular IPC itself — has finitary unification type.
- Weak extendability (`IsWeaklyExtendable`) and prime formulas (`IsPrimeFormula`): every
  `⊤`-extendable (and more generally every weakly extendable) formula in IPC is prime, while the
  Kreisel–Putnam premise `(¬a₁) → (a₂ ∨ a₃)` for pairwise distinct atoms `a₁, a₂, a₃` is prime yet
  neither weakly extendable nor `⊤`-extendable.
- Intended-domain non-vacuity and separation witnesses on nontrivial finite `Var` and `Par`:
  `hasFinitaryUnification_and_not_unitary_ipcExt_witness` showing that `ipcExt (parAtom p)` on
  `Var = Fin 1`, `Par = Fin 1` simultaneously satisfies `HasFinitaryUnification` and
  `¬ HasUnitaryUnification` (via `p → (x ∨ ¬x)`), while `cpcExt (parAtom p)` satisfies
  `HasUnitaryUnification`.

## Main declarations

- `isParProjective_ipc_iff_isProjective_biimp_upwardApproxPar`,
  `isParProjective_cpc_iff_isProjective_biimp_upwardApproxParCPC`: equivalence of
  `par`-projectivity of `A` with projectivity of `A ↔ ⌈A⌉_par` in IPC and CPC.
- `isClassBExtendable_modelClass_iff_isBExtendable`,
  `isClassGammaExtendable_modelClass_iff_isGammaExtendable`: equivalence between class-level and
  formula-level `B`- and `Γ`-extendability across world universes.
- `not_exists_impDepth_zero_and_mod_eq_univ_par`,
  `not_exists_impDepth_zero_and_mod_eq_univ_fin1`: concrete counterexample on `Var ⊕ Par` (and on
  `Fin 1 ⊕ Fin 1`) to the unrestricted `n = 0` case of `\label{modA-downward-closed}`.
- `exists_depth_le_eProjective_interpolant`: single-pair semantic construction of a depth-`≤ n`
  `E`-projective interpolant `B_E^θ` between `E` and `A` whenever `∅ ⊢_IPC E → θ(A)`.
- `exists_finset_gammaProjective_approx`: projective approximation relative to finite `Γ`
  (`\label{par-proj-approx-general}`).
- `hasFinitaryUnification_ipcExt`, `hasFinitaryUnification_ipc`: finitary unification type of all
  parametric extensions of intuitionistic propositional logic (`\label{par-proj-approx}`).
- `IsWeaklyExtendable`, `IsPrimeFormula`, `IsBExtendable.isWeaklyExtendable`,
  `IsWeaklyExtendable.isPrimeFormula`, `IsBExtendable.isPrimeFormula`,
  `isPrimeFormula_neg_imp_or`, `not_isWeaklyExtendable_neg_imp_or`,
  `not_isBExtendable_top_neg_imp_or`: weak extendability, primality, and strict separation via
  `(¬p) → (q ∨ r)`.
- `not_hasUnitaryUnification_ipcExt_parAtom`,
  `hasFinitaryUnification_and_not_unitary_ipcExt_witness`: intended-domain non-vacuity and strict
  separation between finitary and unitary unification in `par`-extensions of IPC vs CPC.

## Source correspondence

- `aiml.tex` (`arXiv:2403.19525v1`):
  - Section 2 (`aiml.tex:1852`):
    `isParProjective_ipc_iff_isProjective_biimp_upwardApproxPar`,
    `isParProjective_cpc_iff_isProjective_biimp_upwardApproxParCPC`.
  - `\label{def-Gamma-extendable}` (`aiml.tex:2231–2232`):
    `isClassBExtendable_modelClass_iff_isBExtendable`,
    `isClassGammaExtendable_modelClass_iff_isGammaExtendable`.
  - `\label{modA-downward-closed}` (`aiml.tex:2318–2324`, `n = 0` boundary):
    `not_exists_impDepth_zero_and_mod_eq_univ_par`,
    `not_exists_impDepth_zero_and_mod_eq_univ_fin1`.
  - `\label{par-proj-approx-general}` (`aiml.tex:2327–2334`):
    `exists_finset_gammaProjective_approx`.
  - `\label{par-proj-approx}` (`aiml.tex:2391–2393`):
    `hasFinitaryUnification_ipcExt`, `hasFinitaryUnification_ipc`.
  - Section 6 Question 3 and Footnote 6 (`aiml.tex:2679–2683`):
    `IsWeaklyExtendable`, `IsPrimeFormula`, `IsBExtendable.isPrimeFormula`,
    `isPrimeFormula_neg_imp_or`, `not_isWeaklyExtendable_neg_imp_or`,
    `not_isBExtendable_top_neg_imp_or`.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2403_19525

open IntFormula

/-! ### Equivalence of `par`-Projectivity with Projectivity of `A ↔ ⌈A⌉_par` -/

section BiimpProjectivitySynthesis
variable {Var Par : Type u}

/-- In intuitionistic propositional logic, `A` is `par`-projective if and only if
`A ↔ upwardApproxPar A` is projective (`aiml.tex:1852`, `\label{lem-proj-par-proj}`, and
`\label{lem-par-proj-proj}`). -/
theorem isParProjective_ipc_iff_isProjective_biimp_upwardApproxPar
    (A : IntFormula (Var ⊕ Par)) :
    IsParProjective (∅ : Set (IntFormula (Var ⊕ Par))) A ↔
      IsProjective (∅ : Set (IntFormula (Var ⊕ Par))) (A.biimp (upwardApproxPar A)) :=
  isParProjective_ipc_iff_isProjective_biimp_of_isIntUniformPostInterpolant
    (upwardApproxPar_isIntUniformPostInterpolant A)

/-- In classical propositional logic, `A ↔ upwardApproxParCPC A` is projective for every formula
`A`, and `par`-projectivity of `A` is equivalent to projectivity of `A ↔ upwardApproxParCPC A`
(`aiml.tex:1852`, `\label{lem-proj-par-proj}`, and `\label{classical-proj-all-2}`). -/
theorem isParProjective_cpc_iff_isProjective_biimp_upwardApproxParCPC
    (A : IntFormula (Var ⊕ Par)) :
    IsParProjective (ClassicIntProvable.dneSet (Var ⊕ Par)) A ↔
      IsProjective (ClassicIntProvable.dneSet (Var ⊕ Par)) (A.biimp (upwardApproxParCPC A)) := by
  refine ⟨fun _ ↦ ?_, isParProjective_cpc_of_isProjective_biimp_upwardApproxParCPC⟩
  exact (isProjective_biimp_upwardApproxParCPC_iff_imp A).mpr
    (isProjective_classicUniformPostInterpolant_imp_canonical A)

end BiimpProjectivitySynthesis

/-! ### Equivalence of Class-Level and Formula-Level Extendability and `n = 0` Sharpness -/

section ModelClassExtendabilityBridge
variable {Var Par : Type u}

/-- Equivalence between class-level `B`-extendability of the model class `{K | K.Valid A}` (in any
world universe `Type v`) and formula-level `B`-extendability `IsBExtendable B A`
(`\label{def-Gamma-extendable}`). -/
theorem isClassBExtendable_modelClass_iff_isBExtendable (A B : IntFormula (Var ⊕ Par)) :
    IsClassBExtendable B {K : RootedKripkePoset.{u, v} (Var ⊕ Par) | K.Valid A} ↔
      IsBExtendable B A := by
  rw [isClassBExtendable_modelClass_iff_sem, isBExtendable_iff_forall_univ.{u, v}]
  refine and_congr ?_ Iff.rfl
  rw [IntProvable.imp_iff_forall_rootedKripkePoset_valid]
  refine ⟨fun h K₀ hA₀ ↦ ?_, fun h K hA ↦ ?_⟩
  · let K : RootedKripkePoset.{u, v} (Var ⊕ Par) :=
      { World := ULift.{v} K₀.World
        partialOrder := PartialOrder.lift ULift.down ULift.down_injective
        finite := Finite.of_equiv K₀.World Equiv.ulift.symm
        root := ULift.up K₀.root
        root_le' := fun w ↦ K₀.root_le w.down
        val := fun a ↦
          { carrier := {w | w.down ∈ K₀.val a}
            upper' := fun _ _ hab ha ↦ (K₀.val a).upper hab ha } }
    let e : K₀.World ≃o K.World := { toEquiv := Equiv.ulift.symm, map_rel_iff' := Iff.rfl }
    have hiso : K₀.KripkeIso K := RootedKripkePoset.kripkeIso_iff.mpr ⟨e, fun _ _ ↦ Iff.rfl⟩
    exact (hiso.valid_iff B).mpr (h K ((hiso.valid_iff A).mp hA₀))
  · obtain ⟨K₀, hiso⟩ := exists_kripkeIso_type0 K
    exact (hiso.valid_iff B).mpr (h K₀ ((hiso.valid_iff A).mp hA))

/-- Equivalence between class-level `Γ`-extendability of `{K | K.Valid A}` and formula-level
`Γ`-extendability `IsGammaExtendable Γ A`. -/
theorem isClassGammaExtendable_modelClass_iff_isGammaExtendable
    (Γ : Set (IntFormula (Var ⊕ Par))) (A : IntFormula (Var ⊕ Par)) :
    IsClassGammaExtendable Γ {K : RootedKripkePoset.{u, v} (Var ⊕ Par) | K.Valid A} ↔
      IsGammaExtendable Γ A :=
  exists_congr fun B ↦ and_congr_right fun _ ↦ isClassBExtendable_modelClass_iff_isBExtendable A B

/-- Counterexample on `Var ⊕ Par` to the unrestricted `n = 0` case of
`\label{modA-downward-closed}`: `Set.univ` is `≤_0`-downward closed yet equals `{K | K.Valid A}`
for no formula `A` of implication depth `≤ 0`. -/
theorem not_exists_impDepth_zero_and_mod_eq_univ_par :
    RootedKripkePoset.IsDownwardClosed 0
        (Set.univ : Set (RootedKripkePoset.{u, 0} (Var ⊕ Par))) ∧
      ¬ ∃ A : IntFormula (Var ⊕ Par), A.impDepth ≤ 0 ∧
        (Set.univ : Set (RootedKripkePoset.{u, 0} (Var ⊕ Par))) = {K | K.Valid A} :=
  ⟨fun _ _ _ _ ↦ trivial, RootedKripkePoset.not_exists_impDepth_zero_and_mod_eq_univ⟩

/-- Concrete instance on `Var = Fin 1`, `Par = Fin 1` (satisfying Section 5's standing finite
nonempty atom-set convention) refuting the unrestricted `n = 0` case of
`\label{modA-downward-closed}`. -/
theorem not_exists_impDepth_zero_and_mod_eq_univ_fin1 :
    RootedKripkePoset.IsDownwardClosed 0
        (Set.univ : Set (RootedKripkePoset.{0, 0} (Fin 1 ⊕ Fin 1))) ∧
      ¬ ∃ A : IntFormula (Fin 1 ⊕ Fin 1), A.impDepth ≤ 0 ∧
        (Set.univ : Set (RootedKripkePoset.{0, 0} (Fin 1 ⊕ Fin 1))) = {K | K.Valid A} :=
  not_exists_impDepth_zero_and_mod_eq_univ_par

end ModelClassExtendabilityBridge

/-! ### Projective Approximation Relative to Finite `Γ` -/

section ProjectiveApproximation
variable {Var Par : Type u}

/-- Single-pair construction in the proof of `\label{par-proj-approx-general}`: given
`[Finite (Var ⊕ Par)]`, `E ∈ ℒ(par)`, `θ` with `∅ ⊢_IPC E → θ(A)`, and `n` satisfying `1 ≤ n`,
`A.impDepth ≤ n`, and `E.impDepth < n`, there exists a formula `B` of implication depth `≤ n` that
is `E`-projective in IPC, provably implies `A`, and satisfies `∅ ⊢_IPC E → θ(B)`. -/
theorem exists_depth_le_eProjective_interpolant [Finite (Var ⊕ Par)]
    {E A : IntFormula (Var ⊕ Par)} (hE : IsParametric E)
    {θ : Var → IntFormula (Var ⊕ Par)}
    (hEθA : IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (E.imp (substApply θ A)))
    {n : ℕ} (hn1 : 1 ≤ n) (hAn : A.impDepth ≤ n) (hEn : E.impDepth < n) :
    ∃ B : IntFormula (Var ⊕ Par),
      B.impDepth ≤ n ∧
      IsEProjective (∅ : Set (IntFormula (Var ⊕ Par))) E B ∧
      IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (B.imp A) ∧
      IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (E.imp (substApply θ B)) := by
  let 𝒦 : Set (RootedKripkePoset.{u, 0} (Var ⊕ Par)) := kripkeSubstImageValid.{u, 0} θ E
  have hst𝒦 : RootedKripkePoset.IsStable 𝒦 := isStable_kripkeSubstImageValid θ E
  have hext𝒦 : IsClassBExtendable E 𝒦 := isClassBExtendable_kripkeSubstImageValid θ hE
  obtain ⟨_, hextDC⟩ := isClassBExtendable_downwardClosure hst𝒦 hext𝒦 hEn
  have hdc : RootedKripkePoset.IsDownwardClosed n (RootedKripkePoset.downwardClosure n 𝒦) :=
    RootedKripkePoset.isDownwardClosed_downwardClosure n 𝒦
  obtain ⟨B, hBdepth, hBmod⟩ := (exists_impDepth_le_and_mod_eq_iff_par hn1).mpr hdc
  have hBext : IsBExtendable E B :=
    (isClassBExtendable_modelClass_iff_isBExtendable.{u, 0} B E).mp (hBmod ▸ hextDC)
  have hBproj : IsEProjective (∅ : Set (IntFormula (Var ⊕ Par))) E B :=
    (isEProjective_ipc_iff_isBExtendable hE).mpr hBext
  have hBA : IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (B.imp A) := by
    rw [IntProvable.imp_iff_forall_rootedKripkePoset_valid]
    intro K hKB
    have hKmem : K ∈ RootedKripkePoset.downwardClosure n 𝒦 := by
      rw [hBmod]; exact hKB
    rcases hKmem with ⟨K', ⟨N, hNE, rfl⟩, hsub⟩
    have hNθA : N.Valid (substApply θ A) :=
      (IntProvable.imp_iff_forall_rootedKripkePoset_valid.mp hEθA) N hNE
    have hK'A : (kripkeSubst θ N).Valid A := (valid_kripkeSubst_iff θ N A).mpr hNθA
    exact valid_of_boundedSubBisim_of_impDepth_le hsub hAn hK'A
  have hEθB : IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (E.imp (substApply θ B)) := by
    rw [IntProvable.imp_iff_forall_rootedKripkePoset_valid]
    intro K hKE
    have hmem : kripkeSubst θ K ∈ RootedKripkePoset.downwardClosure n 𝒦 :=
      RootedKripkePoset.subset_downwardClosure n 𝒦 ⟨K, hKE, rfl⟩
    have hKB : (kripkeSubst θ K).Valid B := by
      rw [hBmod] at hmem; exact hmem
    exact (valid_kripkeSubst_iff θ K B).mp hKB
  exact ⟨B, hBdepth, hBproj, hBA, hEθB⟩

/-- **Projective Approximation Relative to `Γ`** (`\label{par-proj-approx-general}`): over a finite
atom type `Var ⊕ Par`, for every finite set of formulas `Γ` and every formula `A`, there exists a
finite set `Pset : Finset (IntFormula (Var ⊕ Par))` of `Γ`-projective formulas in IPC such that
`∅ ⊢_IPC (⋁ Pset) → A` and `GammaAdmissibleSet Γ A ↑Pset`. -/
theorem exists_finset_gammaProjective_approx [Finite (Var ⊕ Par)]
    {Γ : Set (IntFormula (Var ⊕ Par))} (hΓ : Γ.Finite)
    (A : IntFormula (Var ⊕ Par)) :
    ∃ Pset : Finset (IntFormula (Var ⊕ Par)),
      (∀ B ∈ Pset, IsGammaProjective (∅ : Set (IntFormula (Var ⊕ Par))) Γ B) ∧
      IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) ((bigOrFinset Pset).imp A) ∧
      GammaAdmissibleSet Γ A (↑Pset : Set (IntFormula (Var ⊕ Par))) := by
  classical
  have hΓpar : (parSubset Γ).Finite := hΓ.subset fun _ h ↦ h.1
  let m₁ : ℕ := hΓpar.toFinset.sup IntFormula.impDepth
  let n : ℕ := max A.impDepth m₁ + 1
  have hn1 : 1 ≤ n := Nat.succ_pos _
  have hAn : A.impDepth ≤ n := Nat.le_succ_of_le (le_max_left _ _)
  have hEn_of_mem : ∀ {E : IntFormula (Var ⊕ Par)}, E ∈ parSubset Γ → E.impDepth < n := by
    intro E hE
    have hEm₁ : E.impDepth ≤ m₁ :=
      Finset.le_sup (f := IntFormula.impDepth) ((Set.Finite.mem_toFinset hΓpar).mpr hE)
    exact Nat.lt_succ_of_le (hEm₁.trans (le_max_right _ _))
  let S : Set (IntFormula (Var ⊕ Par)) :=
    {B | B.impDepth ≤ n ∧
      IsGammaProjective (∅ : Set (IntFormula (Var ⊕ Par))) Γ B ∧
      IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (B.imp A)}
  obtain ⟨Pset, hPS, hPrep⟩ :=
    IntFormula.exists_finset_biimp_of_impDepth_le n S fun B hB ↦ hB.1
  refine ⟨Pset, ?_, ?_, ?_⟩
  · intro B hB
    exact (hPS (Finset.mem_coe.mpr hB)).2.1
  · rw [intProvable_bigOrFinset_imp_iff]
    intro B hB
    exact (hPS (Finset.mem_coe.mpr hB)).2.2
  · rw [gammaAdmissibleSet_iff]
    intro E hE θ hEθA
    obtain ⟨B₀, hB₀depth, hB₀Eproj, hB₀A, hEθB₀⟩ :=
      exists_depth_le_eProjective_interpolant hE.2 hEθA hn1 hAn (hEn_of_mem hE)
    have hB₀S : B₀ ∈ S := ⟨hB₀depth, ⟨E, hE, hB₀Eproj⟩, hB₀A⟩
    obtain ⟨B, hBP, hbi⟩ := hPrep B₀ hB₀S
    have hθbi : IntProvable (∅ : Set (IntFormula (Var ⊕ Par)))
        ((substApply θ B₀).imp (substApply θ B)) := by
      have hsub := isParamSubstClosed_empty θ hbi.and_elim_left
      rwa [substApply_imp] at hsub
    exact ⟨B, Finset.mem_coe.mpr hBP, hEθB₀.imp_trans hθbi⟩

end ProjectiveApproximation

/-! ### Finitary Unification Type of Parametric Extensions of Intuitionistic Logic -/

section FinitaryUnificationIPC
variable {Var Par : Type u}

/-- **Finitary Unification Type of Parametric Extensions of IPC** (`\label{par-proj-approx}`):
over a finite atom type `Var ⊕ Par`, for every parametric formula `E ∈ ℒ(par)`, the intuitionistic
`par`-extension `ipcExt E` has finitary unification type (`HasFinitaryUnification (ipcExt E)`). -/
theorem hasFinitaryUnification_ipcExt [Finite (Var ⊕ Par)]
    {E : IntFormula (Var ⊕ Par)} (hE : IsParametric E) :
    HasFinitaryUnification (ipcExt E) := by
  classical
  intro A _
  obtain ⟨Pset, hPproj, hPimp, hPadm⟩ :=
    exists_finset_gammaProjective_approx (Set.finite_singleton E) A
  have hBprojE : ∀ B ∈ Pset, IsEProjective (∅ : Set (IntFormula (Var ⊕ Par))) E B := by
    intro B hB
    rcases hPproj B hB with ⟨E', hE'mem, hE'proj⟩
    have hE'eq : E' = E := Set.mem_singleton_iff.mp hE'mem.1
    exact hE'eq ▸ hE'proj
  let Θ : Finset (Var → IntFormula (Var ⊕ Par)) := Pset.image ghilardiSubst
  refine ⟨(↑Θ : Set (Var → IntFormula (Var ⊕ Par))), Θ.finite_toSet, ?_, ?_⟩
  · intro θ hθ
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hθ) with ⟨B, hBP, rfl⟩
    have hBext : IsBExtendable E B :=
      (isEProjective_ipc_iff_isBExtendable hE).mp (hBprojE B hBP)
    have hghil : IsProjectiveEFier (∅ : Set (IntFormula (Var ⊕ Par))) E B (ghilardiSubst B) :=
      isProjectiveEFier_ghilardiSubst_of_isBExtendable hE hBext
    have hBA : IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (B.imp A) :=
      (intProvable_bigOrFinset_imp_iff Pset A).mp hPimp B hBP
    have hθBA : IntProvable (∅ : Set (IntFormula (Var ⊕ Par)))
        ((substApply (ghilardiSubst B) B).imp (substApply (ghilardiSubst B) A)) := by
      have hsub := isParamSubstClosed_empty (ghilardiSubst B) hBA
      rwa [substApply_imp] at hsub
    have hEθA : IntProvable (∅ : Set (IntFormula (Var ⊕ Par)))
        (E.imp (substApply (ghilardiSubst B) A)) :=
      hghil.2.and_elim_right.imp_trans hθBA
    exact intProvable_ipcExt_iff.mpr hEθA
  · intro γ hγ
    have hEγA : IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (E.imp (substApply γ A)) :=
      intProvable_ipcExt_iff.mp hγ
    have hEpar : E ∈ parSubset ({E} : Set (IntFormula (Var ⊕ Par))) :=
      ⟨Set.mem_singleton E, hE⟩
    obtain ⟨B, hBcoe, hEγB⟩ := gammaAdmissibleSet_iff.mp hPadm E hEpar γ hEγA
    have hBP : B ∈ Pset := Finset.mem_coe.mp hBcoe
    refine ⟨ghilardiSubst B, Finset.mem_coe.mpr (Finset.mem_image_of_mem ghilardiSubst hBP),
      γ, fun x ↦ ?_⟩
    have hid : IsAIdentity (∅ : Set (IntFormula (Var ⊕ Par))) B (ghilardiSubst B) :=
      isAIdentity_ghilardiSubst B
    have hγB : IntProvable (ipcExt E) (substApply γ B) := intProvable_ipcExt_iff.mpr hEγB
    have h1 : IntProvable (ipcExt E) (B.imp (((ghilardiSubst B) x).biimp (varAtom x))) :=
      (IntProvable.insert_iff.mp (hid (.inl x))).mono (Set.empty_subset _)
    have h2 : IntProvable (ipcExt E)
        ((substApply γ B).imp ((substApply γ ((ghilardiSubst B) x)).biimp (γ x))) := by
      simpa only [substApply_imp, substApply_biimp, substApply_varAtom] using
        isParamSubstClosed_ipcExt hE γ h1
    exact biimp_symm (.mp h2 hγB)

/-- Specialization to pure intuitionistic propositional logic (`∅`, via `E = .top`): over a finite
atom type `Var ⊕ Par`, IPC has finitary unification type (`HasFinitaryUnification ∅`). -/
theorem hasFinitaryUnification_ipc [Finite (Var ⊕ Par)] :
    HasFinitaryUnification (∅ : Set (IntFormula (Var ⊕ Par))) := by
  have heq : ∀ φ : IntFormula (Var ⊕ Par),
      IntProvable (ipcExt (.top : IntFormula (Var ⊕ Par))) φ ↔
        IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) φ := fun φ ↦ by
    rw [intProvable_ipcExt_iff]
    exact ⟨fun h ↦ .mp h .top, fun h ↦ .mp (.axI1 φ .top) h⟩
  have hunif : ∀ {A : IntFormula (Var ⊕ Par)} {θ : Var → IntFormula (Var ⊕ Par)},
      IsUnifier (ipcExt .top) A θ ↔ IsUnifier ∅ A θ := heq _
  have hmg : ∀ {γ θ : Var → IntFormula (Var ⊕ Par)},
      MoreGeneral (ipcExt .top) γ θ ↔ MoreGeneral ∅ γ θ :=
    exists_congr fun _ ↦ forall_congr' fun _ ↦ heq _
  intro A ⟨γ, hγ⟩
  obtain ⟨Θ, hfin, hU, hC⟩ :=
    hasFinitaryUnification_ipcExt (Var := Var) (Par := Par) isParametric_top A ⟨γ, hunif.mpr hγ⟩
  exact ⟨Θ, hfin, fun θ hθ ↦ hunif.mp (hU θ hθ), fun τ hτ ↦
    let ⟨θ, hθ, hm⟩ := hC τ (hunif.mpr hτ)
    ⟨θ, hθ, hmg.mp hm⟩⟩

end FinitaryUnificationIPC

/-! ### Intended-Domain Non-Vacuity and Strict Separation from Unitary Unification -/

section NonVacuityAndSeparation
variable {Var Par : Type u}

/-- In the intuitionistic `par`-extension `ipcExt (parAtom p)` (`p : Par`) with at least one
variable `x : Var`, unification is **not** unitary: the unifiable formula `p → (x ∨ ¬x)` admits no
singleton complete set of unifiers (contrasting sharply with `hasUnitaryUnification_cpcExt` in
classical logic). -/
theorem not_hasUnitaryUnification_ipcExt_parAtom (p : Par) (x : Var) :
    ¬ HasUnitaryUnification (ipcExt (parAtom p : IntFormula (Var ⊕ Par))) := by
  intro hunit
  let A : IntFormula (Var ⊕ Par) := (parAtom p).imp ((varAtom x).or (varAtom x).neg)
  let θ₁ : Var → IntFormula (Var ⊕ Par) := fun _ ↦ .top
  have hθ₁ : IsUnifier (ipcExt (parAtom p)) A θ₁ := by
    rw [isUnifier_def, intProvable_ipcExt_iff, substApply_imp, substApply_parAtom,
      substApply_or, substApply_neg, substApply_varAtom]
    exact .mp (.axI1 _ _) (.mp (.axI1 _ _) (.mp (.axD1 _ _) .top))
  obtain ⟨θ, hU, hC⟩ := hunit A ⟨θ₁, hθ₁⟩
  have hθ : IsUnifier (ipcExt (parAtom p)) A θ := hU θ (Set.mem_singleton θ)
  have himp : IntProvable (insert (parAtom p : IntFormula (Var ⊕ Par)) ∅)
      ((θ x).or (θ x).neg) := by
    have h0 := intProvable_ipcExt_iff.mp hθ
    rw [substApply_imp, substApply_parAtom, substApply_or, substApply_neg,
      substApply_varAtom, ← IntProvable.insert_iff] at h0
    exact .mp h0 (.hyp (Set.mem_insert _ _))
  have hharrop : (parAtom p : IntFormula (Var ⊕ Par)).IsHarrop :=
    IntFormula.isHarrop_var (Sum.inr p)
  have hdisj : IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) ((parAtom p).imp (θ x)) ∨
      IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) ((parAtom p).imp (θ x).neg) := by
    have hor := (IntProvable.or_iff_of_forall_isHarrop
      (Γ := insert (parAtom p : IntFormula (Var ⊕ Par)) ∅)
      (fun φ hφ ↦ by
        rcases Set.mem_insert_iff.mp hφ with rfl | hmem
        · exact hharrop
        · exact hmem.elim)).mp himp
    simpa only [IntProvable.insert_iff] using hor
  have hnot_p_neg : ¬ IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (parAtom p).neg :=
    fun hpneg ↦ ClassicIntProvable.not_classicIntProvable_empty_neg_var (Sum.inr p) hpneg.toClassic
  rcases hdisj with hpos | hneg
  · let θ₂ : Var → IntFormula (Var ⊕ Par) := fun _ ↦ .bot
    have hθ₂ : IsUnifier (ipcExt (parAtom p)) A θ₂ := by
      rw [isUnifier_def, intProvable_ipcExt_iff, substApply_imp, substApply_parAtom,
        substApply_or, substApply_neg, substApply_varAtom]
      exact .mp (.axI1 _ _) (.mp (.axI1 _ _) (.mp (.axD2 _ _) (.imp_refl .bot)))
    obtain ⟨θ', hmem, σ, hσ⟩ := hC θ₂ hθ₂
    have hθ'eq : θ' = θ := Set.mem_singleton_iff.mp hmem
    subst hθ'eq
    have hp_σθ : IntProvable (∅ : Set (IntFormula (Var ⊕ Par)))
        ((parAtom p).imp (substApply σ (θ' x))) := by
      have hs := isParamSubstClosed_empty σ hpos
      rwa [substApply_imp, substApply_parAtom] at hs
    have hp_bi : IntProvable (∅ : Set (IntFormula (Var ⊕ Par)))
        ((parAtom p).imp ((IntFormula.bot).biimp (substApply σ (θ' x)))) :=
      intProvable_ipcExt_iff.mp (hσ x)
    have hp_bot : IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (parAtom p).neg := by
      rw [IntFormula.neg_def, ← IntProvable.insert_iff]
      have hbi : IntProvable (insert (parAtom p) ∅)
          ((IntFormula.bot).biimp (substApply σ (θ' x))) := IntProvable.insert_iff.mpr hp_bi
      have hσθ : IntProvable (insert (parAtom p) ∅) (substApply σ (θ' x)) :=
        IntProvable.insert_iff.mpr hp_σθ
      exact mp_of_biimp_right hbi hσθ
    exact hnot_p_neg hp_bot
  · obtain ⟨θ', hmem, σ, hσ⟩ := hC θ₁ hθ₁
    have hθ'eq : θ' = θ := Set.mem_singleton_iff.mp hmem
    subst hθ'eq
    have hp_σneg : IntProvable (∅ : Set (IntFormula (Var ⊕ Par)))
        ((parAtom p).imp (substApply σ (θ' x)).neg) := by
      have hs := isParamSubstClosed_empty σ hneg
      rwa [substApply_imp, substApply_parAtom, substApply_neg] at hs
    have hp_bi : IntProvable (∅ : Set (IntFormula (Var ⊕ Par)))
        ((parAtom p).imp ((IntFormula.top).biimp (substApply σ (θ' x)))) :=
      intProvable_ipcExt_iff.mp (hσ x)
    have hp_bot : IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (parAtom p).neg := by
      rw [IntFormula.neg_def, ← IntProvable.insert_iff]
      have hbi : IntProvable (insert (parAtom p) ∅)
          ((IntFormula.top).biimp (substApply σ (θ' x))) := IntProvable.insert_iff.mpr hp_bi
      have hσθ : IntProvable (insert (parAtom p) ∅) (substApply σ (θ' x)) :=
        mp_of_biimp_left hbi .top
      have hσneg : IntProvable (insert (parAtom p) ∅) (substApply σ (θ' x)).neg :=
        IntProvable.insert_iff.mpr hp_σneg
      exact .mp hσneg hσθ
    exact hnot_p_neg hp_bot

/-- Concrete intended-domain non-vacuity and separation witness on `Var = Fin 1`, `Par = Fin 1`:
the parametric extension `ipcExt (parAtom 0)` is closed under parametric substitutions, has
finitary unification type (`HasFinitaryUnification`), and fails to have unitary unification type
(`¬ HasUnitaryUnification`), while its classical counterpart `cpcExt (parAtom 0)` has unitary
unification type. -/
theorem hasFinitaryUnification_and_not_unitary_ipcExt_witness :
    let E : IntFormula (Fin 1 ⊕ Fin 1) := parAtom 0
    IsParametric E ∧
      HasFinitaryUnification (ipcExt E) ∧
      ¬ HasUnitaryUnification (ipcExt E) ∧
      HasUnitaryUnification (cpcExt E) :=
  ⟨isParametric_parAtom 0,
    hasFinitaryUnification_ipcExt (isParametric_parAtom 0),
    not_hasUnitaryUnification_ipcExt_parAtom 0 0,
    hasUnitaryUnification_cpcExt (isParametric_parAtom 0)⟩

end NonVacuityAndSeparation

/-! ### Weakly Extendable and Prime Formulas (Section 6, Question 3 and Footnote 6) -/

section WeakExtendabilityAndPrimality
variable {Var Par : Type u}

/-- A formula `A` is *weakly extendable* (`aiml.tex:2679`) if every finite rooted Kripke poset `K`
weakly validating `A` admits a variant (`∅`-variant) `K'` validating `A`. -/
def IsWeaklyExtendable (A : IntFormula (Var ⊕ Par)) : Prop :=
  ∀ K : RootedKripkePoset.{u, 0} (Var ⊕ Par), K.WeaklyValid A →
    ∃ K' : RootedKripkePoset.{u, 0} (Var ⊕ Par), K'.IsVariant K ∧ K'.Valid A

/-- Definitional unfolding of `IsWeaklyExtendable`. -/
lemma isWeaklyExtendable_def (A : IntFormula (Var ⊕ Par)) :
    IsWeaklyExtendable A =
      ∀ K : RootedKripkePoset.{u, 0} (Var ⊕ Par), K.WeaklyValid A →
        ∃ K' : RootedKripkePoset.{u, 0} (Var ⊕ Par), K'.IsVariant K ∧ K'.Valid A := rfl

/-- Characterization of `IsWeaklyExtendable`. -/
@[simp, grind =] lemma isWeaklyExtendable_iff {A : IntFormula (Var ⊕ Par)} :
    IsWeaklyExtendable A ↔
      ∀ K : RootedKripkePoset.{u, 0} (Var ⊕ Par), K.WeaklyValid A →
        ∃ K' : RootedKripkePoset.{u, 0} (Var ⊕ Par), K'.IsVariant K ∧ K'.Valid A := Iff.rfl

/-- Every `⊤`-extendable formula (`IsBExtendable .top A`) is weakly extendable. -/
theorem IsBExtendable.isWeaklyExtendable {A : IntFormula (Var ⊕ Par)}
    (h : IsBExtendable .top A) : IsWeaklyExtendable A := fun K hwk ↦ by
  obtain ⟨K', hvar, hK'A⟩ := h.2 K hwk fun _ _ _ ↦ id
  exact ⟨K', hvar.mono (Set.empty_subset _), hK'A⟩

/-- A formula `A` is *prime* in IPC (`aiml.tex:2680–2681`) if `∅ ⊢_IPC A → (B ∨ C)` implies
`∅ ⊢_IPC A → B` or `∅ ⊢_IPC A → C` for all formulas `B, C`. -/
def IsPrimeFormula (A : IntFormula (Var ⊕ Par)) : Prop :=
  ∀ B C : IntFormula (Var ⊕ Par),
    IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A.imp (B.or C)) →
      IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A.imp B) ∨
        IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A.imp C)

/-- Definitional unfolding of `IsPrimeFormula`. -/
lemma isPrimeFormula_def (A : IntFormula (Var ⊕ Par)) :
    IsPrimeFormula A =
      ∀ B C : IntFormula (Var ⊕ Par),
        IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A.imp (B.or C)) →
          IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A.imp B) ∨
            IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A.imp C) := rfl

/-- Characterization of `IsPrimeFormula`. -/
@[simp, grind =] lemma isPrimeFormula_iff {A : IntFormula (Var ⊕ Par)} :
    IsPrimeFormula A ↔
      ∀ B C : IntFormula (Var ⊕ Par),
        IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A.imp (B.or C)) →
          IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A.imp B) ∨
            IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A.imp C) := Iff.rfl

/-- Every weakly extendable formula in IPC is prime. -/
theorem IsWeaklyExtendable.isPrimeFormula {A : IntFormula (Var ⊕ Par)}
    (h : IsWeaklyExtendable A) : IsPrimeFormula A := by
  intro B C hBC
  by_contra hnot
  rcases not_or.mp hnot with ⟨hnotB, hnotC⟩
  rw [IntProvable.imp_iff_forall_rootedKripkePoset_valid] at hnotB hnotC hBC
  push Not at hnotB hnotC
  obtain ⟨K₁, hK₁A, hK₁B⟩ := hnotB
  obtain ⟨K₂, hK₂A, hK₂C⟩ := hnotC
  let M : Bool → RootedKripkePoset.{u, 0} (Var ⊕ Par) := fun b ↦ cond b K₁ K₂
  have hwk : (RootedKripkePoset.coneSum M).WeaklyValid A :=
    (RootedKripkePoset.coneSum_weaklyValid_iff M A).mpr fun b ↦ by cases b <;> assumption
  obtain ⟨K', hvar, hK'A⟩ := h (RootedKripkePoset.coneSum M) hwk
  obtain ⟨S, hS, _, hiso⟩ := hvar.symm.exists_withRootVal_iso
  let K'' := (RootedKripkePoset.coneSum M).withRootVal S hS
  have hK''A : K''.Valid A := (hiso.valid_iff A).mpr hK'A
  have hK''BC : K''.Forces K''.root (B.or C) :=
    (K''.valid_iff_forces_root _).mp (hBC K'' hK''A)
  rcases (RootedKripkePoset.forces_or K'' K''.root B C).mp hK''BC with hB | hC
  · let w₁ : (RootedKripkePoset.coneSum M).World :=
      Order.AczelCone.inl (W := fun b ↦ (M b).World) true K₁.root
    have hw₁ne : w₁ ≠ (RootedKripkePoset.coneSum M).root :=
      Order.AczelCone.inl_ne_root (W := fun b ↦ (M b).World) true K₁.root
    have hw₁B : K''.Forces w₁ B := hB.mono (K''.root_le w₁)
    have h1 : K₁.Forces K₁.root B :=
      (RootedKripkePoset.forces_coneSum_inl_iff M true K₁.root B).mp
        ((RootedKripkePoset.forces_withRootVal_iff_of_ne _ S hS hw₁ne B).mp hw₁B)
    exact hK₁B ((K₁.valid_iff_forces_root B).mpr h1)
  · let w₂ : (RootedKripkePoset.coneSum M).World :=
      Order.AczelCone.inl (W := fun b ↦ (M b).World) false K₂.root
    have hw₂ne : w₂ ≠ (RootedKripkePoset.coneSum M).root :=
      Order.AczelCone.inl_ne_root (W := fun b ↦ (M b).World) false K₂.root
    have hw₂C : K''.Forces w₂ C := hC.mono (K''.root_le w₂)
    have h2 : K₂.Forces K₂.root C :=
      (RootedKripkePoset.forces_coneSum_inl_iff M false K₂.root C).mp
        ((RootedKripkePoset.forces_withRootVal_iff_of_ne _ S hS hw₂ne C).mp hw₂C)
    exact hK₂C ((K₂.valid_iff_forces_root C).mpr h2)

/-- Every `⊤`-extendable formula in IPC is prime (`aiml.tex:2681`). -/
theorem IsBExtendable.isPrimeFormula {A : IntFormula (Var ⊕ Par)}
    (h : IsBExtendable .top A) : IsPrimeFormula A :=
  h.isWeaklyExtendable.isPrimeFormula

/-- Footnote 6 (`aiml.tex:2681–2682`, primality half): for any atoms `a₁, a₂, a₃ : Var ⊕ Par`, the
Kreisel–Putnam premise `(¬a₁) → (a₂ ∨ a₃)` is prime in IPC. -/
theorem isPrimeFormula_neg_imp_or (a₁ a₂ a₃ : Var ⊕ Par) :
    IsPrimeFormula ((IntFormula.var a₁).neg.imp ((IntFormula.var a₂).or (.var a₃))) := by
  let A : IntFormula (Var ⊕ Par) := (IntFormula.var a₁).neg.imp ((IntFormula.var a₂).or (.var a₃))
  intro B C hBC
  by_contra hnot
  rcases not_or.mp hnot with ⟨hnotB, hnotC⟩
  rw [IntProvable.imp_iff_forall_rootedKripkePoset_valid] at hnotB hnotC hBC
  push Not at hnotB hnotC
  obtain ⟨K₁, hK₁A, hK₁B⟩ := hnotB
  obtain ⟨K₂, hK₂A, hK₂C⟩ := hnotC
  let K₃ : RootedKripkePoset.{u, 0} (Var ⊕ Par) :=
    { World := PUnit
      root := PUnit.unit
      root_le' := fun _ ↦ le_rfl
      val := fun _ ↦ { carrier := Set.univ, upper' := fun _ _ _ h ↦ h } }
  let M : Fin 3 → RootedKripkePoset.{u, 0} (Var ⊕ Par) :=
    fun i ↦ match i with
      | ⟨0, _⟩ => K₁
      | ⟨1, _⟩ => K₂
      | ⟨2, _⟩ => K₃
  let K := RootedKripkePoset.coneSum M
  have hKA : K.Valid A := by
    refine (K.valid_iff_forces_root A).mpr ?_
    rw [RootedKripkePoset.forces_imp]
    intro x _ hxneg
    induction x using WithBot.recBotCoe with
    | bot =>
      let w₃ : K.World :=
        Order.AczelCone.inl (W := fun i ↦ (M i).World) ⟨2, by decide⟩ K₃.root
      have hw₃ : K.Forces w₃ (.var a₁) :=
        (RootedKripkePoset.forces_coneSum_inl_iff M ⟨2, by decide⟩ K₃.root (.var a₁)).mpr
          ((K₃.forces_var K₃.root a₁).mpr (Set.mem_univ K₃.root))
      exact (hxneg (K.root_le w₃) hw₃).elim
    | coe iw =>
      rcases iw with ⟨⟨i, hi⟩, u⟩
      match i, hi with
      | 0, _ =>
        have hu : K₁.Forces u (IntFormula.var a₁).neg :=
          (RootedKripkePoset.forces_coneSum_inl_iff M ⟨0, by decide⟩ u _).mp hxneg
        exact (RootedKripkePoset.forces_coneSum_inl_iff M ⟨0, by decide⟩ u _).mpr
          (hK₁A u le_rfl hu)
      | 1, _ =>
        have hu : K₂.Forces u (IntFormula.var a₁).neg :=
          (RootedKripkePoset.forces_coneSum_inl_iff M ⟨1, by decide⟩ u _).mp hxneg
        exact (RootedKripkePoset.forces_coneSum_inl_iff M ⟨1, by decide⟩ u _).mpr
          (hK₂A u le_rfl hu)
      | 2, _ =>
        have hu₂ : K₃.Forces u ((IntFormula.var a₂).or (.var a₃)) :=
          (K₃.forces_or u _ _).mpr (Or.inl ((K₃.forces_var u a₂).mpr (Set.mem_univ u)))
        exact (RootedKripkePoset.forces_coneSum_inl_iff M ⟨2, by decide⟩ u _).mpr hu₂
  have hKBC : K.Forces K.root (B.or C) := (K.valid_iff_forces_root _).mp (hBC K hKA)
  rcases (RootedKripkePoset.forces_or K K.root B C).mp hKBC with hB | hC
  · let w₁ : K.World := Order.AczelCone.inl (W := fun i ↦ (M i).World) ⟨0, by decide⟩ K₁.root
    have h1 : K₁.Forces K₁.root B :=
      (RootedKripkePoset.forces_coneSum_inl_iff M ⟨0, by decide⟩ K₁.root B).mp
        (hB.mono (K.root_le w₁))
    exact hK₁B ((K₁.valid_iff_forces_root B).mpr h1)
  · let w₂ : K.World := Order.AczelCone.inl (W := fun i ↦ (M i).World) ⟨1, by decide⟩ K₂.root
    have h2 : K₂.Forces K₂.root C :=
      (RootedKripkePoset.forces_coneSum_inl_iff M ⟨1, by decide⟩ K₂.root C).mp
        (hC.mono (K.root_le w₂))
    exact hK₂C ((K₂.valid_iff_forces_root C).mpr h2)

/-- Footnote 6 (`aiml.tex:2681–2682`, non-extendability half): for any pairwise distinct atoms
`a₁, a₂, a₃ : Var ⊕ Par`, `(¬a₁) → (a₂ ∨ a₃)` is not weakly extendable. -/
theorem not_isWeaklyExtendable_neg_imp_or {a₁ a₂ a₃ : Var ⊕ Par}
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃) :
    ¬ IsWeaklyExtendable ((IntFormula.var a₁).neg.imp ((IntFormula.var a₂).or (.var a₃))) := by
  let A : IntFormula (Var ⊕ Par) := (IntFormula.var a₁).neg.imp ((IntFormula.var a₂).or (.var a₃))
  intro hwkext
  let K₁ : RootedKripkePoset.{u, 0} (Var ⊕ Par) :=
    { World := PUnit
      root := PUnit.unit
      root_le' := fun _ ↦ le_rfl
      val := fun a ↦ { carrier := {_w | a = a₂}, upper' := fun _ _ _ h ↦ h } }
  let K₂ : RootedKripkePoset.{u, 0} (Var ⊕ Par) :=
    { World := PUnit
      root := PUnit.unit
      root_le' := fun _ ↦ le_rfl
      val := fun a ↦ { carrier := {_w | a = a₃}, upper' := fun _ _ _ h ↦ h } }
  let M : Bool → RootedKripkePoset.{u, 0} (Var ⊕ Par) := fun b ↦ cond b K₁ K₂
  let K := RootedKripkePoset.coneSum M
  have hwk : K.WeaklyValid A := by
    refine (RootedKripkePoset.coneSum_weaklyValid_iff M A).mpr fun b ↦ ?_
    cases b
    · refine (K₂.valid_iff_forces_root A).mpr ?_
      rw [RootedKripkePoset.forces_imp]
      exact fun u _ _ ↦ (K₂.forces_or u _ _).mpr (Or.inr ((K₂.forces_var u a₃).mpr rfl))
    · refine (K₁.valid_iff_forces_root A).mpr ?_
      rw [RootedKripkePoset.forces_imp]
      exact fun u _ _ ↦ (K₁.forces_or u _ _).mpr (Or.inl ((K₁.forces_var u a₂).mpr rfl))
  obtain ⟨K', hvar, hK'A⟩ := hwkext K hwk
  obtain ⟨S, hS, _, hiso⟩ := hvar.symm.exists_withRootVal_iso
  let K'' := K.withRootVal S hS
  have hK''A : K''.Valid A := (hiso.valid_iff A).mpr hK'A
  let w₁ : K.World := Order.AczelCone.inl (W := fun b ↦ (M b).World) true PUnit.unit
  let w₂ : K.World := Order.AczelCone.inl (W := fun b ↦ (M b).World) false PUnit.unit
  have hw₁ne : w₁ ≠ K.root := Order.AczelCone.inl_ne_root (W := fun b ↦ (M b).World) true PUnit.unit
  have hw₂ne : w₂ ≠ K.root :=
    Order.AczelCone.inl_ne_root (W := fun b ↦ (M b).World) false PUnit.unit
  have ha₁S : a₁ ∉ S := fun ha₁ ↦ h₁₂ (hS a₁ ha₁ w₁ hw₁ne)
  have ha₂S : a₂ ∉ S := fun ha₂ ↦ h₂₃ (hS a₂ ha₂ w₂ hw₂ne)
  have ha₃S : a₃ ∉ S := fun ha₃ ↦ h₂₃.symm (hS a₃ ha₃ w₁ hw₁ne)
  have hroot_neg : K''.Forces K''.root (IntFormula.var a₁).neg := by
    intro x _ hx
    induction x using WithBot.recBotCoe with
    | bot =>
      exact ha₁S ((RootedKripkePoset.root_mem_withRootVal_iff K S hS a₁).mp hx)
    | coe bu =>
      rcases bu with ⟨b, u⟩
      have hne : (Order.AczelCone.inl (W := fun c ↦ (M c).World) b u : K.World) ≠ K.root :=
        Order.AczelCone.inl_ne_root (W := fun c ↦ (M c).World) b u
      have hmem : (Order.AczelCone.inl (W := fun c ↦ (M c).World) b u : K.World) ∈ K.val a₁ :=
        (RootedKripkePoset.mem_withRootVal_iff_of_ne K S hS hne a₁).mp hx
      cases b
      · exact h₁₃ hmem
      · exact h₁₂ hmem
  have hroot_or : K''.Forces K''.root ((IntFormula.var a₂).or (.var a₃)) :=
    hK''A K''.root le_rfl hroot_neg
  rcases (RootedKripkePoset.forces_or K'' K''.root _ _).mp hroot_or with h₂ | h₃
  · exact ha₂S ((RootedKripkePoset.root_mem_withRootVal_iff K S hS a₂).mp h₂)
  · exact ha₃S ((RootedKripkePoset.root_mem_withRootVal_iff K S hS a₃).mp h₃)

/-- Footnote 6 (`aiml.tex:2681–2682`): for any pairwise distinct atoms `a₁, a₂, a₃ : Var ⊕ Par`,
`(¬a₁) → (a₂ ∨ a₃)` is prime in IPC while not `⊤`-extendable. -/
theorem not_isBExtendable_top_neg_imp_or {a₁ a₂ a₃ : Var ⊕ Par}
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃) :
    ¬ IsBExtendable .top ((IntFormula.var a₁).neg.imp ((IntFormula.var a₂).or (.var a₃))) :=
  fun h ↦ not_isWeaklyExtendable_neg_imp_or h₁₂ h₁₃ h₂₃ h.isWeaklyExtendable

end WeakExtendabilityAndPrimality

end Papers.arxiv_2403_19525
