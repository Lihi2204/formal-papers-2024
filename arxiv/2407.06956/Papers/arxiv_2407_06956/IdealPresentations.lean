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

public import Papers.arxiv_2407_06956.RoundIdealCompletion
public import Papers.arxiv_2407_06956.SmallBases
public import Papers.arxiv_2407_06956.Bilimits

/-!
# Ideal Presentations of Dcpos with Small Bases (Sections 8.1–8.3)

Formalization of the bundled small-basis and small-compact-basis theorems for round ideal
completions from Sections 8.1–8.2 (`\label{Idl-has-small-basis}`,
`\label{Idl-has-small-compact-basis}`, and the dyadics proposition at lines 3767–3779), together
with all of Section 8.3 (`\label{sec:ideal-completions-of-small-bases}`, lines 3781–4043) of
Tom de Jong and Martín Hötzel Escardó, *Continuous and algebraic domains in univalent foundations*
(`submission.tex`, `arXiv:2407.06956`).

## Main declarations

- **Bundled basis completions (Sec. 8.1–8.2)**:
  `idlDCPO_smallBasis`, `idlDCPO_hasSmallBasis`, `idlDCPO_isContinuous`
  (`\label{Idl-has-small-basis}`), `idlDCPO_smallCompactBasis_of_refl`,
  `idlDCPO_hasSmallCompactBasis_of_refl`, `idlDCPO_isAlgebraic_of_refl`
  (`\label{Idl-has-small-compact-basis}`), `dyadicsIdl_smallBasis`, `dyadicsIdl_isContinuous`,
  `dyadicsIdl_not_isAlgebraic`, `dyadicsIdl_not_hasSmallCompactBasis`.
- **Way-below subsets and ideal criteria (Sec. 8.3)**:
  `ddsetSubset`, `ddsetSubset_holds`, `subsetFamily`, `ddsetSubset_scottContinuous`,
  `ddsetSubsetHom` (`\label{ddsets-is-continuous}`), `ddsetSubset_sup_le_of_lower`,
  `le_ddsetSubset_sup_of_round`, `ddsetSubset_sup_eq_of_lower_of_round`
  (`\label{inflation-deflation-criteria}`), `ddsetSubset_lower_of_le`,
  `ddsetSubset_semidirected_of_wayBelow` (`\label{semidirected-lower-set-criteria}`).
- **Ideal presentation via `≪_β` (Sec. 8.3.1)**:
  `SmallBasis.wayBelowAbstractBasis` (`\label{way-below-abstract-basis}`),
  `SmallBasis.ddsetWayBelowIdeal`, `SmallBasis.ddsetWayBelowHom`,
  `SmallBasis.idlWayBelowIso` (`\label{Idl-iso-continuous}`).
- **Ideal embedding via `≤_β` (Sec. 8.3.2)**:
  `SmallBasis.leAbstractBasis` (`\label{below-abstract-basis}`),
  `SmallBasis.ddsetLeIdeal`, `SmallBasis.ddsetLeHom`,
  `SmallBasis.idlLeEPPair`, `SmallBasis.idlLeRetract`, `SmallCompactBasis.idlLeIso`
  (`\label{Idl-iso-algebraic}`).
- **Presentation and universe-lowering corollaries (Sec. 8.3 end)**:
  `hasSmallBasis_iff_exists_iso_idl`, `hasSmallCompactBasis_iff_exists_iso_idl_refl`,
  `hasSmallBasis_of_retract_hasSmallCompactBasis`,
  `hasSmallBasis_iff_exists_retract_smallCompactBasis`,
  `hasSmallBasis_implies_retract_algebraic`, `exists_iso_small_carrier_of_hasSmallBasis`.
- **Concrete benchmarks**:
  `omegaIdl_benchmark_examples`, `powersetNatIdl_benchmark_examples`,
  `dyadicsIdl_presentation_benchmark_examples`.

## Source correspondence

- Section 8.1 (`\label{sec:round-ideal-completion}`, ll. 3501–3535):
  `\label{Idl-has-small-basis}` -> `idlDCPO_smallBasis`, `idlDCPO_hasSmallBasis`,
  `idlDCPO_isContinuous`.
- Section 8.2.1 (`\label{sec:round-ideal-completion-reflexive}`, ll. 3573–3582):
  `\label{Idl-has-small-compact-basis}` -> `idlDCPO_smallCompactBasis_of_refl`,
  `idlDCPO_hasSmallCompactBasis_of_refl`, `idlDCPO_isAlgebraic_of_refl`.
- Section 8.2 (`\label{sec:dyadics}`, ll. 3767–3779):
  Proposition -> `dyadicsIdl_smallBasis`, `dyadicsIdl_isContinuous`,
  `dyadicsIdl_not_isAlgebraic`, `dyadicsIdl_not_hasSmallCompactBasis`.
- Section 8.3 (`\label{sec:ideal-completions-of-small-bases}`, ll. 3781–4043):
  - Subset `↓ₓ_β` (ll. 3804–3810) -> `ddsetSubset`, `subsetFamily`.
  - `\label{ddsets-is-continuous}` (ll. 3812–3828) -> `ddsetSubset_scottContinuous`,
    `ddsetSubsetHom`.
  - `\label{inflation-deflation-criteria}` (ll. 3836–3868) ->
    `ddsetSubset_sup_le_of_lower`, `le_ddsetSubset_sup_of_round`,
    `ddsetSubset_sup_eq_of_lower_of_round`.
  - `\label{semidirected-lower-set-criteria}` (ll. 3870–3891) ->
    `ddsetSubset_lower_of_le`, `ddsetSubset_semidirected_of_wayBelow`.
  - `\label{way-below-abstract-basis}` (ll. 3895–3913) -> `SmallBasis.wayBelowAbstractBasis`.
  - `\label{Idl-iso-continuous}` (ll. 3918–3960) -> `SmallBasis.ddsetWayBelowIdeal`,
    `SmallBasis.idlWayBelowIso`.
  - `\label{below-abstract-basis}` (ll. 3964–3980) -> `SmallBasis.leAbstractBasis`.
  - `\label{Idl-iso-algebraic}` (ll. 3982–4024) -> `SmallBasis.ddsetLeIdeal`,
    `SmallBasis.idlLeEPPair`, `SmallCompactBasis.idlLeIso`.
  - Corollary (ll. 4029–4043) -> `hasSmallBasis_iff_exists_iso_idl`,
    `hasSmallCompactBasis_iff_exists_iso_idl_refl`,
    `hasSmallBasis_iff_exists_retract_smallCompactBasis`,
    `hasSmallBasis_implies_retract_algebraic`, `exists_iso_small_carrier_of_hasSmallBasis`.
-/

namespace Papers.arxiv_2407_06956

@[expose] public section

universe v u t u' t'

/-! ### Reindexing and powerset-supremum helpers -/

/-- Reindexing equivalence `{ a : α // P a } ≃ Σ a : α, PLift (P a)`. -/
def subtypeEquivSigmaPLift {α : Type v} (P : α → Prop) :
    { a : α // P a } ≃ Σ a : α, PLift (P a) where
  toFun p := ⟨p.1, PLift.up p.2⟩
  invFun q := ⟨q.1, q.2.down⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between `TotalSpace S` and `{ x : X // (S.eval x).Holds }`. -/
def totalSpaceEquivSubtype {X : Type v} (S : Powerset.{v, v} X) :
    TotalSpace S ≃ { x : X // (S.eval x).Holds } where
  toFun p := ⟨p.1, Powerset.mem_iff_holds.mp ⟨p.2⟩⟩
  invFun q := ⟨q.1, Omega.witnessOfHolds q.2⟩
  left_inv p := by
    rcases p with ⟨x, w⟩
    exact Sigma.ext rfl (heq_of_eq (Powerset.mem_isProp x S _ w))
  right_inv _ := rfl

private theorem isSupremum_idl_of_powerset {B : AbstractBasis.{v}} {S : Type*}
    {fam : S → RoundIdeal B} {J : RoundIdeal B}
    (hsup : IsSupremum (powersetDCPO.{v, v} B.B).toDCPO.toPoset
      (fun s ↦ (fam s).subset) J.subset) :
    IsSupremum (idlDCPO B).toPoset fam J := by
  refine ⟨fun s ↦ (idlDCPO_le_iff _ _).mpr fun b hb ↦ ?_, fun K hK ↦ ?_⟩
  · exact (RoundIdeal.mem_def J b).mpr
      ((powersetDCPO_le_iff _ _).mp (hsup.1 s) b ((RoundIdeal.mem_def (fam s) b).mp hb))
  · refine (idlDCPO_le_iff _ _).mpr fun b hb ↦ ?_
    have hKsub : IsUpperBound (powersetDCPO.{v, v} B.B).toDCPO.toPoset
        (fun s ↦ (fam s).subset) K.subset := fun s ↦
      (powersetDCPO_le_iff _ _).mpr fun c hc ↦
        (RoundIdeal.mem_def K c).mpr
          ((idlDCPO_le_iff _ _).mp (hK s) c ((RoundIdeal.mem_def (fam s) c).mp hc))
    exact (RoundIdeal.mem_def K b).mpr
      ((powersetDCPO_le_iff _ _).mp (hsup.2 K.subset hKsub) b ((RoundIdeal.mem_def J b).mp hb))

/-! ### Bundled basis completions for `idlDCPO` (Sec. 8.1–8.2) -/

/-- Theorem `\label{Idl-has-small-basis}` (Sec. 8.1, ll. 3501–3505):
the principal ideals `principalIdeal B : B.B → idlDCPO B` form a small basis for `idlDCPO B`. -/
noncomputable def idlDCPO_smallBasis (B : AbstractBasis.{v}) : SmallBasis (idlDCPO B) where
  idx := B.B
  toFun := principalIdeal B
  directed' I := PLift.up (isDirected_of_equiv (subtypeEquivSigmaPLift _) (fun _ ↦ rfl)
    (idl_wayBelow_principal_family_directed_sup I).1)
  isSup' I := PLift.up (isSupremum_of_equiv (subtypeEquivSigmaPLift _) (fun _ ↦ rfl)
    (idl_wayBelow_principal_family_directed_sup I).2)
  wayBelowSmall I b := idl_wayBelow_isSmall (principalIdeal B b) I

@[simp] theorem idlDCPO_smallBasis_idx (B : AbstractBasis.{v}) :
    (idlDCPO_smallBasis B).idx = B.B := rfl

@[simp] theorem idlDCPO_smallBasis_toFun (B : AbstractBasis.{v}) :
    (idlDCPO_smallBasis B).toFun = principalIdeal B := rfl

/-- `idlDCPO B` admits an unspecified small basis (`\label{Idl-has-small-basis}`). -/
theorem idlDCPO_hasSmallBasis (B : AbstractBasis.{v}) : HasSmallBasis (idlDCPO B) :=
  (idlDCPO_smallBasis B).hasSmallBasis

/-- Corollary of `\label{Idl-has-small-basis}` (Sec. 8.1, ll. 3503–3504):
`idlDCPO B` is continuous for every abstract `v`-basis `B`. -/
theorem idlDCPO_isContinuous (B : AbstractBasis.{v}) : IsContinuous (idlDCPO B) :=
  (idlDCPO_hasSmallBasis B).isContinuous

/-- Theorem `\label{Idl-has-small-compact-basis}` (Sec. 8.2.1, ll. 3573–3578):
if `B.lt` is reflexive, then the principal ideals form a small compact basis for `idlDCPO B`. -/
def idlDCPO_smallCompactBasis_of_refl {B : AbstractBasis.{v}}
    (hrefl : ∀ b : B.B, B.lt b b) : SmallCompactBasis (idlDCPO B) where
  idx := B.B
  toFun := principalIdeal B
  compact' b := PLift.up (principalIdeal_isCompact_of_refl (hrefl b))
  directed' I := PLift.up (isDirected_of_equiv (subtypeEquivSigmaPLift _) (fun _ ↦ rfl)
    (idl_le_principal_family_directed_sup_of_refl hrefl I).1)
  isSup' I := PLift.up (isSupremum_of_equiv (subtypeEquivSigmaPLift _) (fun _ ↦ rfl)
    (idl_le_principal_family_directed_sup_of_refl hrefl I).2)
  leSmall _ _ := IsSmall.self _

@[simp] theorem idlDCPO_smallCompactBasis_of_refl_idx {B : AbstractBasis.{v}}
    (hrefl : ∀ b : B.B, B.lt b b) :
    (idlDCPO_smallCompactBasis_of_refl hrefl).idx = B.B := rfl

@[simp] theorem idlDCPO_smallCompactBasis_of_refl_toFun {B : AbstractBasis.{v}}
    (hrefl : ∀ b : B.B, B.lt b b) :
    (idlDCPO_smallCompactBasis_of_refl hrefl).toFun = principalIdeal B := rfl

/-- If `B.lt` is reflexive, `idlDCPO B` has an unspecified small compact basis. -/
theorem idlDCPO_hasSmallCompactBasis_of_refl {B : AbstractBasis.{v}}
    (hrefl : ∀ b : B.B, B.lt b b) : HasSmallCompactBasis (idlDCPO B) :=
  (idlDCPO_smallCompactBasis_of_refl hrefl).hasSmallCompactBasis

/-- Corollary of `\label{Idl-has-small-compact-basis}` (Sec. 8.2.1, ll. 3576–3577):
if `B.lt` is reflexive, then `idlDCPO B` is algebraic. -/
theorem idlDCPO_isAlgebraic_of_refl {B : AbstractBasis.{v}}
    (hrefl : ∀ b : B.B, B.lt b b) : IsAlgebraic (idlDCPO B) :=
  (idlDCPO_hasSmallCompactBasis_of_refl hrefl).isAlgebraic

/-- Final Proposition of Section 8.2 (ll. 3767–3770), part 1:
`principalIdeal dyadicsAbstractBasis` is a small basis for `idlDCPO dyadicsAbstractBasis`. -/
noncomputable def dyadicsIdl_smallBasis : SmallBasis (idlDCPO dyadicsAbstractBasis) :=
  idlDCPO_smallBasis dyadicsAbstractBasis

/-- Final Proposition of Section 8.2 (ll. 3767–3770), part 2:
`idlDCPO dyadicsAbstractBasis` is continuous. -/
theorem dyadicsIdl_isContinuous : IsContinuous (idlDCPO dyadicsAbstractBasis) :=
  idlDCPO_isContinuous dyadicsAbstractBasis

/-- Final Proposition of Section 8.2 (ll. 3770–3779):
`idlDCPO dyadicsAbstractBasis` is not algebraic, because it has no compact elements. -/
theorem dyadicsIdl_not_isAlgebraic : ¬ IsAlgebraic (idlDCPO dyadicsAbstractBasis) := by
  intro h
  rcases (isAlgebraic_iff_nonempty _).mp h with ⟨A⟩
  have hb_ex : ∃ b : Dyadic, True :=
    (fun (x y : Dyadic) (_ : x ≠ y) ↦ ⟨x, trivial⟩) _ _ dyadics_benchmark_examples.2.2.2
  rcases hb_ex with ⟨b, _⟩
  let I₀ := principalIdeal dyadicsAbstractBasis b
  rcases ((isDirected_iff _).mp (A.approxFam I₀).isDirected).1 with ⟨i⟩
  exact dyadicsIdl_not_exists_compact ⟨(A.approxFam I₀).family i, A.isCompact I₀ i⟩

/-- Corollary: `idlDCPO dyadicsAbstractBasis` admits no small compact basis. -/
theorem dyadicsIdl_not_hasSmallCompactBasis :
    ¬ HasSmallCompactBasis (idlDCPO dyadicsAbstractBasis) :=
  fun h ↦ dyadicsIdl_not_isAlgebraic h.isAlgebraic

/-! ### Way-below subsets, Scott continuity, and ideal criteria (Sec. 8.3, ll. 3781–3891) -/

/-- The subset `↓ₓ_β x := {b ∈ β.idx | β(b) ≪ x}` in `Powerset.{v, v} β.idx`, constructed via
`β.wayBelowSmall` (Sec. 8.3, ll. 3804–3810). -/
def ddsetSubset {D : DCPO.{v, u, t}} (β : SmallBasis D) (x : D.carrier) :
    Powerset.{v, v} β.idx :=
  fun b ↦ Omega.mk (isProp_equiv_left (β.wayBelowSmall x b).2 (fun ⟨_⟩ ⟨_⟩ ↦ rfl))

@[simp] theorem ddsetSubset_holds {D : DCPO.{v, u, t}} (β : SmallBasis D) (x : D.carrier)
    (b : β.idx) :
    ((ddsetSubset β x).eval b).Holds ↔ WayBelow D (β.toFun b) x :=
  (Omega.holds_mk (isProp_equiv_left (β.wayBelowSmall x b).2 (fun ⟨_⟩ ⟨_⟩ ↦ rfl))).trans
    ⟨fun ⟨w⟩ ↦ ((β.wayBelowSmall x b).2 w).down,
     fun h ↦ ⟨(β.wayBelowSmall x b).2.symm (PLift.up h)⟩⟩

/-- Associated family `Ī : TotalSpace I → D.carrier` sending `(b, _) ↦ β.toFun b` for
`I : Powerset.{v, v} β.idx` (Sec. 8.3, ll. 3838–3840). -/
def subsetFamily {D : DCPO.{v, u, t}} (β : SmallBasis D) (I : Powerset.{v, v} β.idx) :
    TotalSpace I → D.carrier :=
  fun p ↦ β.toFun p.1

@[simp] theorem subsetFamily_apply {D : DCPO.{v, u, t}} (β : SmallBasis D)
    (I : Powerset.{v, v} β.idx) (p : TotalSpace I) :
    subsetFamily β I p = β.toFun p.1 := rfl

/-- Equivalence between `TotalSpace (ddsetSubset β x)` and `β.ddset x`. -/
def ddsetSubsetTotalSpaceEquiv {D : DCPO.{v, u, t}} (β : SmallBasis D) (x : D.carrier) :
    TotalSpace (ddsetSubset β x) ≃ β.ddset x where
  toFun p := ⟨p.1, PLift.up ((ddsetSubset_holds β x p.1).mp (Powerset.mem_iff_holds.mp ⟨p.2⟩))⟩
  invFun q := ⟨q.1, Omega.witnessOfHolds ((ddsetSubset_holds β x q.1).mpr q.2.down)⟩
  left_inv p := by
    rcases p with ⟨b, w⟩
    exact Sigma.ext rfl (heq_of_eq (Powerset.mem_isProp b (ddsetSubset β x) _ w))
  right_inv _ := rfl

/-- The family `subsetFamily β (ddsetSubset β x)` is directed in `D`. -/
theorem ddsetSubset_isDirected {D : DCPO.{v, u, t}} (β : SmallBasis D) (x : D.carrier) :
    IsDirected D.toPoset (subsetFamily β (ddsetSubset β x)) :=
  isDirected_of_equiv (ddsetSubsetTotalSpaceEquiv β x).symm (fun p ↦ (β.ddsetFam_apply x p).symm)
    (β.isDirected x)

/-- The directed supremum of `subsetFamily β (ddsetSubset β x)` equals `x`
(Sec. 8.3, ll. 3830–3833). -/
theorem ddsetSubset_sup_eq {D : DCPO.{v, u, t}} (β : SmallBasis D) (x : D.carrier) :
    D.sup (subsetFamily β (ddsetSubset β x)) (ddsetSubset_isDirected β x) = x :=
  isSupremum_unique D.toPoset (D.isSup_sup _ (ddsetSubset_isDirected β x))
    (isSupremum_of_equiv (ddsetSubsetTotalSpaceEquiv β x).symm
      (fun p ↦ (β.ddsetFam_apply x p).symm) (β.isSup x))

/-- Lemma `\label{ddsets-is-continuous}` (Sec. 8.3, ll. 3812–3828):
the assignment `x ↦ ddsetSubset β x` from `D` to `powersetDCPO.{v, v} β.idx` is Scott
continuous. -/
theorem ddsetSubset_scottContinuous {D : DCPO.{v, u, t}} (β : SmallBasis D) :
    ScottContinuous D (powersetDCPO.{v, v} β.idx).toDCPO (ddsetSubset β) := by
  intro I α hdir
  refine ⟨fun i ↦ (powersetDCPO_le_iff _ _).mpr fun b hb ↦ ?_, fun B hB ↦ ?_⟩
  · have hwb : WayBelow D (β.toFun b) (α i) := (ddsetSubset_holds β (α i) b).mp hb
    exact (ddsetSubset_holds β (D.sup α hdir) b).mpr
      (le_wayBelow_le (D.le_refl _) hwb (D.le_sup α hdir i))
  · refine (powersetDCPO_le_iff _ _).mpr fun b hb ↦ ?_
    have hwb : WayBelow D (β.toFun b) (D.sup α hdir) :=
      (ddsetSubset_holds β (D.sup α hdir) b).mp hb
    rcases β.unary_interpolation hwb with ⟨c, hbc, hcsup⟩
    rcases WayBelow.elim hcsup α hdir (D.le_refl _) with ⟨i, hi⟩
    have hbi : ((ddsetSubset β (α i)).eval b).Holds :=
      (ddsetSubset_holds β (α i) b).mpr (le_wayBelow_le (D.le_refl _) hbc hi)
    exact (powersetDCPO_le_iff _ _).mp (hB i) b hbi

/-- Bundled Scott continuous homomorphism `x ↦ ddsetSubset β x` (`\label{ddsets-is-continuous}`). -/
def ddsetSubsetHom {D : DCPO.{v, u, t}} (β : SmallBasis D) :
    ScottContinuousHom D (powersetDCPO.{v, v} β.idx).toDCPO where
  toFun := ddsetSubset β
  continuous' := PLift.up (ddsetSubset_scottContinuous β)

@[simp] theorem ddsetSubsetHom_apply {D : DCPO.{v, u, t}} (β : SmallBasis D) (x : D.carrier) :
    (ddsetSubsetHom β).toFun x = ddsetSubset β x := rfl

/-- Lemma `\label{inflation-deflation-criteria}` (i) (Sec. 8.3, ll. 3842–3844, 3858–3861):
if `I` is a lower set w.r.t. the order of `D`, then `ddsetSubset β (⊔ Ī) ≤ I`. -/
theorem ddsetSubset_sup_le_of_lower {D : DCPO.{v, u, t}} (β : SmallBasis D)
    (I : Powerset.{v, v} β.idx) (hdir : IsDirected D.toPoset (subsetFamily β I))
    (hlow : ∀ b c : β.idx, D.Le (β.toFun b) (β.toFun c) → (I.eval c).Holds → (I.eval b).Holds) :
    (powersetDCPO.{v, v} β.idx).toDCPO.Le
      (ddsetSubset β (D.sup (subsetFamily β I) hdir)) I := by
  refine (powersetDCPO_le_iff _ _).mpr fun b hb ↦ ?_
  rw [ddsetSubset_holds] at hb
  rcases WayBelow.elim hb (subsetFamily β I) hdir (D.le_refl _) with ⟨p, hp⟩
  exact hlow b p.1 hp (Powerset.mem_iff_holds.mp ⟨p.2⟩)

/-- Lemma `\label{inflation-deflation-criteria}` (ii) (Sec. 8.3, ll. 3845–3847, 3863–3867):
if `I` is round w.r.t. `WayBelow` on basis elements, then `I ≤ ddsetSubset β (⊔ Ī)`. -/
theorem le_ddsetSubset_sup_of_round {D : DCPO.{v, u, t}} (β : SmallBasis D)
    (I : Powerset.{v, v} β.idx) (hdir : IsDirected D.toPoset (subsetFamily β I))
    (hround : ∀ b : β.idx, (I.eval b).Holds →
      ∃ c : β.idx, (I.eval c).Holds ∧ WayBelow D (β.toFun b) (β.toFun c)) :
    (powersetDCPO.{v, v} β.idx).toDCPO.Le
      I (ddsetSubset β (D.sup (subsetFamily β I) hdir)) := by
  refine (powersetDCPO_le_iff _ _).mpr fun b hb ↦ ?_
  rcases hround b hb with ⟨c, hc, hbc⟩
  have hsup : D.Le (β.toFun c) (D.sup (subsetFamily β I) hdir) :=
    D.le_sup (subsetFamily β I) hdir ⟨c, Omega.witnessOfHolds hc⟩
  exact (ddsetSubset_holds β _ b).mpr (le_wayBelow_le (D.le_refl _) hbc hsup)

/-- Lemma `\label{inflation-deflation-criteria}` (combined, ll. 3849–3850):
if `I` is both a lower set w.r.t. `D.Le` and round w.r.t. `WayBelow`, then
`ddsetSubset β (⊔ Ī) = I`. -/
theorem ddsetSubset_sup_eq_of_lower_of_round {D : DCPO.{v, u, t}} (β : SmallBasis D)
    (I : Powerset.{v, v} β.idx) (hdir : IsDirected D.toPoset (subsetFamily β I))
    (hlow : ∀ b c : β.idx, D.Le (β.toFun b) (β.toFun c) → (I.eval c).Holds → (I.eval b).Holds)
    (hround : ∀ b : β.idx, (I.eval b).Holds →
      ∃ c : β.idx, (I.eval c).Holds ∧ WayBelow D (β.toFun b) (β.toFun c)) :
    ddsetSubset β (D.sup (subsetFamily β I) hdir) = I :=
  (powersetDCPO.{v, v} β.idx).toDCPO.le_antisymm
    (ddsetSubset_sup_le_of_lower β I hdir hlow)
    (le_ddsetSubset_sup_of_round β I hdir hround)

/-- Lemma `\label{semidirected-lower-set-criteria}` (i) (Sec. 8.3, ll. 3874–3876):
if `rel b c` implies `β(b) ≤ β(c)`, then `ddsetSubset β x` is a lower set w.r.t. `rel`. -/
theorem ddsetSubset_lower_of_le {D : DCPO.{v, u, t}} (β : SmallBasis D)
    (rel : β.idx → β.idx → Prop) (x : D.carrier)
    (hmono : ∀ b c : β.idx, rel b c → D.Le (β.toFun b) (β.toFun c)) :
    ∀ a b : β.idx, ((ddsetSubset β x).eval b).Holds → rel a b → ((ddsetSubset β x).eval a).Holds :=
  fun a b hb hab ↦ (ddsetSubset_holds β x a).mpr
    (le_wayBelow_le (hmono a b hab) ((ddsetSubset_holds β x b).mp hb) (D.le_refl x))

/-- Lemma `\label{semidirected-lower-set-criteria}` (ii) (Sec. 8.3, ll. 3877–3879):
if `β(b) ≪ β(c)` implies `rel b c`, then `ddsetSubset β x` is semidirected w.r.t. `rel`. -/
theorem ddsetSubset_semidirected_of_wayBelow {D : DCPO.{v, u, t}} (β : SmallBasis D)
    (rel : β.idx → β.idx → Prop) (x : D.carrier)
    (hwb : ∀ b c : β.idx, WayBelow D (β.toFun b) (β.toFun c) → rel b c) :
    ∀ b₁ b₂ : β.idx, ((ddsetSubset β x).eval b₁).Holds → ((ddsetSubset β x).eval b₂).Holds →
      ∃ c : β.idx, ((ddsetSubset β x).eval c).Holds ∧ rel b₁ c ∧ rel b₂ c := by
  intro b₁ b₂ h₁ h₂
  rcases β.binary_interpolation ((ddsetSubset_holds β x b₁).mp h₁)
    ((ddsetSubset_holds β x b₂).mp h₂) with ⟨c, hc1, hc2, hcx⟩
  exact ⟨c, (ddsetSubset_holds β x c).mpr hcx, hwb b₁ c hc1, hwb b₂ c hc2⟩

/-! ### Private bridge for mediating maps out of `idlDCPO` -/

private theorem idlMediatingMap_eq_of_ddsetEquiv {D : DCPO.{v, u, t}} (β : SmallBasis D)
    {B : AbstractBasis.{v}} (f : B.B → D.carrier)
    (hf : ∀ ⦃a b : B.B⦄, B.lt a b → D.Le (f a) (f b))
    {I : RoundIdeal B} {x : D.carrier}
    (e : { b : B.B // I.mem b } ≃ β.ddset x)
    (he : ∀ p : { b : B.B // I.mem b }, β.ddsetFam x (e p) = f p.1) :
    idlMediatingMap f hf I = x :=
  isSupremum_unique D.toPoset
    (isSupremum_of_equiv e he (idlMediatingMap_isSupremum f hf I))
    (β.isSup x)

private theorem idlMediatingMap_eq_subsetFamily_sup {D : DCPO.{v, u, t}} (β : SmallBasis D)
    {B : AbstractBasis.{v}} (f : B.B → D.carrier)
    (hf : ∀ ⦃a b : B.B⦄, B.lt a b → D.Le (f a) (f b))
    (I : RoundIdeal B) (J : Powerset.{v, v} β.idx)
    (e : { b : B.B // I.mem b } ≃ TotalSpace J)
    (he : ∀ p : { b : B.B // I.mem b }, subsetFamily β J (e p) = f p.1) :
    ∃ hdir : IsDirected D.toPoset (subsetFamily β J),
      idlMediatingMap f hf I = D.sup (subsetFamily β J) hdir :=
  have hdir : IsDirected D.toPoset (subsetFamily β J) :=
    isDirected_of_equiv e he (idlMediatingMap_directed f hf I)
  ⟨hdir, isSupremum_unique D.toPoset
    (isSupremum_of_equiv e he (idlMediatingMap_isSupremum f hf I))
    (D.isSup_sup _ hdir)⟩

/-! ### Ideal completion with respect to `≪_β` (Sec. 8.3.1, ll. 3893–3960) -/

/-- Lemma `\label{way-below-abstract-basis}` (Sec. 8.3.1, ll. 3895–3913):
a small basis `β` on `D` equips `β.idx` with the structure of an abstract `v`-basis under the
`v`-small relation equivalent to `WayBelow D (β.toFun b) (β.toFun c)`. -/
noncomputable def SmallBasis.wayBelowAbstractBasis {D : DCPO.{v, u, t}} (β : SmallBasis D) :
    AbstractBasis.{v} where
  B := β.idx
  rel b c := (β.wayBelowSmall (β.toFun c) b).1
  isPropRel b c := PLift.up
    (isProp_equiv_left (β.wayBelowSmall (β.toFun c) b).2 (fun ⟨_⟩ ⟨_⟩ ↦ rfl))
  trans {x y z} hxy hyz :=
    (β.wayBelowSmall (β.toFun z) x).2.symm (PLift.up
      (wayBelow_trans ((β.wayBelowSmall (β.toFun y) x).2 hxy).down
        ((β.wayBelowSmall (β.toFun z) y).2 hyz).down))
  nullaryInterp a := by
    classical
    refine Classical.choice ?_
    rcases β.nullary_interpolation (β.toFun a) with ⟨b, hb⟩
    exact ⟨ExistsTrunc.mk b ((β.wayBelowSmall (β.toFun a) b).2.symm (PLift.up hb))⟩
  binaryInterp {a₁ a₂ b} h₁ h₂ := by
    classical
    refine Classical.choice ?_
    have h1' : WayBelow D (β.toFun a₁) (β.toFun b) :=
      ((β.wayBelowSmall (β.toFun b) a₁).2 h₁).down
    have h2' : WayBelow D (β.toFun a₂) (β.toFun b) :=
      ((β.wayBelowSmall (β.toFun b) a₂).2 h₂).down
    rcases β.binary_interpolation h1' h2' with ⟨a, ha₁, ha₂, hab⟩
    exact ⟨ExistsTrunc.mk a
      ((β.wayBelowSmall (β.toFun a) a₁).2.symm (PLift.up ha₁),
       (β.wayBelowSmall (β.toFun a) a₂).2.symm (PLift.up ha₂),
       (β.wayBelowSmall (β.toFun b) a).2.symm (PLift.up hab))⟩

@[simp] theorem SmallBasis.wayBelowAbstractBasis_B {D : DCPO.{v, u, t}} (β : SmallBasis D) :
    β.wayBelowAbstractBasis.B = β.idx := rfl

@[simp] theorem SmallBasis.wayBelowAbstractBasis_lt {D : DCPO.{v, u, t}} (β : SmallBasis D)
    (b c : β.idx) :
    β.wayBelowAbstractBasis.lt b c ↔ WayBelow D (β.toFun b) (β.toFun c) :=
  (AbstractBasis.lt_def β.wayBelowAbstractBasis b c).trans
    ⟨fun ⟨w⟩ ↦ ((β.wayBelowSmall (β.toFun c) b).2 w).down,
     fun h ↦ ⟨(β.wayBelowSmall (β.toFun c) b).2.symm (PLift.up h)⟩⟩

/-- Every `ddsetSubset β x` is a round ideal of `β.wayBelowAbstractBasis`
(Sec. 8.3.1, ll. 3923–3927). -/
noncomputable def SmallBasis.ddsetWayBelowIdeal {D : DCPO.{v, u, t}} (β : SmallBasis D)
    (x : D.carrier) : RoundIdeal β.wayBelowAbstractBasis :=
  RoundIdeal.ofSubset (ddsetSubset β x) (by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rcases β.nullary_interpolation x with ⟨b, hb⟩
      exact ⟨b, (ddsetSubset_holds β x b).mpr hb⟩
    · exact ddsetSubset_semidirected_of_wayBelow β
        (fun b c ↦ β.wayBelowAbstractBasis.lt b c) x
        (fun b c h ↦ (β.wayBelowAbstractBasis_lt b c).mpr h)
    · intro a b hb hab
      exact ddsetSubset_lower_of_le β (fun u v ↦ β.wayBelowAbstractBasis.lt u v) x
        (fun u v huv ↦ le_of_wayBelow ((β.wayBelowAbstractBasis_lt u v).mp huv)) a b hb hab)

@[simp] theorem SmallBasis.ddsetWayBelowIdeal_subset {D : DCPO.{v, u, t}} (β : SmallBasis D)
    (x : D.carrier) :
    (β.ddsetWayBelowIdeal x).subset = ddsetSubset β x := rfl

@[simp] theorem SmallBasis.ddsetWayBelowIdeal_mem {D : DCPO.{v, u, t}} (β : SmallBasis D)
    (x : D.carrier) (b : β.idx) :
    (β.ddsetWayBelowIdeal x).mem b ↔ WayBelow D (β.toFun b) x :=
  (RoundIdeal.mem_def (β.ddsetWayBelowIdeal x) b).trans (ddsetSubset_holds β x b)

/-- `β.ddsetWayBelowIdeal` is Scott continuous from `D` to `idlDCPO β.wayBelowAbstractBasis`. -/
theorem SmallBasis.ddsetWayBelowIdeal_scottContinuous {D : DCPO.{v, u, t}} (β : SmallBasis D) :
    ScottContinuous D (idlDCPO β.wayBelowAbstractBasis) β.ddsetWayBelowIdeal :=
  fun α hdir ↦ isSupremum_idl_of_powerset (ddsetSubset_scottContinuous β α hdir)

/-- Bundled Scott continuous map `D → idlDCPO β.wayBelowAbstractBasis`. -/
noncomputable def SmallBasis.ddsetWayBelowHom {D : DCPO.{v, u, t}} (β : SmallBasis D) :
    ScottContinuousHom D (idlDCPO β.wayBelowAbstractBasis) where
  toFun := β.ddsetWayBelowIdeal
  continuous' := PLift.up β.ddsetWayBelowIdeal_scottContinuous

@[simp] theorem SmallBasis.ddsetWayBelowHom_apply {D : DCPO.{v, u, t}} (β : SmallBasis D)
    (x : D.carrier) :
    β.ddsetWayBelowHom.toFun x = β.ddsetWayBelowIdeal x := rfl

/-- Theorem `\label{Idl-iso-continuous}` (Sec. 8.3.1, ll. 3918–3960):
`β.ddsetWayBelowIdeal` and the mediating map `idlMediatingHom β.toFun _` form a dcpo isomorphism
between `D` and `idlDCPO β.wayBelowAbstractBasis`. -/
noncomputable def SmallBasis.idlWayBelowIso {D : DCPO.{v, u, t}} (β : SmallBasis D) :
    DCPOIso D (idlDCPO β.wayBelowAbstractBasis) :=
  let hf : ∀ ⦃a b : β.wayBelowAbstractBasis.B⦄,
      β.wayBelowAbstractBasis.lt a b → D.Le (β.toFun a) (β.toFun b) :=
    fun _ _ hab ↦ le_of_wayBelow ((β.wayBelowAbstractBasis_lt _ _).mp hab)
  { toHom := β.ddsetWayBelowHom
    invHom := idlMediatingHom (B := β.wayBelowAbstractBasis) β.toFun hf
    leftInv := fun x ↦ PLift.up (by
      let e : { b : β.wayBelowAbstractBasis.B // (β.ddsetWayBelowIdeal x).mem b } ≃
          β.ddset x :=
        { toFun := fun ⟨b, hb⟩ ↦ ⟨b, PLift.up ((β.ddsetWayBelowIdeal_mem x b).mp hb)⟩
          invFun := fun ⟨b, ⟨hb⟩⟩ ↦ ⟨b, (β.ddsetWayBelowIdeal_mem x b).mpr hb⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, ⟨_⟩⟩ ↦ rfl }
      exact idlMediatingMap_eq_of_ddsetEquiv β β.toFun hf e
        (fun p ↦ β.ddsetFam_apply x (e p)))
    rightInv := fun I ↦ PLift.up (by
      obtain ⟨hdir, hsup⟩ := idlMediatingMap_eq_subsetFamily_sup β
        (B := β.wayBelowAbstractBasis) β.toFun hf I I.subset
        (totalSpaceEquivSubtype I.subset).symm (fun _ ↦ rfl)
      have heq_sub : ddsetSubset β (idlMediatingMap (B := β.wayBelowAbstractBasis) β.toFun hf I) =
          I.subset := by
        rw [hsup]
        refine ddsetSubset_sup_eq_of_lower_of_round β I.subset hdir ?_ ?_
        · intro b c hbc hc
          rcases I.isRound ((RoundIdeal.mem_def I c).mpr hc) with ⟨c', hc', hcc'⟩
          have hbc' : β.wayBelowAbstractBasis.lt b c' :=
            (β.wayBelowAbstractBasis_lt b c').mpr
              (le_wayBelow_le hbc ((β.wayBelowAbstractBasis_lt c c').mp hcc') (D.le_refl _))
          exact (RoundIdeal.mem_def I b).mpr (I.lower hc' hbc')
        · intro b hb
          rcases I.isRound ((RoundIdeal.mem_def I b).mpr hb) with ⟨c, hc, hbc⟩
          exact ⟨c, (RoundIdeal.mem_def I c).mpr hc, (β.wayBelowAbstractBasis_lt b c).mp hbc⟩
      exact RoundIdeal.ext fun b ↦
        (β.ddsetWayBelowIdeal_mem
          (idlMediatingMap (B := β.wayBelowAbstractBasis) β.toFun hf I) b).trans
          ((ddsetSubset_holds β _ b).symm.trans
            (heq_sub ▸ (RoundIdeal.mem_def I b).symm))) }

@[simp] theorem SmallBasis.idlWayBelowIso_toHom_apply {D : DCPO.{v, u, t}} (β : SmallBasis D)
    (x : D.carrier) :
    β.idlWayBelowIso.toHom.toFun x = β.ddsetWayBelowIdeal x := rfl

@[simp] theorem SmallBasis.idlWayBelowIso_invHom_apply {D : DCPO.{v, u, t}} (β : SmallBasis D)
    (I : RoundIdeal β.wayBelowAbstractBasis) :
    β.idlWayBelowIso.invHom.toFun I = idlMediatingMap (B := β.wayBelowAbstractBasis) β.toFun
      (fun _ _ hab ↦ le_of_wayBelow ((β.wayBelowAbstractBasis_lt _ _).mp hab)) I := rfl

/-! ### Ideal completion with respect to `≤_β` (Sec. 8.3.2, ll. 3962–4024) -/

/-- Lemma `\label{below-abstract-basis}` (Sec. 8.3.2, ll. 3964–3980):
a small basis `β` on `D` equips `β.idx` with the structure of a reflexive abstract `v`-basis under
the `v`-small relation equivalent to `D.Le (β.toFun b) (β.toFun c)` via `β.toLocalSmall`. -/
def SmallBasis.leAbstractBasis {D : DCPO.{v, u, t}} (β : SmallBasis D) : AbstractBasis.{v} :=
  abstractBasis_of_reflexive
    (fun b c : β.idx ↦ (β.toLocalSmall (β.toFun b) (β.toFun c)).1)
    (fun b c ↦ isProp_equiv_left (β.toLocalSmall (β.toFun b) (β.toFun c)).2
      (D.toPoset.leWitness_isProp _ _))
    (fun {x y z} hxy hyz ↦
      (β.toLocalSmall (β.toFun x) (β.toFun z)).2.symm (Omega.witnessOfHolds (D.le_trans
        (Omega.holdsOfWitness ((β.toLocalSmall (β.toFun x) (β.toFun y)).2 hxy))
        (Omega.holdsOfWitness ((β.toLocalSmall (β.toFun y) (β.toFun z)).2 hyz)))))
    (fun x ↦ (β.toLocalSmall (β.toFun x) (β.toFun x)).2.symm
      (Omega.witnessOfHolds (D.le_refl (β.toFun x))))

@[simp] theorem SmallBasis.leAbstractBasis_B {D : DCPO.{v, u, t}} (β : SmallBasis D) :
    β.leAbstractBasis.B = β.idx := rfl

@[simp] theorem SmallBasis.leAbstractBasis_lt {D : DCPO.{v, u, t}} (β : SmallBasis D)
    (b c : β.idx) :
    β.leAbstractBasis.lt b c ↔ D.Le (β.toFun b) (β.toFun c) :=
  (abstractBasis_of_reflexive_lt _ _ _ _ b c).trans
    ((⟨fun ⟨w⟩ ↦ ⟨(β.toLocalSmall (β.toFun b) (β.toFun c)).2 w⟩,
       fun ⟨w⟩ ↦ ⟨(β.toLocalSmall (β.toFun b) (β.toFun c)).2.symm w⟩⟩ :
        Nonempty (β.toLocalSmall (β.toFun b) (β.toFun c)).1 ↔
          Nonempty (D.LeWitness (β.toFun b) (β.toFun c))).trans
      (D.toPoset.le_iff_witness).symm)

/-- Reflexivity of `β.leAbstractBasis.lt`. -/
theorem SmallBasis.leAbstractBasis_refl {D : DCPO.{v, u, t}} (β : SmallBasis D) (b : β.idx) :
    β.leAbstractBasis.lt b b :=
  (β.leAbstractBasis_lt b b).mpr (D.le_refl (β.toFun b))

/-- Every `ddsetSubset β x` is a round ideal of `β.leAbstractBasis`
(Sec. 8.3.2, ll. 3993–3997). -/
def SmallBasis.ddsetLeIdeal {D : DCPO.{v, u, t}} (β : SmallBasis D) (x : D.carrier) :
    RoundIdeal β.leAbstractBasis :=
  RoundIdeal.ofSubset (ddsetSubset β x) (by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rcases β.nullary_interpolation x with ⟨b, hb⟩
      exact ⟨b, (ddsetSubset_holds β x b).mpr hb⟩
    · exact ddsetSubset_semidirected_of_wayBelow β
        (fun b c ↦ β.leAbstractBasis.lt b c) x
        (fun b c h ↦ (β.leAbstractBasis_lt b c).mpr (le_of_wayBelow h))
    · intro a b hb hab
      exact ddsetSubset_lower_of_le β (fun u v ↦ β.leAbstractBasis.lt u v) x
        (fun u v huv ↦ (β.leAbstractBasis_lt u v).mp huv) a b hb hab)

@[simp] theorem SmallBasis.ddsetLeIdeal_subset {D : DCPO.{v, u, t}} (β : SmallBasis D)
    (x : D.carrier) :
    (β.ddsetLeIdeal x).subset = ddsetSubset β x := rfl

@[simp] theorem SmallBasis.ddsetLeIdeal_mem {D : DCPO.{v, u, t}} (β : SmallBasis D)
    (x : D.carrier) (b : β.idx) :
    (β.ddsetLeIdeal x).mem b ↔ WayBelow D (β.toFun b) x :=
  (RoundIdeal.mem_def (β.ddsetLeIdeal x) b).trans (ddsetSubset_holds β x b)

/-- `β.ddsetLeIdeal` is Scott continuous from `D` to `idlDCPO β.leAbstractBasis`. -/
theorem SmallBasis.ddsetLeIdeal_scottContinuous {D : DCPO.{v, u, t}} (β : SmallBasis D) :
    ScottContinuous D (idlDCPO β.leAbstractBasis) β.ddsetLeIdeal :=
  fun α hdir ↦ isSupremum_idl_of_powerset (ddsetSubset_scottContinuous β α hdir)

/-- Bundled Scott continuous map `D → idlDCPO β.leAbstractBasis`. -/
def SmallBasis.ddsetLeHom {D : DCPO.{v, u, t}} (β : SmallBasis D) :
    ScottContinuousHom D (idlDCPO β.leAbstractBasis) where
  toFun := β.ddsetLeIdeal
  continuous' := PLift.up β.ddsetLeIdeal_scottContinuous

@[simp] theorem SmallBasis.ddsetLeHom_apply {D : DCPO.{v, u, t}} (β : SmallBasis D)
    (x : D.carrier) :
    β.ddsetLeHom.toFun x = β.ddsetLeIdeal x := rfl

/-- Theorem `\label{Idl-iso-algebraic}` (Sec. 8.3.2, ll. 3982–4016), part 1:
`β.ddsetLeIdeal` and the mediating map `idlMediatingHom β.toFun _` form an embedding-projection
pair from `D` to the algebraic dcpo `idlDCPO β.leAbstractBasis`. -/
def SmallBasis.idlLeEPPair {D : DCPO.{v, u, t}} (β : SmallBasis D) :
    EPPair D (idlDCPO β.leAbstractBasis) :=
  let hf : ∀ ⦃a b : β.leAbstractBasis.B⦄,
      β.leAbstractBasis.lt a b → D.Le (β.toFun a) (β.toFun b) :=
    fun _ _ hab ↦ (β.leAbstractBasis_lt _ _).mp hab
  { embedding := β.ddsetLeHom
    projection := idlMediatingHom (B := β.leAbstractBasis) β.toFun hf
    sectionSpec := fun x ↦ PLift.up (by
      let e : { b : β.leAbstractBasis.B // (β.ddsetLeIdeal x).mem b } ≃ β.ddset x :=
        { toFun := fun ⟨b, hb⟩ ↦ ⟨b, PLift.up ((β.ddsetLeIdeal_mem x b).mp hb)⟩
          invFun := fun ⟨b, ⟨hb⟩⟩ ↦ ⟨b, (β.ddsetLeIdeal_mem x b).mpr hb⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, ⟨_⟩⟩ ↦ rfl }
      exact idlMediatingMap_eq_of_ddsetEquiv β β.toFun hf e
        (fun p ↦ β.ddsetFam_apply x (e p)))
    deflationSpec := PLift.up (fun I ↦ by
      obtain ⟨hdir, hsup⟩ := idlMediatingMap_eq_subsetFamily_sup β (B := β.leAbstractBasis)
        β.toFun hf I I.subset (totalSpaceEquivSubtype I.subset).symm (fun _ ↦ rfl)
      have hsub := ddsetSubset_sup_le_of_lower β I.subset hdir fun b c hbc hc ↦
        (RoundIdeal.mem_def I b).mpr
          (I.lower ((RoundIdeal.mem_def I c).mpr hc) ((β.leAbstractBasis_lt b c).mpr hbc))
      change (idlDCPO β.leAbstractBasis).Le
        (β.ddsetLeIdeal (idlMediatingMap (B := β.leAbstractBasis) β.toFun hf I)) I
      rw [← hsup] at hsub
      refine (idlDCPO_le_iff _ _).mpr fun b hb ↦ ?_
      have hb' := (ddsetSubset_holds β _ b).mpr ((β.ddsetLeIdeal_mem _ b).mp hb)
      exact (RoundIdeal.mem_def I b).mpr ((powersetDCPO_le_iff _ _).mp hsub b hb')) }

@[simp] theorem SmallBasis.idlLeEPPair_embedding {D : DCPO.{v, u, t}} (β : SmallBasis D) :
    β.idlLeEPPair.embedding = β.ddsetLeHom := rfl

@[simp] theorem SmallBasis.idlLeEPPair_projection {D : DCPO.{v, u, t}} (β : SmallBasis D) :
    β.idlLeEPPair.projection = idlMediatingHom (B := β.leAbstractBasis) β.toFun
      (fun _ _ hab ↦ (β.leAbstractBasis_lt _ _).mp hab) := rfl

/-- Corollary of `\label{Idl-iso-algebraic}` (ll. 3986–3987):
`D` is a continuous retract of `idlDCPO β.leAbstractBasis`. -/
def SmallBasis.idlLeRetract {D : DCPO.{v, u, t}} (β : SmallBasis D) :
    ContinuousRetract D (idlDCPO β.leAbstractBasis) :=
  β.idlLeEPPair.toContinuousRetract

/-- Theorem `\label{Idl-iso-algebraic}` (Sec. 8.3.2, ll. 3989–3990, 4018–4024), part 2:
when `κ` is a small compact basis, `κ.toSmallBasis.idlLeEPPair` is an isomorphism of `v`-dcpos. -/
def SmallCompactBasis.idlLeIso {D : DCPO.{v, u, t}} (κ : SmallCompactBasis D) :
    DCPOIso D (idlDCPO κ.toSmallBasis.leAbstractBasis) :=
  let β := κ.toSmallBasis
  let ep := β.idlLeEPPair
  let hf : ∀ ⦃a b : β.leAbstractBasis.B⦄,
      β.leAbstractBasis.lt a b → D.Le (β.toFun a) (β.toFun b) :=
    fun _ _ hab ↦ (β.leAbstractBasis_lt _ _).mp hab
  { toHom := ep.embedding
    invHom := ep.projection
    leftInv := ep.sectionSpec
    rightInv := fun I ↦ PLift.up (by
      obtain ⟨hdir, hsup⟩ := idlMediatingMap_eq_subsetFamily_sup β (B := β.leAbstractBasis)
        β.toFun hf I I.subset (totalSpaceEquivSubtype I.subset).symm (fun _ ↦ rfl)
      have heq_sub : ddsetSubset β (idlMediatingMap (B := β.leAbstractBasis) β.toFun hf I) =
          I.subset := by
        rw [hsup]
        refine ddsetSubset_sup_eq_of_lower_of_round β I.subset hdir ?_ ?_
        · intro b c hbc hc
          exact (RoundIdeal.mem_def I b).mpr
            (I.lower ((RoundIdeal.mem_def I c).mpr hc) ((β.leAbstractBasis_lt b c).mpr hbc))
        · intro b hb
          exact ⟨b, hb, (isCompact_iff D (κ.toFun b)).mp (κ.isCompact b)⟩
      exact RoundIdeal.ext fun b ↦
        (β.ddsetLeIdeal_mem (idlMediatingMap (B := β.leAbstractBasis) β.toFun hf I) b).trans
          ((ddsetSubset_holds β _ b).symm.trans
            (heq_sub ▸ (RoundIdeal.mem_def I b).symm))) }

@[simp] theorem SmallCompactBasis.idlLeIso_toHom {D : DCPO.{v, u, t}} (κ : SmallCompactBasis D) :
    κ.idlLeIso.toHom = κ.toSmallBasis.idlLeEPPair.embedding := rfl

@[simp] theorem SmallCompactBasis.idlLeIso_invHom {D : DCPO.{v, u, t}} (κ : SmallCompactBasis D) :
    κ.idlLeIso.invHom = κ.toSmallBasis.idlLeEPPair.projection := rfl

/-! ### Presentation and universe-lowering corollaries (Sec. 8.3, ll. 4026–4043) -/

/-- Underlying continuous retract of a dcpo isomorphism. -/
def DCPOIso.toContinuousRetract {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (φ : DCPOIso D E) : ContinuousRetract D E where
  sectionHom := φ.toHom
  retractionHom := φ.invHom
  retractSpec := φ.leftInv

/-- Final Corollary (i) (Sec. 8.3, ll. 4031–4032):
`D` has a small basis iff `D` is isomorphic to `idlDCPO B` for an abstract `v`-basis `B`. -/
theorem hasSmallBasis_iff_exists_iso_idl (D : DCPO.{v, u, t}) :
    HasSmallBasis D ↔ ∃ B : AbstractBasis.{v}, Nonempty (DCPOIso D (idlDCPO B)) := by
  constructor
  · intro h
    rcases (hasSmallBasis_iff_nonempty D).mp h with ⟨β⟩
    exact ⟨β.wayBelowAbstractBasis, ⟨β.idlWayBelowIso⟩⟩
  · rintro ⟨B, ⟨φ⟩⟩
    exact HasSmallBasis.ofRetract φ.toContinuousRetract (idlDCPO_hasSmallBasis B)

/-- Final Corollary (ii) (Sec. 8.3, ll. 4033–4035):
`D` has a small compact basis iff `D` is isomorphic to `idlDCPO B` for a reflexive abstract
`v`-basis `B`. -/
theorem hasSmallCompactBasis_iff_exists_iso_idl_refl (D : DCPO.{v, u, t}) :
    HasSmallCompactBasis D ↔
      ∃ B : AbstractBasis.{v}, (∀ b : B.B, B.lt b b) ∧ Nonempty (DCPOIso D (idlDCPO B)) := by
  constructor
  · intro h
    rcases (hasSmallCompactBasis_iff_nonempty D).mp h with ⟨κ⟩
    exact ⟨κ.toSmallBasis.leAbstractBasis, κ.toSmallBasis.leAbstractBasis_refl, ⟨κ.idlLeIso⟩⟩
  · rintro ⟨B, hrefl, ⟨φ⟩⟩
    exact ((idlDCPO_smallCompactBasis_of_refl hrefl).ofIso φ).hasSmallCompactBasis

/-- A continuous retract of a `v`-dcpo with a small compact basis has a small basis. -/
theorem hasSmallBasis_of_retract_hasSmallCompactBasis
    {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (R : ContinuousRetract D E) (hE : HasSmallCompactBasis E) : HasSmallBasis D := by
  rcases (hasSmallCompactBasis_iff_nonempty E).mp hE with ⟨κ⟩
  exact HasSmallBasis.ofRetract R κ.toSmallBasis.hasSmallBasis

/-- Final Corollary (iii) (Sec. 8.3, ll. 4036–4037):
`D` has a small basis iff it is a continuous retract of a `v`-dcpo (in `DCPO.{v, v + 1, v}`)
with a small compact basis. -/
theorem hasSmallBasis_iff_exists_retract_smallCompactBasis (D : DCPO.{v, u, t}) :
    HasSmallBasis D ↔
      ∃ (E : DCPO.{v, v + 1, v}), HasSmallCompactBasis E ∧ Nonempty (ContinuousRetract D E) := by
  constructor
  · intro h
    rcases (hasSmallBasis_iff_nonempty D).mp h with ⟨β⟩
    exact ⟨idlDCPO β.leAbstractBasis,
      idlDCPO_hasSmallCompactBasis_of_refl β.leAbstractBasis_refl,
      ⟨β.idlLeRetract⟩⟩
  · rintro ⟨E, hE, ⟨R⟩⟩
    exact hasSmallBasis_of_retract_hasSmallCompactBasis R hE

/-- Final Corollary (iii), algebraic retract consequence (Sec. 8.3, l. 4039):
every dcpo with a small basis is continuous and a continuous retract of an algebraic `v`-dcpo. -/
theorem hasSmallBasis_implies_retract_algebraic {D : DCPO.{v, u, t}} (hD : HasSmallBasis D) :
    IsContinuous D ∧
      ∃ E : DCPO.{v, v + 1, v}, IsAlgebraic E ∧ Nonempty (ContinuousRetract D E) := by
  rcases (hasSmallBasis_iff_exists_retract_smallCompactBasis D).mp hD with ⟨E, hE, hR⟩
  exact ⟨hD.isContinuous, E, hE.isAlgebraic, hR⟩

/-- Final Corollary, universe-lowering remark (Sec. 8.3, ll. 4041–4042):
every `v`-dcpo with a small basis is isomorphic to a locally small `v`-dcpo in `DCPO.{v, v + 1, v}`
whose carrier lies in `Type (v + 1)` and whose order takes values in `Omega.{v}`. -/
theorem exists_iso_small_carrier_of_hasSmallBasis {D : DCPO.{v, u, t}} (hD : HasSmallBasis D) :
    ∃ E : DCPO.{v, v + 1, v}, Nonempty (LocalSmall.{v, v + 1, v} E) ∧ Nonempty (DCPOIso D E) := by
  rcases (hasSmallBasis_iff_nonempty D).mp hD with ⟨β⟩
  exact ⟨idlDCPO β.wayBelowAbstractBasis,
    ⟨idlDCPO_locallySmall β.wayBelowAbstractBasis⟩,
    ⟨β.idlWayBelowIso⟩⟩

/-! ### Concrete intended-domain benchmarks -/

/-- Benchmark 1 on `omegaDCPO_smallCompactBasis.{0}`: `ddsetSubset` separates `Omega.zero` and
`Omega.one`, `idlLeIso` maps them to distinct round ideals in `idlDCPO leAbstractBasis`, and
`omegaDCPO.{0}` satisfies the reflexive ideal presentation characterization. -/
theorem omegaIdl_benchmark_examples :
    let κ := omegaDCPO_smallCompactBasis.{0}
    ((ddsetSubset κ.toSmallBasis Omega.zero).eval TwoU.zero).Holds ∧
    ¬ ((ddsetSubset κ.toSmallBasis Omega.zero).eval TwoU.one).Holds ∧
    ((ddsetSubset κ.toSmallBasis Omega.one).eval TwoU.one).Holds ∧
    κ.idlLeIso.toHom.toFun Omega.zero ≠ κ.idlLeIso.toHom.toFun Omega.one ∧
    κ.idlLeIso.invHom.toFun (κ.idlLeIso.toHom.toFun Omega.one) = Omega.one := by
  let κ := omegaDCPO_smallCompactBasis.{0}
  have h00 : ((ddsetSubset κ.toSmallBasis Omega.zero).eval TwoU.zero).Holds :=
    (ddsetSubset_holds κ.toSmallBasis Omega.zero TwoU.zero).mpr
      ((isCompact_iff _ _).mp (κ.isCompact TwoU.zero))
  have h10 : ¬ ((ddsetSubset κ.toSmallBasis Omega.zero).eval TwoU.one).Holds := by
    intro h
    have hle : omegaDCPO.{0}.toDCPO.Le Omega.one Omega.zero :=
      le_of_wayBelow ((ddsetSubset_holds κ.toSmallBasis Omega.zero TwoU.one).mp h)
    exact Omega.holds_zero ((omegaDCPO_le_iff _ _).mp hle Omega.holds_one_intro)
  have h11 : ((ddsetSubset κ.toSmallBasis Omega.one).eval TwoU.one).Holds :=
    (ddsetSubset_holds κ.toSmallBasis Omega.one TwoU.one).mpr
      ((isCompact_iff _ _).mp (κ.isCompact TwoU.one))
  have hne : κ.idlLeIso.toHom.toFun Omega.zero ≠ κ.idlLeIso.toHom.toFun Omega.one := by
    intro heq
    have hm : (κ.toSmallBasis.ddsetLeIdeal Omega.zero).mem TwoU.one := by
      change (κ.idlLeIso.toHom.toFun Omega.zero).mem TwoU.one
      rw [heq]
      exact (κ.toSmallBasis.ddsetLeIdeal_mem Omega.one TwoU.one).mpr
        ((ddsetSubset_holds κ.toSmallBasis Omega.one TwoU.one).mp h11)
    exact h10 ((ddsetSubset_holds κ.toSmallBasis Omega.zero TwoU.one).mpr
      ((κ.toSmallBasis.ddsetLeIdeal_mem Omega.zero TwoU.one).mp hm))
  exact ⟨h00, h10, h11, hne, (κ.idlLeIso.leftInv Omega.one).down⟩

/-- Benchmark 2 on `powersetDCPO_smallCompactBasis.{0} Nat`: `ddsetSubset` separates
`Powerset.singleton 0` and `listToPowerset [0, 1]`, and `idlLeIso` embeds their order relation
faithfully into `idlDCPO leAbstractBasis`. -/
theorem powersetNatIdl_benchmark_examples :
    let κ := powersetDCPO_smallCompactBasis.{0} Nat
    let s0 := Powerset.singleton.{0, 0} (0 : Nat)
    let s01 := listToPowerset.{0, 0} ([0, 1] : List Nat)
    ((ddsetSubset κ.toSmallBasis s0).eval [0]).Holds ∧
    ¬ ((ddsetSubset κ.toSmallBasis s0).eval [0, 1]).Holds ∧
    ((ddsetSubset κ.toSmallBasis s01).eval [0, 1]).Holds ∧
    (idlDCPO κ.toSmallBasis.leAbstractBasis).Le
      (κ.idlLeIso.toHom.toFun s0) (κ.idlLeIso.toHom.toFun s01) ∧
    κ.idlLeIso.toHom.toFun s0 ≠ κ.idlLeIso.toHom.toFun s01 := by
  let κ := powersetDCPO_smallCompactBasis.{0} Nat
  let s0 := Powerset.singleton.{0, 0} (0 : Nat)
  let s01 := listToPowerset.{0, 0} ([0, 1] : List Nat)
  have hs0_0 : ((ddsetSubset κ.toSmallBasis s0).eval [0]).Holds := by
    refine (ddsetSubset_holds κ.toSmallBasis s0 [0]).mpr ?_
    refine le_wayBelow_le ((powersetDCPO.{0, 0} Nat).toDCPO.le_refl (listToPowerset.{0, 0} [0]))
      ((isCompact_iff _ _).mp (κ.isCompact [0])) ?_
    refine (powersetDCPO_le_iff _ _).mpr fun n hn ↦ ?_
    change ((listToPowerset.{0, 0} [0]).eval n).Holds at hn
    rw [listToPowerset_holds, List.mem_singleton] at hn
    exact (Powerset.mem_singleton 0 n).mpr hn
  have hns0_01 : ¬ ((ddsetSubset κ.toSmallBasis s0).eval [0, 1]).Holds := by
    intro h
    have hle := le_of_wayBelow ((ddsetSubset_holds κ.toSmallBasis s0 [0, 1]).mp h)
    have hmem : ((listToPowerset.{0, 0} [0, 1]).eval 1).Holds :=
      (listToPowerset_holds [0, 1] 1).mpr (by decide)
    have h10 := (Powerset.mem_singleton 0 1).mp ((powersetDCPO_le_iff _ _).mp hle 1 hmem)
    exact Nat.one_ne_zero h10
  have hs01_01 : ((ddsetSubset κ.toSmallBasis s01).eval [0, 1]).Holds :=
    (ddsetSubset_holds κ.toSmallBasis s01 [0, 1]).mpr
      ((isCompact_iff _ _).mp (κ.isCompact [0, 1]))
  have hle_sub : (powersetDCPO.{0, 0} Nat).toDCPO.Le s0 s01 :=
    (powersetDCPO_le_iff s0 s01).mpr fun n hn ↦ by
      rw [Powerset.mem_singleton] at hn
      subst hn
      exact (listToPowerset_holds [0, 1] 0).mpr (by decide)
  have hle_idl : (idlDCPO κ.toSmallBasis.leAbstractBasis).Le
      (κ.idlLeIso.toHom.toFun s0) (κ.idlLeIso.toHom.toFun s01) :=
    κ.idlLeIso.toHom.monotone hle_sub
  have hne : κ.idlLeIso.toHom.toFun s0 ≠ κ.idlLeIso.toHom.toFun s01 := by
    intro heq
    have hm : (κ.toSmallBasis.ddsetLeIdeal s0).mem [0, 1] := by
      change (κ.idlLeIso.toHom.toFun s0).mem [0, 1]
      rw [heq]
      exact (κ.toSmallBasis.ddsetLeIdeal_mem s01 [0, 1]).mpr
        ((ddsetSubset_holds κ.toSmallBasis s01 [0, 1]).mp hs01_01)
    exact hns0_01 ((ddsetSubset_holds κ.toSmallBasis s0 [0, 1]).mpr
      ((κ.toSmallBasis.ddsetLeIdeal_mem s0 [0, 1]).mp hm))
  exact ⟨hs0_0, hns0_01, hs01_01, hle_idl, hne⟩

/-- Benchmark 3 on `dyadicsAbstractBasis`: `idlDCPO dyadicsAbstractBasis` is a continuous,
non-algebraic `U_0`-dcpo with a small basis `dyadicsIdl_smallBasis` whose `wayBelowAbstractBasis`
inherits strict pairs from `Dyadic.lt` without reflexivity while its `leAbstractBasis` embeds
`idlDCPO dyadicsAbstractBasis` as a retract of an algebraic `U_0`-dcpo. -/
theorem dyadicsIdl_presentation_benchmark_examples :
    IsContinuous (idlDCPO dyadicsAbstractBasis) ∧
    ¬ IsAlgebraic (idlDCPO dyadicsAbstractBasis) ∧
    ¬ HasSmallCompactBasis (idlDCPO dyadicsAbstractBasis) ∧
    (∃ a b : dyadicsIdl_smallBasis.wayBelowAbstractBasis.B,
      dyadicsIdl_smallBasis.wayBelowAbstractBasis.lt a b) ∧
    (∀ b : dyadicsIdl_smallBasis.wayBelowAbstractBasis.B,
      ¬ dyadicsIdl_smallBasis.wayBelowAbstractBasis.lt b b) ∧
    (∀ b : dyadicsIdl_smallBasis.leAbstractBasis.B,
      dyadicsIdl_smallBasis.leAbstractBasis.lt b b) ∧
    IsAlgebraic (idlDCPO dyadicsIdl_smallBasis.leAbstractBasis) ∧
    Nonempty (ContinuousRetract (idlDCPO dyadicsAbstractBasis)
      (idlDCPO dyadicsIdl_smallBasis.leAbstractBasis)) := by
  have hxy : ∃ a b : dyadicsIdl_smallBasis.wayBelowAbstractBasis.B,
      dyadicsIdl_smallBasis.wayBelowAbstractBasis.lt a b := by
    have hex : ∃ x y : Dyadic, Dyadic.lt x y := ⟨_, _, dyadics_benchmark_examples.1⟩
    rcases hex with ⟨a, b, hab⟩
    refine ⟨a, b, (dyadicsIdl_smallBasis.wayBelowAbstractBasis_lt a b).mpr ?_⟩
    change WayBelow (idlDCPO dyadicsAbstractBasis)
      ((idlDCPO_smallBasis dyadicsAbstractBasis).toFun a)
      ((idlDCPO_smallBasis dyadicsAbstractBasis).toFun b)
    rw [idlDCPO_smallBasis_toFun]
    exact principalIdeal_wayBelow_of_mem ((principalIdeal_mem_iff dyadicsAbstractBasis a b).mpr hab)
  have hnirr : ∀ b : dyadicsIdl_smallBasis.wayBelowAbstractBasis.B,
      ¬ dyadicsIdl_smallBasis.wayBelowAbstractBasis.lt b b := fun b hbb ↦ by
    have hwb : WayBelow (idlDCPO dyadicsAbstractBasis)
        (dyadicsIdl_smallBasis.toFun b) (dyadicsIdl_smallBasis.toFun b) :=
      (dyadicsIdl_smallBasis.wayBelowAbstractBasis_lt b b).mp hbb
    change WayBelow (idlDCPO dyadicsAbstractBasis)
      ((idlDCPO_smallBasis dyadicsAbstractBasis).toFun b)
      ((idlDCPO_smallBasis dyadicsAbstractBasis).toFun b) at hwb
    rw [idlDCPO_smallBasis_toFun] at hwb
    exact dyadicsIdl_no_compact_elements _ hwb
  exact ⟨dyadicsIdl_isContinuous,
    dyadicsIdl_not_isAlgebraic,
    dyadicsIdl_not_hasSmallCompactBasis,
    hxy,
    hnirr,
    dyadicsIdl_smallBasis.leAbstractBasis_refl,
    idlDCPO_isAlgebraic_of_refl dyadicsIdl_smallBasis.leAbstractBasis_refl,
    ⟨dyadicsIdl_smallBasis.idlLeRetract⟩⟩

end
end Papers.arxiv_2407_06956
