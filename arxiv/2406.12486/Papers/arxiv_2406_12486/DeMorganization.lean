module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Arrieta, "The DeMorganization of a
   locale", arXiv:2406.12486, https://arxiv.org/abs/2406.12486. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Order.Frame.ExtremallyDisconnected

/-!
# The Booleanization and DeMorganization of a Locale

Formalizes the algebraic and geometric theory of the Booleanization and DeMorganization sublocales
of a frame `L` (`[Order.Frame L]`) from Igor Arrieta, *The DeMorganization of a locale*
(`arXiv:2406.12486`, `DeMorganization_final_revised.tex`).

Every locale `L` admits a least dense sublocale `Sublocale.booleanization`, whose carrier coincides
with `{aᶜ | a : L}` and which equals the intersection of all dense open sublocales
`⨅ (a : L) (_ : aᶜ = ⊥), Sublocale.openSublocale a = ⨅ a : L, Sublocale.openSublocale (a ⊔ aᶜ)`,
making `Sublocale.booleanization` fitted. Replacing `a ⊔ aᶜ` by `aᶜ ⊔ aᶜᶜ` defines the
DeMorganization sublocale `Sublocale.demorganization = ⨅ a : L, Sublocale.openSublocale (aᶜ ⊔ aᶜᶜ)`,
which is fitted and forms the greatest dense extremally disconnected sublocale of `L`. On the
extremally disconnected non-Boolean frame `Fin 3`, `Sublocale.booleanization` lies strictly below
`Sublocale.demorganization`, while for the open-set frame `TopologicalSpace.Opens X` of any sober
space `X`, `Sublocale.demorganization` is pointless (`IsEmpty (Locale.PT _)`) if and only if every
point of `X` lies in the topological frontier of a regular open subset (realized concretely on `ℝ`).

## Main declarations

- `Order.himp_inf_left`, `Order.inf_eq_inf_iff_himp_eq_himp`, `Order.sup_inf_himp_eq`,
  `Order.himp_himp_himp`, `Order.compl_eq_bot_iff_exists_eq_sup_compl`: Heyting implication laws and
  the `b ⊔ bᶜ` characterization of dense elements (`aᶜ = ⊥`).
- `Sublocale.coe_booleanization_eq_range_compl`,
  `Sublocale.booleanization_eq_sInf_image_dense_openSublocale`,
  `Sublocale.booleanization_eq_sInf_dense_openSublocale`,
  `Sublocale.booleanization_eq_iInf_dense_openSublocale`, `Sublocale.isFitted_booleanization`,
  `Sublocale.booleanization_eq_iInf_openSublocale_sup_compl`: pseudocomplement-range carrier,
  dense-open-sublocale intersection formulas, and fittedness of `Sublocale.booleanization`.
- `Sublocale.demorganization`, `Sublocale.demorganization_def`, `Sublocale.mem_demorganization_iff`,
  `Sublocale.coe_demorganization`: the DeMorganization sublocale
  `⨅ a : L, Sublocale.openSublocale (aᶜ ⊔ aᶜᶜ)` and its membership API.
- `Sublocale.isDense_demorganization`,
  `Sublocale.instIsExtremallyDisconnectedFrameDemorganization`,
  `Sublocale.le_demorganization_of_isDense`, `Sublocale.isGreatest_demorganization`,
  `Sublocale.isFitted_demorganization`: density, extremal disconnectedness, universal maximality
  among dense extremally disconnected sublocales, and fittedness of `Sublocale.demorganization`.
- `Sublocale.booleanization_le_demorganization`, `Sublocale.demorganization_eq_top_iff`,
  `Sublocale.demorganization_eq_top`, `Sublocale.booleanization_lt_demorganization_fin_three`:
  inclusion `Sublocale.booleanization ≤ Sublocale.demorganization`, characterization of
  `Sublocale.demorganization = ⊤`, and strict separation witness on `Fin 3`.
- `TopologicalSpace.Opens.isEmpty_pt_demorganization_iff_forall_mem_frontier_regularOpen`,
  `TopologicalSpace.Opens.isEmpty_pt_demorganization_iff_forall_mem_frontier_interior_closure`,
  `TopologicalSpace.Opens.exists_isRegular_and_mem_frontier_real`,
  `TopologicalSpace.Opens.isEmpty_pt_demorganization_real`: characterization of pointless
  spatial DeMorganizations via frontiers of regular open sets, and intended-domain witness on `ℝ`.

## Source correspondence

- `DeMorganization_final_revised.tex`:
  - `sect2` (Preliminaries):
    - Frame `L`, Heyting implication `→`, pseudocomplement `a* = a → 0`, dense elements (`a* = 0`),
      and dense frame homomorphisms: `Order.Frame`, `HImp.himp`, `le_himp_iff`, `Compl.compl`,
      `himp_bot`, `Sublocale.isDense_openSublocale_iff`, `FrameHom.IsDense`, `FrameHom.isDense_iff`.
    - `H1`: `top_himp`.
    - `H2`: `himp_eq_top_iff`.
    - `H3`: `le_himp`.
    - `H4`: `Order.himp_inf_left`.
    - `H5`: `inf_himp`.
    - `H6`: `Order.inf_eq_inf_iff_himp_eq_himp`.
    - `H7`: `himp_himp`, `himp_left_comm`.
    - `H8`: `Order.sup_inf_himp_eq`, `Nucleus.closedNucleus_inf_openNucleus`.
    - `H9`: `le_himp_himp`.
    - `H10`: `Order.himp_himp_himp`.
    - `H11`: `iSup_himp_eq`, `sup_himp_distrib`.
    - `H12`: `himp_iInf_eq`, `himp_inf_distrib`.
    - `subsect.sublocales`: sublocales, restriction surjection `ν_S`, coframe structure on `S(L)`,
      infima as intersections, void and total sublocales `O = {1}` and `L`, closed and open
      sublocales `𝔠(a)` and `𝔬(a)` with complementation and join/meet laws (`identities.basic`),
      closure `S̄ = 𝔠(⋀ S)`, dense sublocales and inherited pseudocomplements, fitted sublocales and
      fitting, points `p`, two-element sublocales `𝔟(p) = {1, p}`, and isolated points: `Sublocale`,
      `Sublocale.sInf_mem`, `Sublocale.himp_mem`, `Sublocale.restrict`, `Sublocale.giRestrict`,
      `Sublocale.toNucleus`, `Sublocale.instCoframe`, `Sublocale.coe_sInf_set`,
      `Sublocale.coe_iInf_set`, `Sublocale.coe_bot`, `Sublocale.coe_top`,
      `Sublocale.closedSublocale`, `Sublocale.coe_closedSublocale`, `Sublocale.openSublocale`,
      `Sublocale.coe_openSublocale`, `Sublocale.isCompl_closedSublocale_openSublocale`,
      `Sublocale.closedSublocale_sSup`, `Sublocale.closedSublocale_iSup`,
      `Sublocale.closedSublocale_inf_eq_sup`, `Sublocale.openSublocale_sSup`,
      `Sublocale.openSublocale_iSup`, `Sublocale.openSublocale_inf`, `Sublocale.closure`,
      `Sublocale.closure_eq_closedSublocale_sInf`, `Sublocale.IsDense`,
      `Sublocale.closure_eq_top_iff_sInf_eq_bot`, `Sublocale.closure_eq_top_iff_isDense`,
      `Sublocale.IsDense.coe_compl`, `Sublocale.isDense_openSublocale_iff`, `Sublocale.fitting`,
      `Sublocale.IsFitted`, `Sublocale.isFitted_iff_exists_sInf_openSublocale`,
      `Sublocale.isFitted_fitting`, `Sublocale.fitting_le_of_isFitted`, `InfPrime`, `Locale.PT`,
      `Locale.PT.orderIsoInfPrimeDual`, `Sublocale.codenseSublocale`,
      `Sublocale.coe_codenseSublocale_of_infPrime`, `Sublocale.infPrime_iff_coe_codenseSublocale`,
      `Order.IsIsolatedPoint`, `Locale.PT.IsIsolated`, `Order.HasNoIsolatedPoints`.
    - `LocM`: `Sublocale.restrict_coe_himp_eq`, `Sublocale.toNucleus_himp_eq`.
    - `ext`: `Order.IsExtremallyDisconnectedFrame`, `Order.isExtremallyDisconnectedFrame_iff`,
      `Order.isExtremallyDisconnectedFrame_iff_compl_sup_compl_compl`,
      `Order.isExtremallyDisconnectedFrame_iff_closure_openSublocale_eq_compl_compl`,
      `Order.isExtremallyDisconnectedFrame_iff_forall_exists_closure_openSublocale_eq`,
      `TopologicalSpace.Opens.isExtremallyDisconnectedFrame_iff`.
    - Metric locales (`D1`–`D4`, admissible diameters, `b ◁_ε a`, `b ≺ a`, regularity of metric
      locales): `Order.IsPreMetricDiameter`, `Order.PreMetricDiameter`,
      `Order.PreMetricDiameter.map_bot`, `Order.PreMetricDiameter.monotone`,
      `Order.PreMetricDiameter.map_sup_le`, `Order.PreMetricDiameter.sSup_lt_eq_top`,
      `Order.DiamApprox`, `Order.PreMetricDiameter.le_of_diamApprox`, `Order.IsAdmissibleDiameter`,
      `Order.IsMetricDiameter`, `Order.MetricDiameter`, `Order.IsMetrizableFrame`,
      `Order.RatherBelow`, `Order.IsRegularFrame`, `Order.MetricDiameter.isRegularFrame`,
      `Order.IsMetrizableFrame.toIsRegularFrame` (`PaperLib.Order.Frame.Regular`,
      `PaperLib.Order.Frame.Metric`).
  - `sect3` (The Booleanization of a locale):
    - Carrier characterizations `B_L = {a | a = a**} = {a* | a ∈ L}` and Isbell's density / unique
      dense Boolean sublocale properties: `Sublocale.isDense_iff_booleanization_le`,
      `Sublocale.isDense_and_isBoolean_iff`, `Sublocale.coe_booleanization`,
      `Sublocale.coe_booleanization_eq_range_compl`.
    - `boolean1`: `Sublocale.booleanization_eq_sInf_image_dense_openSublocale`,
      `Sublocale.booleanization_eq_sInf_dense_openSublocale`,
      `Sublocale.booleanization_eq_iInf_dense_openSublocale`, `Sublocale.isFitted_booleanization`.
    - Unlabelled dense-element observation (`a* = 0 ↔ ∃ b, a = b ∨ b*` and
      `B_L = ⋂_a 𝔬(a ∨ a*)`): `Order.compl_eq_bot_iff_exists_eq_sup_compl`,
      `Sublocale.booleanization_eq_iInf_openSublocale_sup_compl`.
  - `sect4` (The DeMorganization of a locale):
    - Unlabelled nearly-open dense surjection lemma: `FrameHom.IsNearlyOpen`,
      `FrameHom.IsDense.isNearlyOpen_of_surjective`, `Sublocale.IsDense.isNearlyOpen_restrict`.
    - Definition of `M_L` and `dm`: `Sublocale.demorganization`, `Sublocale.demorganization_def`,
      `Sublocale.mem_demorganization_iff`, `Sublocale.coe_demorganization`,
      `Sublocale.isDense_demorganization`,
      `Sublocale.instIsExtremallyDisconnectedFrameDemorganization`,
      `Sublocale.le_demorganization_of_isDense`, `Sublocale.isGreatest_demorganization`.
    - Unlabelled fittedness corollary: `Sublocale.isFitted_demorganization`.
    - Inclusion `B_L ⊆ M_L`, `M_L = L` for extremally disconnected locales, and strictness:
      `Sublocale.booleanization_le_demorganization`, `Sublocale.demorganization_eq_top_iff`,
      `Sublocale.demorganization_eq_top`, `Sublocale.booleanization_lt_demorganization_fin_three`.
    - Unlabelled pointless-DeMorganization regular-open boundary lemma and intended-domain witness:
      `TopologicalSpace.Opens.isEmpty_pt_demorganization_iff_forall_mem_frontier_regularOpen`,
      `TopologicalSpace.Opens.isEmpty_pt_demorganization_iff_forall_mem_frontier_interior_closure`,
      `TopologicalSpace.Opens.exists_isRegular_and_mem_frontier_real`,
      `TopologicalSpace.Opens.isEmpty_pt_demorganization_real`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_12486

/-! ### Preliminary Heyting rules and dense elements -/

namespace Order

open _root_.Order

section GeneralizedHeytingAlgebra

variable {L : Type*} [GeneralizedHeytingAlgebra L]

/-- In any generalized Heyting algebra, `a ⇨ (a ⊓ b) = a ⇨ b`. -/
theorem himp_inf_left (a b : L) : a ⇨ (a ⊓ b) = a ⇨ b := by
  rw [himp_inf_distrib, himp_self, top_inf_eq]

/-- In any generalized Heyting algebra, `a ⊓ b = a ⊓ c` holds if and only if `a ⇨ b = a ⇨ c`. -/
theorem inf_eq_inf_iff_himp_eq_himp {a b c : L} : a ⊓ b = a ⊓ c ↔ a ⇨ b = a ⇨ c where
  mp h := by rw [← himp_inf_left a b, h, himp_inf_left]
  mpr h := by rw [← inf_himp_self a b, h, inf_himp_self]

/-- In any generalized Heyting algebra, `(a ⊔ b) ⊓ (b ⇨ a) = a`. -/
theorem sup_inf_himp_eq (a b : L) : (a ⊔ b) ⊓ (b ⇨ a) = a :=
  le_antisymm
    ((inf_sup_right a b (b ⇨ a)).trans_le (sup_le inf_le_left inf_himp_le))
    (le_inf le_sup_left le_himp)

/-- Triple Heyting implication reduction: `((a ⇨ b) ⇨ b) ⇨ b = a ⇨ b`. -/
theorem himp_himp_himp (a b : L) : ((a ⇨ b) ⇨ b) ⇨ b = a ⇨ b :=
  le_antisymm (himp_le_himp_right le_himp_himp) le_himp_himp

end GeneralizedHeytingAlgebra

section HeytingAlgebra

variable {L : Type*} [HeytingAlgebra L]

/-- An element `a` of a Heyting algebra is dense (`aᶜ = ⊥`) if and only if `a = b ⊔ bᶜ` for some
`b : L`. -/
theorem compl_eq_bot_iff_exists_eq_sup_compl {a : L} : aᶜ = ⊥ ↔ ∃ b : L, a = b ⊔ bᶜ where
  mp ha := ⟨a, by rw [ha, sup_bot_eq]⟩
  mpr := by rintro ⟨b, rfl⟩; rw [compl_sup, inf_compl_eq_bot]

end HeytingAlgebra

end Order

/-! ### The Booleanization of a locale -/

namespace Sublocale

open _root_.Sublocale

section Booleanization

variable {L : Type*} [Order.Frame L]

/-- The carrier of `Sublocale.booleanization` coincides with the range `Set.range compl` of
pseudocomplementation on `L`. -/
theorem coe_booleanization_eq_range_compl :
    ((booleanization : Sublocale L) : Set L) = Set.range compl := by
  ext x
  rw [SetLike.mem_coe, mem_booleanization_iff, Set.mem_range]
  exact ⟨fun hx ↦ ⟨xᶜ, hx⟩, by rintro ⟨a, rfl⟩; exact compl_compl_compl a⟩

/-- The Booleanization `Sublocale.booleanization` equals the indexed intersection
`⨅ (a : L) (_ : aᶜ = ⊥), Sublocale.openSublocale a` of all dense open sublocales of `L`. -/
theorem booleanization_eq_iInf_dense_openSublocale :
    (booleanization : Sublocale L) = ⨅ (a : L) (_ : aᶜ = ⊥), openSublocale a := by
  ext x
  simp only [mem_booleanization_iff, mem_iInf, mem_openSublocale_iff]
  refine ⟨fun hx a ha ↦ ?_, fun h ↦ ?_⟩
  · have hcc : (a ⊓ xᶜ)ᶜᶜ = xᶜ := by
      rw [compl_compl_inf_distrib, ha, compl_bot, top_inf_eq, compl_compl_compl]
    calc a ⇨ x
      _ = a ⇨ xᶜᶜ := congrArg (a ⇨ ·) hx.symm
      _ = (a ⊓ xᶜ)ᶜ := by rw [← himp_bot (xᶜ), himp_himp, himp_bot]
      _ = (a ⊓ xᶜ)ᶜᶜᶜ := (compl_compl_compl _).symm
      _ = xᶜᶜ := congrArg compl hcc
      _ = x := hx
  · calc xᶜᶜ
      _ = xᶜ ⇨ ⊥ := (himp_bot xᶜ).symm
      _ = xᶜ ⇨ (xᶜ ⊓ x) := by rw [compl_inf_eq_bot]
      _ = xᶜ ⇨ x := Order.himp_inf_left xᶜ x
      _ = (x ⊔ xᶜ) ⇨ x := (sup_himp_self_left x xᶜ).symm
      _ = x := h (x ⊔ xᶜ) (by rw [compl_sup, inf_compl_eq_bot])

/-- The Booleanization `Sublocale.booleanization` equals `sInf` of the image of `{a : L | aᶜ = ⊥}`
under `Sublocale.openSublocale`. -/
theorem booleanization_eq_sInf_image_dense_openSublocale :
    (booleanization : Sublocale L) = sInf (openSublocale '' {a : L | aᶜ = ⊥}) := by
  rw [sInf_image]
  exact booleanization_eq_iInf_dense_openSublocale

/-- The Booleanization `Sublocale.booleanization` equals the infimum of the set of all dense open
sublocales `{U : Sublocale L | ∃ a : L, aᶜ = ⊥ ∧ U = Sublocale.openSublocale a}`. -/
theorem booleanization_eq_sInf_dense_openSublocale :
    (booleanization : Sublocale L) =
      sInf {U : Sublocale L | ∃ a : L, aᶜ = ⊥ ∧ U = openSublocale a} := by
  rw [booleanization_eq_sInf_image_dense_openSublocale]
  congr 1
  ext U
  simp only [Set.mem_image, Set.mem_ofPred_eq, eq_comm]

/-- For every frame `L`, its Booleanization `Sublocale.booleanization` is a fitted sublocale. -/
theorem isFitted_booleanization : (booleanization : Sublocale L).IsFitted :=
  isFitted_iff_exists_sInf_openSublocale.mpr
    ⟨{a : L | aᶜ = ⊥}, booleanization_eq_sInf_image_dense_openSublocale⟩

/-- The Booleanization `Sublocale.booleanization` equals the intersection
`⨅ a : L, Sublocale.openSublocale (a ⊔ aᶜ)`. -/
theorem booleanization_eq_iInf_openSublocale_sup_compl :
    (booleanization : Sublocale L) = ⨅ a : L, openSublocale (a ⊔ aᶜ) := by
  rw [booleanization_eq_iInf_dense_openSublocale]
  refine le_antisymm
    (le_iInf fun a ↦ iInf₂_le (a ⊔ aᶜ) (by rw [compl_sup, inf_compl_eq_bot]))
    (le_iInf₂ fun a ha ↦ ?_)
  obtain ⟨b, rfl⟩ := Order.compl_eq_bot_iff_exists_eq_sup_compl.mp ha
  exact iInf_le _ b

end Booleanization

/-! ### The DeMorganization of a locale -/

section DeMorganization

variable {L : Type*} [Order.Frame L]

/-- The DeMorganization sublocale `M_L` of a frame `L`, defined as the intersection
`⨅ a : L, Sublocale.openSublocale (aᶜ ⊔ aᶜᶜ)`. -/
def demorganization : Sublocale L :=
  ⨅ a : L, openSublocale (aᶜ ⊔ aᶜᶜ)

/-- Unfolding equation for `Sublocale.demorganization`. -/
theorem demorganization_def :
    (demorganization : Sublocale L) = ⨅ a : L, openSublocale (aᶜ ⊔ aᶜᶜ) := rfl

@[simp, grind =]
theorem mem_demorganization_iff {x : L} :
    x ∈ (demorganization : Sublocale L) ↔ ∀ a : L, (aᶜ ⊔ aᶜᶜ) ⇨ x = x := by
  simp only [demorganization_def, mem_iInf, mem_openSublocale_iff]

/-- Carrier formula for `Sublocale.demorganization`. -/
theorem coe_demorganization :
    ((demorganization : Sublocale L) : Set L) = {x : L | ∀ a : L, (aᶜ ⊔ aᶜᶜ) ⇨ x = x} :=
  Set.ext fun _ ↦ mem_demorganization_iff

/-- The DeMorganization `Sublocale.demorganization` of any frame `L` is a dense sublocale. -/
theorem isDense_demorganization : (demorganization : Sublocale L).IsDense := by
  rw [demorganization_def]
  exact IsDense.iInf fun a ↦ isDense_openSublocale_iff.mpr <| by
    rw [compl_sup, inf_compl_eq_bot]

/-- The DeMorganization `Sublocale.demorganization` of any frame `L` is an extremally disconnected
frame. -/
instance instIsExtremallyDisconnectedFrameDemorganization :
    Order.IsExtremallyDisconnectedFrame (demorganization : Sublocale L) := by
  rw [Order.isExtremallyDisconnectedFrame_iff_compl_sup_compl_compl]
  let M : Sublocale L := demorganization
  intro b
  have hcompl : ∀ x : L, M.restrict (xᶜ) = (M.restrict x)ᶜ :=
    FrameHom.isNearlyOpen_iff.mp isDense_demorganization.isNearlyOpen_restrict
  have hb_res : M.restrict (b : L) = b := M.restrict_of_mem b.2
  have hsup : M.restrict ((b : L)ᶜ ⊔ (b : L)ᶜᶜ) = bᶜ ⊔ bᶜᶜ := by
    rw [map_sup, hcompl (b : L)ᶜ, hcompl (b : L), hb_res]
  have hle : M ≤ openSublocale ((b : L)ᶜ ⊔ (b : L)ᶜᶜ) :=
    demorganization_def.le.trans (iInf_le _ (b : L))
  have htop : (⊤ : L) ≤ ((bᶜ ⊔ bᶜᶜ : M) : L) := by
    calc (⊤ : L)
      _ = ((b : L)ᶜ ⊔ (b : L)ᶜᶜ) ⇨ ((b : L)ᶜ ⊔ (b : L)ᶜᶜ) := himp_self.symm
      _ = (openSublocale ((b : L)ᶜ ⊔ (b : L)ᶜᶜ)).toNucleus ((b : L)ᶜ ⊔ (b : L)ᶜᶜ) := by
        rw [toNucleus_openSublocale, Nucleus.openNucleus_apply]
      _ ≤ M.toNucleus ((b : L)ᶜ ⊔ (b : L)ᶜᶜ) :=
        (toNucleus_le_toNucleus.mpr hle) ((b : L)ᶜ ⊔ (b : L)ᶜᶜ)
      _ = ((bᶜ ⊔ bᶜᶜ : M) : L) := by rw [toNucleus_apply, hsup]
  ext
  rw [coe_top_carrier]
  exact top_unique htop

/-- Every dense extremally disconnected sublocale `S` of `L` is contained in
`Sublocale.demorganization`. -/
theorem le_demorganization_of_isDense {S : Sublocale L} (hS : S.IsDense)
    [Order.IsExtremallyDisconnectedFrame S] : S ≤ demorganization := by
  intro x hx
  rw [mem_demorganization_iff]
  intro a
  let b : S := ⟨x, hx⟩
  have hcompl : ∀ y : L, S.restrict (yᶜ) = (S.restrict y)ᶜ :=
    FrameHom.isNearlyOpen_iff.mp hS.isNearlyOpen_restrict
  calc (aᶜ ⊔ aᶜᶜ) ⇨ (b : L)
    _ = (S.restrict (aᶜ ⊔ aᶜᶜ) : L) ⇨ (b : L) := (S.restrict_coe_himp_eq (aᶜ ⊔ aᶜᶜ) b).symm
    _ = ((⊤ : S) : L) ⇨ (b : L) := by
      rw [map_sup, hcompl (aᶜ), hcompl a,
        Order.IsExtremallyDisconnectedFrame.compl_sup_compl_compl]
    _ = ⊤ ⇨ (b : L) := by rw [coe_top_carrier]
    _ = (b : L) := top_himp

/-- `Sublocale.demorganization` is the greatest element of the set of dense extremally disconnected
sublocales of `L`. -/
theorem isGreatest_demorganization :
    IsGreatest {S : Sublocale L | S.IsDense ∧ Order.IsExtremallyDisconnectedFrame S}
      (demorganization : Sublocale L) :=
  ⟨⟨isDense_demorganization, inferInstance⟩,
    fun S ⟨hSd, hSe⟩ ↦ @le_demorganization_of_isDense L _ S hSd hSe⟩

/-- For every frame `L`, its DeMorganization `Sublocale.demorganization` is a fitted sublocale. -/
theorem isFitted_demorganization : (demorganization : Sublocale L).IsFitted := by
  rw [demorganization_def]
  exact IsFitted.iInf fun a ↦ isFitted_openSublocale (aᶜ ⊔ aᶜᶜ)

/-- For every frame `L`, `Sublocale.booleanization ≤ Sublocale.demorganization`. -/
theorem booleanization_le_demorganization :
    (booleanization : Sublocale L) ≤ demorganization :=
  isDense_iff_booleanization_le.mp isDense_demorganization

private lemma openSublocale_top_eq_top : openSublocale (⊤ : L) = ⊤ := by
  ext x
  simp [mem_openSublocale_iff, top_himp]

/-- The DeMorganization `Sublocale.demorganization` of a frame `L` equals `⊤` if and only if `L` is
an extremally disconnected frame. -/
theorem demorganization_eq_top_iff :
    (demorganization : Sublocale L) = ⊤ ↔ Order.IsExtremallyDisconnectedFrame L := by
  rw [Order.isExtremallyDisconnectedFrame_iff_compl_sup_compl_compl]
  refine ⟨fun h a ↦ ?_, fun h ↦ ?_⟩
  · have hle : openSublocale (⊤ : L) ≤ openSublocale (aᶜ ⊔ aᶜᶜ) := by
      rw [openSublocale_top_eq_top, ← h, demorganization_def]
      exact iInf_le _ a
    exact top_unique (openSublocale_le_openSublocale_iff.mp hle)
  · rw [demorganization_def]
    simp_rw [h, openSublocale_top_eq_top, iInf_top]

/-- In any extremally disconnected frame `L`, `Sublocale.demorganization = ⊤`. -/
theorem demorganization_eq_top [Order.IsExtremallyDisconnectedFrame L] :
    (demorganization : Sublocale L) = ⊤ :=
  demorganization_eq_top_iff.mpr inferInstance

end DeMorganization

section FinThreeWitness

/-- Strictness witness on the extremally disconnected non-Boolean frame `Fin 3`:
`Sublocale.booleanization` is strictly contained in `Sublocale.demorganization`. -/
theorem booleanization_lt_demorganization_fin_three :
    (booleanization : Sublocale (Fin 3)) < demorganization := by
  rw [demorganization_eq_top]
  exact booleanization_lt_top_fin_three

end FinThreeWitness

end Sublocale

/-! ### Pointless spatial DeMorganizations and regular open boundaries -/

namespace TopologicalSpace.Opens

open _root_.TopologicalSpace _root_.TopologicalSpace.Opens

section SoberBoundary

private lemma infPrime_mem_openSublocale_iff {L : Type*} [Order.Frame L] {p a : L}
    (hp : InfPrime p) : p ∈ Sublocale.openSublocale a ↔ ¬ a ≤ p := by
  rw [Sublocale.mem_openSublocale_iff]
  refine ⟨fun h hap ↦ hp.ne_top ?_, fun ha ↦ ?_⟩
  · rw [← h, himp_eq_top_iff]
    exact hap
  · exact le_antisymm ((hp.inf_le.mp inf_himp_le).resolve_left ha) le_himp

private lemma coe_compl_compl_eq {X : Type*} [TopologicalSpace X] (U : Opens X) :
    ((Uᶜᶜ : Opens X) : Set X) = interior (closure (U : Set X)) := by
  have hc : ((Uᶜ : Opens X) : Set X) = (closure (U : Set X))ᶜ := by
    rw [coe_compl_eq_interior_compl, _root_.interior_compl]
  rw [coe_compl_eq_interior_compl, hc, _root_.compl_compl]

private lemma isRegular_iff_interior_closure_eq {X : Type*} [TopologicalSpace X] {U : Opens X} :
    Heyting.IsRegular U ↔ interior (closure (U : Set X)) = (U : Set X) := by
  rw [Heyting.IsRegular, ← SetLike.coe_set_eq, coe_compl_compl_eq]

/-- For any sober (`T₀` and quasi-sober) topological space `X`, the DeMorganization sublocale
`Sublocale.demorganization` of `TopologicalSpace.Opens X` is pointless (`IsEmpty (Locale.PT _)`)
if and only if every `x : X` belongs to `frontier (U : Set X)` for some regular open `U : Opens X`
(`Heyting.IsRegular U`). -/
theorem isEmpty_pt_demorganization_iff_forall_mem_frontier_regularOpen
    {X : Type*} [TopologicalSpace X] [T0Space X] [QuasiSober X] :
    IsEmpty (Locale.PT (Sublocale.demorganization : Sublocale (Opens X))) ↔
      ∀ x : X, ∃ U : Opens X, Heyting.IsRegular U ∧ x ∈ frontier (U : Set X) := by
  rw [Sublocale.isEmpty_pt_iff]
  have hpt_iff : ∀ x : X,
      (Locale.localePointOfSpacePoint X x).primeElement ∉
          (Sublocale.demorganization : Sublocale (Opens X)) ↔
        ∃ U : Opens X, x ∉ (Uᶜ ⊔ Uᶜᶜ : Opens X) := fun x ↦ by
    let ξ := Locale.localePointOfSpacePoint X x
    rw [Sublocale.demorganization_def, Sublocale.mem_iInf, not_forall]
    refine exists_congr fun U ↦ not_congr ?_
    rw [infPrime_mem_openSublocale_iff ξ.primeElement_infPrime, ← ξ.apply_iff_not_le_primeElement]
    rfl
  refine ⟨fun hemp x ↦ ?_, fun hfront p hp ↦ ?_⟩
  · have hnot : (Locale.localePointOfSpacePoint X x).primeElement ∉
        (Sublocale.demorganization : Sublocale (Opens X)) :=
      hemp _ (Locale.localePointOfSpacePoint X x).primeElement_infPrime
    obtain ⟨U, hxU⟩ := (hpt_iff x).mp hnot
    have hx_not_union : x ∉ (closure (U : Set X))ᶜ ∪ interior (closure (U : Set X)) := by
      rwa [← SetLike.mem_coe, coe_sup, coe_compl_eq_interior_compl, _root_.interior_compl,
        coe_compl_compl_eq] at hxU
    rw [Set.mem_union, not_or, Set.mem_compl_iff, Classical.not_not] at hx_not_union
    refine ⟨Uᶜᶜ, Heyting.isRegular_compl Uᶜ, ?_⟩
    have hcl : closure ((Uᶜᶜ : Opens X) : Set X) = closure (U : Set X) := by
      rw [coe_compl_compl_eq]
      exact Set.Subset.antisymm (closure_minimal interior_subset isClosed_closure)
        (closure_mono (interior_maximal subset_closure U.isOpen))
    rw [frontier, hcl, (Uᶜᶜ : Opens X).isOpen.interior_eq, coe_compl_compl_eq]
    exact hx_not_union
  · let ξ : Locale.PT (Opens X) := Locale.PT.ofInfPrime hp
    let x : X := (Locale.homeomorphPTOpens X).symm ξ
    have hpx : (Locale.localePointOfSpacePoint X x).primeElement = p := by
      have hxξ : Locale.localePointOfSpacePoint X x = ξ := by
        rw [← Locale.homeomorphPTOpens_apply, (Locale.homeomorphPTOpens X).apply_symm_apply]
      rw [hxξ, Locale.PT.primeElement_ofInfPrime]
    rw [← hpx, hpt_iff x]
    obtain ⟨U, hreg, hxfr⟩ := hfront x
    refine ⟨U, fun hx_in ↦ ?_⟩
    rw [frontier, U.isOpen.interior_eq, Set.mem_sdiff] at hxfr
    have hmem : x ∈ (closure (U : Set X))ᶜ ∪ (U : Set X) := by
      rwa [hreg.eq, ← SetLike.mem_coe, coe_sup, coe_compl_eq_interior_compl,
        _root_.interior_compl] at hx_in
    exact hmem.elim (fun h ↦ h hxfr.1) hxfr.2

/-- For any sober (`T₀` and quasi-sober) topological space `X`, the DeMorganization sublocale
`Sublocale.demorganization` of `TopologicalSpace.Opens X` is pointless (`IsEmpty (Locale.PT _)`)
if and only if every `x : X` belongs to the frontier of some regular open set `s : Set X`
(`interior (closure s) = s`). -/
theorem isEmpty_pt_demorganization_iff_forall_mem_frontier_interior_closure
    {X : Type*} [TopologicalSpace X] [T0Space X] [QuasiSober X] :
    IsEmpty (Locale.PT (Sublocale.demorganization : Sublocale (Opens X))) ↔
      ∀ x : X, ∃ s : Set X, interior (closure s) = s ∧ x ∈ frontier s := by
  rw [isEmpty_pt_demorganization_iff_forall_mem_frontier_regularOpen]
  refine forall_congr' fun x ↦ ⟨?_, ?_⟩
  · rintro ⟨U, hreg, hx⟩
    exact ⟨(U : Set X), isRegular_iff_interior_closure_eq.mp hreg, hx⟩
  · rintro ⟨s, hs, hx⟩
    have hs_open : IsOpen s := hs ▸ isOpen_interior
    exact ⟨⟨s, hs_open⟩, isRegular_iff_interior_closure_eq.mpr hs, hx⟩

end SoberBoundary

section RealWitness

/-- Intended-domain witness on `ℝ`: every real number `x : ℝ` lies in the topological frontier of
the regular open half-line `Set.Iio x`. -/
theorem exists_isRegular_and_mem_frontier_real (x : ℝ) :
    ∃ U : Opens ℝ, Heyting.IsRegular U ∧ x ∈ frontier (U : Set ℝ) := by
  refine ⟨⟨Set.Iio x, isOpen_Iio⟩, ?_, ?_⟩
  · rw [isRegular_iff_interior_closure_eq]
    change interior (closure (Set.Iio x)) = Set.Iio x
    rw [closure_Iio, interior_Iic]
  · change x ∈ frontier (Set.Iio x)
    rw [frontier_Iio, Set.mem_singleton_iff]

/-- Intended-domain witness on the sober `T₁` space `ℝ` without isolated points: the DeMorganization
sublocale `Sublocale.demorganization` of `TopologicalSpace.Opens ℝ` is pointless. -/
theorem isEmpty_pt_demorganization_real :
    IsEmpty (Locale.PT (Sublocale.demorganization : Sublocale (Opens ℝ))) :=
  isEmpty_pt_demorganization_iff_forall_mem_frontier_regularOpen.mpr
    exists_isRegular_and_mem_frontier_real

end RealWitness

end TopologicalSpace.Opens

end Papers.arxiv_2406_12486
