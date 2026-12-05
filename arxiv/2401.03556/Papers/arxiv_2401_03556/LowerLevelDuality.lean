module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuxin Xia, Iacopo Savelli, and Thomas Morstyn, "An Incentive Regulation Approach for Balancing
Stakeholder Interests in Transmission Investment", arXiv:2401.03556 (submitted 2024-01-07),
https://arxiv.org/abs/2401.03556. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2401_03556.Defs
public import Papers.arxiv_2401_03556.MixedLPDuality

/-!
# Lower-Level DC-OPF Wholesale Market Clearing LP Duality

Weak duality, blockwise duality-gap identity, complementary slackness characterization,
unconditional strong LP duality via `MixedLPDuality`, and congestion-rent decomposition of
merchandising surplus for the lower-level DC-OPF wholesale market clearing problem of
`arXiv:2401.03556`.

## Main declarations

- **Duality gap and weak duality**: `Papers.arxiv_2401_03556.period_duality_gap_identity`,
  `Papers.arxiv_2401_03556.period_lower_weak_duality`,
  `Papers.arxiv_2401_03556.lower_weak_duality`.
- **Strong duality and complementary slackness**:
  `Papers.arxiv_2401_03556.isLowerStrongDuality_iff_forall_period`,
  `Papers.arxiv_2401_03556.period_complementary_slackness_iff`,
  `Papers.arxiv_2401_03556.complementary_slackness_iff_isLowerStrongDuality`,
  `Papers.arxiv_2401_03556.complementary_slackness_mul_eq_of_isLowerStrongDuality`,
  `Papers.arxiv_2401_03556.isPeriodLowerPrimalOptimal_of_periodEq`,
  `Papers.arxiv_2401_03556.isPeriodLowerDualOptimal_of_periodEq`,
  `Papers.arxiv_2401_03556.isLowerPrimalOptimal_of_isLowerStrongDuality`,
  `Papers.arxiv_2401_03556.isLowerDualOptimal_of_isLowerStrongDuality`.
- **Unconditional strong LP duality**:
  `Papers.arxiv_2401_03556.isLowerPrimalOptimal_iff_forall_period`,
  `Papers.arxiv_2401_03556.isLowerDualOptimal_iff_forall_period`,
  `Papers.arxiv_2401_03556.exists_isPeriodLowerDualOptimal_of_isPeriodLowerPrimalOptimal`,
  `Papers.arxiv_2401_03556.exists_isPeriodLowerPrimalOptimal_of_isPeriodLowerDualOptimal`,
  `Papers.arxiv_2401_03556.exists_isLowerDualOptimal_of_isLowerPrimalOptimal`,
  `Papers.arxiv_2401_03556.exists_isLowerPrimalOptimal_of_isLowerDualOptimal`,
  `Papers.arxiv_2401_03556.exists_isLowerPrimalOptimal_and_isLowerDualOptimal_of_feasible`,
  `Papers.arxiv_2401_03556.isLowerPrimalOptimal_iff_exists_isLowerDualFeasible_strongDuality`,
  `Papers.arxiv_2401_03556.isLowerDualOptimal_iff_exists_isLowerPrimalFeasible_strongDuality`.
- **Merchandising surplus decomposition**:
  `Papers.arxiv_2401_03556.periodMerchSurplus_eq_congestion_plus_angle`,
  `Papers.arxiv_2401_03556.merchSurplus_eq_congestion_plus_angle`.

## Source correspondence

- `pscc2024_template_clean.tex`:
  - Section 2.4 (`\label{section2d}`, `\eqref{eq:lower}` / `\eqref{eq:lower_obj}`--
    `\eqref{eq:loweri}`): lower-level WSM DC-OPF primal problem.
  - Section 3.1 (`\label{section3c}`, `\eqref{eq:linearise1c}`): complementary slackness
    equations implied by lower-level strong duality.
  - Appendix A (`\label{section3a}`, `\eqref{eq:WSMdual}` / `\eqref{eq:WSMduala}`--
    `\eqref{eq:WSMduale}`): repaired dual stationarity conditions.
  - Appendix B (`\label{section3b}`, `\eqref{eq:strong_duality}`): lower-level strong duality
    equation and congestion-rent decomposition of merchandising surplus.

## Formalization Notes

All lower-level dual feasibility results use the repaired stationarity predicate
`IsPeriodLowerDualFeasible` / `IsLowerDualFeasible` from `Papers/arxiv_2401_03556/Defs.lean`
(with `net.susceptance l` inside line sums and `xiMax - xiMin` included at `net.refBus`,
matching the DC-OPF primal LP dual).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2401_03556

/-! ### Slotwise mixed-LP encoding of the DC-OPF WSM clearing problem -/

section SlotEncoding

private abbrev SlotVar {T : ℕ} {S B : Type*} (ΩG ΩD : Fin T → S → B → Type*)
    (L : Type*) (t : Fin T) (s : S) :=
  ((Σ b : B, ΩG t s b) ⊕ (Σ b : B, ΩD t s b)) ⊕ (L ⊕ B)

private abbrev SlotEq (B L : Type*) := (B ⊕ L) ⊕ Unit

private abbrev SlotIneq {T : ℕ} {S B : Type*} (ΩG ΩD : Fin T → S → B → Type*)
    (L : Type*) (t : Fin T) (s : S) :=
  (((Σ b : B, ΩG t s b) ⊕ (Σ b : B, ΩG t s b)) ⊕
    ((Σ b : B, ΩD t s b) ⊕ (Σ b : B, ΩD t s b))) ⊕
  ((L ⊕ L) ⊕ (B ⊕ B))

private noncomputable def slotEqMat {T : ℕ} {S B L : Type*}
    {ΩG ΩD : Fin T → S → B → Type*} [DecidableEq B] [DecidableEq L]
    (net : TransmissionNetwork B L) (t : Fin T) (s : S) :
    Matrix (SlotEq B L) (SlotVar ΩG ΩD L t s) ℝ :=
  Matrix.of fun r v ↦
    match r, v with
    | .inl (.inl b), .inl (.inl p) => if b = p.1 then -1 else 0
    | .inl (.inl b), .inl (.inr p) => if b = p.1 then 1 else 0
    | .inl (.inl b), .inr (.inl l) => net.sendMat l b - net.recvMat l b
    | .inl (.inl _), .inr (.inr _) => 0
    | .inl (.inr _), .inl _ => 0
    | .inl (.inr l), .inr (.inl l') => if l = l' then 1 else 0
    | .inl (.inr l), .inr (.inr b) =>
        -(net.susceptance l * (net.sendMat l b - net.recvMat l b))
    | .inr (), .inr (.inr b) => if b = net.refBus then 1 else 0
    | .inr (), _ => 0

private noncomputable def slotIneqMat {T : ℕ} {S B L : Type*}
    {ΩG ΩD : Fin T → S → B → Type*} (t : Fin T) (s : S)
    [DecidableEq B] [DecidableEq L]
    [∀ b, DecidableEq (ΩG t s b)] [∀ b, DecidableEq (ΩD t s b)] :
    Matrix (SlotIneq ΩG ΩD L t s) (SlotVar ΩG ΩD L t s) ℝ :=
  Matrix.of fun i v ↦
    match i, v with
    | .inl (.inl (.inl p)), .inl (.inl p') => if p = p' then 1 else 0
    | .inl (.inl (.inr p)), .inl (.inl p') => if p = p' then -1 else 0
    | .inl (.inr (.inl p)), .inl (.inr p') => if p = p' then 1 else 0
    | .inl (.inr (.inr p)), .inl (.inr p') => if p = p' then -1 else 0
    | .inr (.inl (.inl l)), .inr (.inl l') => if l = l' then 1 else 0
    | .inr (.inl (.inr l)), .inr (.inl l') => if l = l' then -1 else 0
    | .inr (.inr (.inl b)), .inr (.inr b') => if b = b' then 1 else 0
    | .inr (.inr (.inr b)), .inr (.inr b') => if b = b' then -1 else 0
    | _, _ => 0

private def slotIneqRHS {T : ℕ} {S B L J : Type*}
    {ΩG ΩD : Fin T → S → B → Type*} [Fintype J]
    (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (upper : UpperDecision (Fin T) L J)
    (t : Fin T) (s : S) : SlotIneq ΩG ΩD L t s → ℝ
  | .inl (.inl (.inl ⟨b, k⟩)) => market.genMax t s b k
  | .inl (.inl (.inr ⟨b, k⟩)) => -market.genMin t s b k
  | .inl (.inr (.inl ⟨b, k⟩)) => market.demMax t s b k
  | .inl (.inr (.inr ⟨b, k⟩)) => -market.demMin t s b k
  | .inr (.inl (.inl l)) => lineCap net spec upper t l
  | .inr (.inl (.inr l)) => lineCap net spec upper t l
  | .inr (.inr (.inl b)) => net.maxAngle b
  | .inr (.inr (.inr b)) => net.maxAngle b

private def slotCost {T : ℕ} {S B L : Type*}
    {ΩG ΩD : Fin T → S → B → Type*}
    (market : WholesaleMarket ΩG ΩD) (t : Fin T) (s : S) :
    SlotVar ΩG ΩD L t s → ℝ
  | .inl (.inl ⟨b, k⟩) => -market.genCost t s b k
  | .inl (.inr ⟨b, k⟩) => market.demBid t s b k
  | .inr _ => 0

private def slotPrimalVec {T : ℕ} {S B L : Type*}
    {ΩG ΩD : Fin T → S → B → Type*}
    (prim : LowerPrimal L ΩG ΩD) (t : Fin T) (s : S) :
    SlotVar ΩG ΩD L t s → ℝ
  | .inl (.inl ⟨b, k⟩) => prim.gen t s b k
  | .inl (.inr ⟨b, k⟩) => prim.dem t s b k
  | .inr (.inl l) => prim.flow t s l
  | .inr (.inr b) => prim.angle t s b

private def slotDualY {T : ℕ} {S B L : Type*}
    {ΩG ΩD : Fin T → S → B → Type*}
    (dual : LowerDual L ΩG ΩD) (t : Fin T) (s : S) : SlotEq B L → ℝ
  | .inl (.inl b) => dual.pi t s b
  | .inl (.inr l) => dual.gamma t s l
  | .inr () => dual.chi t s

private def slotDualZ {T : ℕ} {S B L : Type*}
    {ΩG ΩD : Fin T → S → B → Type*}
    (dual : LowerDual L ΩG ΩD) (t : Fin T) (s : S) :
    SlotIneq ΩG ΩD L t s → ℝ
  | .inl (.inl (.inl ⟨b, k⟩)) => dual.phiGMax t s b k
  | .inl (.inl (.inr ⟨b, k⟩)) => dual.phiGMin t s b k
  | .inl (.inr (.inl ⟨b, k⟩)) => dual.phiDMax t s b k
  | .inl (.inr (.inr ⟨b, k⟩)) => dual.phiDMin t s b k
  | .inr (.inl (.inl l)) => dual.muMax t s l
  | .inr (.inl (.inr l)) => dual.muMin t s l
  | .inr (.inr (.inl b)) => dual.xiMax t s b
  | .inr (.inr (.inr b)) => dual.xiMin t s b

private def ofSlotPrimal {T : ℕ} {S B L : Type*}
    {ΩG ΩD : Fin T → S → B → Type*}
    (x : ∀ t s, SlotVar ΩG ΩD L t s → ℝ) : LowerPrimal L ΩG ΩD where
  gen t s b k := x t s (.inl (.inl ⟨b, k⟩))
  dem t s b k := x t s (.inl (.inr ⟨b, k⟩))
  flow t s l := x t s (.inr (.inl l))
  angle t s b := x t s (.inr (.inr b))

private def ofSlotDual {T : ℕ} {S B L : Type*}
    {ΩG ΩD : Fin T → S → B → Type*}
    (y : ∀ (_ : Fin T) (_ : S), SlotEq B L → ℝ)
    (z : ∀ t s, SlotIneq ΩG ΩD L t s → ℝ) : LowerDual L ΩG ΩD where
  pi t s b := y t s (.inl (.inl b))
  phiGMin t s b k := z t s (.inl (.inl (.inr ⟨b, k⟩)))
  phiGMax t s b k := z t s (.inl (.inl (.inl ⟨b, k⟩)))
  phiDMin t s b k := z t s (.inl (.inr (.inr ⟨b, k⟩)))
  phiDMax t s b k := z t s (.inl (.inr (.inl ⟨b, k⟩)))
  gamma t s l := y t s (.inl (.inr l))
  muMin t s l := z t s (.inr (.inl (.inr l)))
  muMax t s l := z t s (.inr (.inl (.inl l)))
  xiMin t s b := z t s (.inr (.inr (.inr b)))
  xiMax t s b := z t s (.inr (.inr (.inl b)))
  chi t s := y t s (.inr ())

private def singlePeriodPrimal {T : ℕ} {S B L : Type*}
    {ΩG ΩD : Fin T → S → B → Type*}
    (t₀ : Fin T) (x : ∀ s : S, SlotVar ΩG ΩD L t₀ s → ℝ) : LowerPrimal L ΩG ΩD where
  gen t s b k := if ht : t = t₀ then x s (.inl (.inl ⟨b, ht ▸ k⟩)) else 0
  dem t s b k := if ht : t = t₀ then x s (.inl (.inr ⟨b, ht ▸ k⟩)) else 0
  flow t s l := if t = t₀ then x s (.inr (.inl l)) else 0
  angle t s b := if t = t₀ then x s (.inr (.inr b)) else 0

private def singlePeriodDual {T : ℕ} {S B L : Type*}
    {ΩG ΩD : Fin T → S → B → Type*}
    (t₀ : Fin T) (y : S → SlotEq B L → ℝ)
    (z : ∀ s : S, SlotIneq ΩG ΩD L t₀ s → ℝ) : LowerDual L ΩG ΩD where
  pi t s b := if t = t₀ then y s (.inl (.inl b)) else 0
  phiGMin t s b k := if ht : t = t₀ then z s (.inl (.inl (.inr ⟨b, ht ▸ k⟩))) else 0
  phiGMax t s b k := if ht : t = t₀ then z s (.inl (.inl (.inl ⟨b, ht ▸ k⟩))) else 0
  phiDMin t s b k := if ht : t = t₀ then z s (.inl (.inr (.inr ⟨b, ht ▸ k⟩))) else 0
  phiDMax t s b k := if ht : t = t₀ then z s (.inl (.inr (.inl ⟨b, ht ▸ k⟩))) else 0
  gamma t s l := if t = t₀ then y s (.inl (.inr l)) else 0
  muMin t s l := if t = t₀ then z s (.inr (.inl (.inr l))) else 0
  muMax t s l := if t = t₀ then z s (.inr (.inl (.inl l))) else 0
  xiMin t s b := if t = t₀ then z s (.inr (.inr (.inr b))) else 0
  xiMax t s b := if t = t₀ then z s (.inr (.inr (.inl b))) else 0
  chi t s := if t = t₀ then y s (.inr ()) else 0

private def patchPeriodPrimal {T : ℕ} {S B L : Type*}
    {ΩG ΩD : Fin T → S → B → Type*}
    (prim prim₀ : LowerPrimal L ΩG ΩD) (t₀ : Fin T) : LowerPrimal L ΩG ΩD where
  gen t s b k := if t = t₀ then prim₀.gen t s b k else prim.gen t s b k
  dem t s b k := if t = t₀ then prim₀.dem t s b k else prim.dem t s b k
  flow t s l := if t = t₀ then prim₀.flow t s l else prim.flow t s l
  angle t s b := if t = t₀ then prim₀.angle t s b else prim.angle t s b

private def patchPeriodDual {T : ℕ} {S B L : Type*}
    {ΩG ΩD : Fin T → S → B → Type*}
    (dual dual₀ : LowerDual L ΩG ΩD) (t₀ : Fin T) : LowerDual L ΩG ΩD where
  pi t s b := if t = t₀ then dual₀.pi t s b else dual.pi t s b
  phiGMin t s b k := if t = t₀ then dual₀.phiGMin t s b k else dual.phiGMin t s b k
  phiGMax t s b k := if t = t₀ then dual₀.phiGMax t s b k else dual.phiGMax t s b k
  phiDMin t s b k := if t = t₀ then dual₀.phiDMin t s b k else dual.phiDMin t s b k
  phiDMax t s b k := if t = t₀ then dual₀.phiDMax t s b k else dual.phiDMax t s b k
  gamma t s l := if t = t₀ then dual₀.gamma t s l else dual.gamma t s l
  muMin t s l := if t = t₀ then dual₀.muMin t s l else dual.muMin t s l
  muMax t s l := if t = t₀ then dual₀.muMax t s l else dual.muMax t s l
  xiMin t s b := if t = t₀ then dual₀.xiMin t s b else dual.xiMin t s b
  xiMax t s b := if t = t₀ then dual₀.xiMax t s b else dual.xiMax t s b
  chi t s := if t = t₀ then dual₀.chi t s else dual.chi t s

private noncomputable def patchSlotPrimal {T : ℕ} {S B L : Type*}
    {ΩG ΩD : Fin T → S → B → Type*} [DecidableEq S]
    (prim : LowerPrimal L ΩG ΩD) (t₀ : Fin T) (s₀ : S)
    (x : SlotVar ΩG ΩD L t₀ s₀ → ℝ) : LowerPrimal L ΩG ΩD where
  gen t s b k :=
    if ht : t = t₀ then
      if hs : s = s₀ then x (.inl (.inl ⟨b, ht ▸ hs ▸ k⟩)) else prim.gen t s b k
    else prim.gen t s b k
  dem t s b k :=
    if ht : t = t₀ then
      if hs : s = s₀ then x (.inl (.inr ⟨b, ht ▸ hs ▸ k⟩)) else prim.dem t s b k
    else prim.dem t s b k
  flow t s l :=
    if t = t₀ ∧ s = s₀ then x (.inr (.inl l)) else prim.flow t s l
  angle t s b :=
    if t = t₀ ∧ s = s₀ then x (.inr (.inr b)) else prim.angle t s b

private noncomputable def patchSlotDual {T : ℕ} {S B L : Type*}
    {ΩG ΩD : Fin T → S → B → Type*} [DecidableEq S]
    (dual : LowerDual L ΩG ΩD) (t₀ : Fin T) (s₀ : S)
    (y : SlotEq B L → ℝ) (z : SlotIneq ΩG ΩD L t₀ s₀ → ℝ) : LowerDual L ΩG ΩD where
  pi t s b := if t = t₀ ∧ s = s₀ then y (.inl (.inl b)) else dual.pi t s b
  phiGMin t s b k :=
    if ht : t = t₀ then
      if hs : s = s₀ then z (.inl (.inl (.inr ⟨b, ht ▸ hs ▸ k⟩))) else dual.phiGMin t s b k
    else dual.phiGMin t s b k
  phiGMax t s b k :=
    if ht : t = t₀ then
      if hs : s = s₀ then z (.inl (.inl (.inl ⟨b, ht ▸ hs ▸ k⟩))) else dual.phiGMax t s b k
    else dual.phiGMax t s b k
  phiDMin t s b k :=
    if ht : t = t₀ then
      if hs : s = s₀ then z (.inl (.inr (.inr ⟨b, ht ▸ hs ▸ k⟩))) else dual.phiDMin t s b k
    else dual.phiDMin t s b k
  phiDMax t s b k :=
    if ht : t = t₀ then
      if hs : s = s₀ then z (.inl (.inr (.inl ⟨b, ht ▸ hs ▸ k⟩))) else dual.phiDMax t s b k
    else dual.phiDMax t s b k
  gamma t s l := if t = t₀ ∧ s = s₀ then y (.inl (.inr l)) else dual.gamma t s l
  muMin t s l := if t = t₀ ∧ s = s₀ then z (.inr (.inl (.inr l))) else dual.muMin t s l
  muMax t s l := if t = t₀ ∧ s = s₀ then z (.inr (.inl (.inl l))) else dual.muMax t s l
  xiMin t s b := if t = t₀ ∧ s = s₀ then z (.inr (.inr (.inr b))) else dual.xiMin t s b
  xiMax t s b := if t = t₀ ∧ s = s₀ then z (.inr (.inr (.inl b))) else dual.xiMax t s b
  chi t s := if t = t₀ ∧ s = s₀ then y (.inr ()) else dual.chi t s

section SlotPatchLemmas
variable {T : ℕ} {S B L : Type*} {ΩG ΩD : Fin T → S → B → Type*}

private lemma slotPrimalVec_ofSlotPrimal (x : ∀ t s, SlotVar ΩG ΩD L t s → ℝ)
    (t : Fin T) (s : S) :
    slotPrimalVec (ofSlotPrimal x) t s = x t s := by
  ext v
  rcases v with (⟨b, k⟩ | ⟨b, k⟩) | (l | b) <;> rfl

private lemma slotDualY_ofSlotDual (y : ∀ (_ : Fin T) (_ : S), SlotEq B L → ℝ)
    (z : ∀ t s, SlotIneq ΩG ΩD L t s → ℝ) (t : Fin T) (s : S) :
    slotDualY (ofSlotDual y z) t s = y t s := by
  ext r
  rcases r with (b | l) | ⟨⟩ <;> rfl

private lemma slotDualZ_ofSlotDual (y : ∀ (_ : Fin T) (_ : S), SlotEq B L → ℝ)
    (z : ∀ t s, SlotIneq ΩG ΩD L t s → ℝ) (t : Fin T) (s : S) :
    slotDualZ (ofSlotDual y z) t s = z t s := by
  ext i
  rcases i with ((⟨b, k⟩ | ⟨b, k⟩) | (⟨b, k⟩ | ⟨b, k⟩)) | ((l | l) | (b | b)) <;> rfl

private lemma slotPrimalVec_singlePeriodPrimal (t₀ : Fin T)
    (x : ∀ s : S, SlotVar ΩG ΩD L t₀ s → ℝ) (s : S) :
    slotPrimalVec (singlePeriodPrimal t₀ x) t₀ s = x s := by
  ext v
  rcases v with (⟨b, k⟩ | ⟨b, k⟩) | (l | b) <;> simp [slotPrimalVec, singlePeriodPrimal]

private lemma slotDualY_singlePeriodDual (t₀ : Fin T) (y : S → SlotEq B L → ℝ)
    (z : ∀ s : S, SlotIneq ΩG ΩD L t₀ s → ℝ) (s : S) :
    slotDualY (singlePeriodDual t₀ y z) t₀ s = y s := by
  ext r
  rcases r with (b | l) | ⟨⟩ <;> simp [slotDualY, singlePeriodDual]

private lemma slotDualZ_singlePeriodDual (t₀ : Fin T) (y : S → SlotEq B L → ℝ)
    (z : ∀ s : S, SlotIneq ΩG ΩD L t₀ s → ℝ) (s : S) :
    slotDualZ (singlePeriodDual t₀ y z) t₀ s = z s := by
  ext i
  rcases i with ((⟨b, k⟩ | ⟨b, k⟩) | (⟨b, k⟩ | ⟨b, k⟩)) | ((l | l) | (b | b)) <;>
    simp [slotDualZ, singlePeriodDual]

private lemma slotPrimalVec_patchSlotPrimal [DecidableEq S] (prim : LowerPrimal L ΩG ΩD)
    (t₀ : Fin T) (s₀ : S) (x : SlotVar ΩG ΩD L t₀ s₀ → ℝ) :
    slotPrimalVec (patchSlotPrimal prim t₀ s₀ x) t₀ s₀ = x := by
  ext v
  rcases v with (⟨b, k⟩ | ⟨b, k⟩) | (l | b) <;> simp [slotPrimalVec, patchSlotPrimal]

private lemma slotPrimalVec_patchSlotPrimal_ne [DecidableEq S] (prim : LowerPrimal L ΩG ΩD)
    (t₀ : Fin T) {s₀ s : S} (hs : s ≠ s₀) (x : SlotVar ΩG ΩD L t₀ s₀ → ℝ) :
    slotPrimalVec (patchSlotPrimal prim t₀ s₀ x) t₀ s = slotPrimalVec prim t₀ s := by
  ext v
  rcases v with (⟨b, k⟩ | ⟨b, k⟩) | (l | b) <;> simp [slotPrimalVec, patchSlotPrimal, hs]

private lemma slotDualY_patchSlotDual [DecidableEq S] (dual : LowerDual L ΩG ΩD)
    (t₀ : Fin T) (s₀ : S) (y : SlotEq B L → ℝ) (z : SlotIneq ΩG ΩD L t₀ s₀ → ℝ) :
    slotDualY (patchSlotDual dual t₀ s₀ y z) t₀ s₀ = y := by
  ext r
  rcases r with (b | l) | ⟨⟩ <;> simp [slotDualY, patchSlotDual]

private lemma slotDualZ_patchSlotDual [DecidableEq S] (dual : LowerDual L ΩG ΩD)
    (t₀ : Fin T) (s₀ : S) (y : SlotEq B L → ℝ) (z : SlotIneq ΩG ΩD L t₀ s₀ → ℝ) :
    slotDualZ (patchSlotDual dual t₀ s₀ y z) t₀ s₀ = z := by
  ext i
  rcases i with ((⟨b, k⟩ | ⟨b, k⟩) | (⟨b, k⟩ | ⟨b, k⟩)) | ((l | l) | (b | b)) <;>
    simp [slotDualZ, patchSlotDual]

private lemma slotDualY_patchSlotDual_ne [DecidableEq S] (dual : LowerDual L ΩG ΩD)
    (t₀ : Fin T) {s₀ s : S} (hs : s ≠ s₀)
    (y : SlotEq B L → ℝ) (z : SlotIneq ΩG ΩD L t₀ s₀ → ℝ) :
    slotDualY (patchSlotDual dual t₀ s₀ y z) t₀ s = slotDualY dual t₀ s := by
  ext r
  rcases r with (b | l) | ⟨⟩ <;> simp [slotDualY, patchSlotDual, hs]

private lemma slotDualZ_patchSlotDual_ne [DecidableEq S] (dual : LowerDual L ΩG ΩD)
    (t₀ : Fin T) {s₀ s : S} (hs : s ≠ s₀)
    (y : SlotEq B L → ℝ) (z : SlotIneq ΩG ΩD L t₀ s₀ → ℝ) :
    slotDualZ (patchSlotDual dual t₀ s₀ y z) t₀ s = slotDualZ dual t₀ s := by
  ext i
  rcases i with ((⟨b, k⟩ | ⟨b, k⟩) | (⟨b, k⟩ | ⟨b, k⟩)) | ((l | l) | (b | b)) <;>
    simp [slotDualZ, patchSlotDual, hs]

end SlotPatchLemmas

section SlotEqTranspose
variable {T : ℕ} {S B L : Type*} {ΩG ΩD : Fin T → S → B → Type*}
  [Fintype B] [Fintype L]

private lemma slotEqMat_transpose_mulVec_gen [DecidableEq B] [DecidableEq L]
    (net : TransmissionNetwork B L) (t : Fin T) (s : S)
    (y : SlotEq B L → ℝ) (b : B) (k : ΩG t s b) :
    ((slotEqMat (ΩG := ΩG) (ΩD := ΩD) net t s)ᵀ *ᵥ y) (.inl (.inl ⟨b, k⟩)) =
      -y (.inl (.inl b)) := by
  simp [slotEqMat, Matrix.mulVec, dotProduct]

private lemma slotEqMat_transpose_mulVec_dem [DecidableEq B] [DecidableEq L]
    (net : TransmissionNetwork B L) (t : Fin T) (s : S)
    (y : SlotEq B L → ℝ) (b : B) (k : ΩD t s b) :
    ((slotEqMat (ΩG := ΩG) (ΩD := ΩD) net t s)ᵀ *ᵥ y) (.inl (.inr ⟨b, k⟩)) =
      y (.inl (.inl b)) := by
  simp [slotEqMat, Matrix.mulVec, dotProduct]

private lemma slotEqMat_transpose_mulVec_flow [DecidableEq B] [DecidableEq L]
    (net : TransmissionNetwork B L) (t : Fin T) (s : S)
    (y : SlotEq B L → ℝ) (l : L) :
    ((slotEqMat (ΩG := ΩG) (ΩD := ΩD) net t s)ᵀ *ᵥ y) (.inr (.inl l)) =
      (∑ b : B, net.sendMat l b * y (.inl (.inl b))) -
        (∑ b : B, net.recvMat l b * y (.inl (.inl b))) + y (.inl (.inr l)) := by
  simp [slotEqMat, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]

private lemma slotEqMat_transpose_mulVec_angle [DecidableEq B] [DecidableEq L]
    (net : TransmissionNetwork B L) (t : Fin T) (s : S)
    (y : SlotEq B L → ℝ) (b : B) :
    ((slotEqMat (ΩG := ΩG) (ΩD := ΩD) net t s)ᵀ *ᵥ y) (.inr (.inr b)) =
      -(∑ l : L, net.susceptance l * net.sendMat l b * y (.inl (.inr l))) +
        (∑ l : L, net.susceptance l * net.recvMat l b * y (.inl (.inr l))) +
        (if b = net.refBus then y (.inr ()) else 0) := by
  simp only [slotEqMat, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
    Fintype.sum_sum_type, Fintype.sum_unique, zero_mul, Finset.sum_const_zero, zero_add,
    neg_mul, mul_sub, sub_mul, Finset.sum_neg_distrib, Finset.sum_sub_distrib, ite_mul,
    one_mul, mul_assoc]
  ring

end SlotEqTranspose

section SlotIdentities
variable {T : ℕ} {S B L J : Type*} {ΩG ΩD : Fin T → S → B → Type*}
  [Fintype B] [Fintype L] [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]

private lemma slotEqMat_mulVec_bus [DecidableEq B] [DecidableEq L]
    (net : TransmissionNetwork B L) (t : Fin T) (s : S)
    (x : SlotVar ΩG ΩD L t s → ℝ) (b : B) :
    (slotEqMat net t s *ᵥ x) (.inl (.inl b)) =
      -(∑ k : ΩG t s b, x (.inl (.inl ⟨b, k⟩))) +
        (∑ k : ΩD t s b, x (.inl (.inr ⟨b, k⟩))) +
        (∑ l : L, net.sendMat l b * x (.inr (.inl l))) -
        (∑ l : L, net.recvMat l b * x (.inr (.inl l))) := by
  simp only [slotEqMat, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
    Fintype.sum_sigma, zero_mul, Finset.sum_const_zero, add_zero]
  have hG : (∑ b' : B, ∑ k : ΩG t s b', (if b = b' then (-1 : ℝ) else 0) *
      x (.inl (.inl ⟨b', k⟩))) = -(∑ k : ΩG t s b, x (.inl (.inl ⟨b, k⟩))) := by
    simp [Finset.sum_neg_distrib]
  have hD : (∑ b' : B, ∑ k : ΩD t s b', (if b = b' then (1 : ℝ) else 0) *
      x (.inl (.inr ⟨b', k⟩))) = ∑ k : ΩD t s b, x (.inl (.inr ⟨b, k⟩)) := by
    simp
  have hL : (∑ l : L, (net.sendMat l b - net.recvMat l b) * x (.inr (.inl l))) =
      (∑ l : L, net.sendMat l b * x (.inr (.inl l))) -
        (∑ l : L, net.recvMat l b * x (.inr (.inl l))) := by
    simp [sub_mul, Finset.sum_sub_distrib]
  rw [hG, hD, hL]
  ring

private lemma slotEqMat_mulVec_line [DecidableEq B] [DecidableEq L]
    (net : TransmissionNetwork B L) (t : Fin T) (s : S)
    (x : SlotVar ΩG ΩD L t s → ℝ) (l : L) :
    (slotEqMat net t s *ᵥ x) (.inl (.inr l)) =
      x (.inr (.inl l)) - net.susceptance l *
        ((∑ b : B, net.sendMat l b * x (.inr (.inr b))) -
          (∑ b : B, net.recvMat l b * x (.inr (.inr b)))) := by
  simp only [slotEqMat, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
    zero_mul, Finset.sum_const_zero, zero_add]
  have hL : (∑ l' : L, (if l = l' then (1 : ℝ) else 0) * x (.inr (.inl l'))) =
      x (.inr (.inl l)) := by
    simp [ite_mul]
  have hB : (∑ b : B, -(net.susceptance l * (net.sendMat l b - net.recvMat l b)) *
      x (.inr (.inr b))) =
      -(net.susceptance l * ((∑ b : B, net.sendMat l b * x (.inr (.inr b))) -
        (∑ b : B, net.recvMat l b * x (.inr (.inr b))))) := by
    simp only [neg_mul, mul_sub, sub_mul, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum, mul_assoc]
  rw [hL, hB]
  ring

private lemma slotEqMat_mulVec_ref [DecidableEq B] [DecidableEq L]
    (net : TransmissionNetwork B L) (t : Fin T) (s : S)
    (x : SlotVar ΩG ΩD L t s → ℝ) :
    (slotEqMat net t s *ᵥ x) (.inr ()) = x (.inr (.inr net.refBus)) := by
  simp [slotEqMat, Matrix.mulVec, dotProduct, ite_mul]

private lemma slotIneqMat_mulVec (t : Fin T) (s : S)
    [DecidableEq B] [DecidableEq L]
    [∀ b, DecidableEq (ΩG t s b)] [∀ b, DecidableEq (ΩD t s b)]
    (x : SlotVar ΩG ΩD L t s → ℝ) (i : SlotIneq ΩG ΩD L t s) :
    (slotIneqMat t s *ᵥ x) i =
      match i with
      | .inl (.inl (.inl p)) => x (.inl (.inl p))
      | .inl (.inl (.inr p)) => -x (.inl (.inl p))
      | .inl (.inr (.inl p)) => x (.inl (.inr p))
      | .inl (.inr (.inr p)) => -x (.inl (.inr p))
      | .inr (.inl (.inl l)) => x (.inr (.inl l))
      | .inr (.inl (.inr l)) => -x (.inr (.inl l))
      | .inr (.inr (.inl b)) => x (.inr (.inr b))
      | .inr (.inr (.inr b)) => -x (.inr (.inr b)) := by
  rcases i with ((p | p) | (p | p)) | ((l | l) | (b | b)) <;>
    simp [slotIneqMat, Matrix.mulVec, dotProduct, ite_mul, neg_mul]

private lemma slotIneqMat_transpose_mulVec (t : Fin T) (s : S)
    [DecidableEq B] [DecidableEq L]
    [∀ b, DecidableEq (ΩG t s b)] [∀ b, DecidableEq (ΩD t s b)]
    (z : SlotIneq ΩG ΩD L t s → ℝ) (v : SlotVar ΩG ΩD L t s) :
    ((slotIneqMat t s)ᵀ *ᵥ z) v =
      match v with
      | .inl (.inl p) => z (.inl (.inl (.inl p))) - z (.inl (.inl (.inr p)))
      | .inl (.inr p) => z (.inl (.inr (.inl p))) - z (.inl (.inr (.inr p)))
      | .inr (.inl l) => z (.inr (.inl (.inl l))) - z (.inr (.inl (.inr l)))
      | .inr (.inr b) => z (.inr (.inr (.inl b))) - z (.inr (.inr (.inr b))) := by
  rcases v with (⟨b, k⟩ | ⟨b, k⟩) | (l | b) <;>
    simp [slotIneqMat, Matrix.mulVec, dotProduct, ite_mul, neg_mul, sub_eq_add_neg]

private lemma slotCost_dotProduct (market : WholesaleMarket ΩG ΩD) (t : Fin T) (s : S)
    (x : SlotVar ΩG ΩD L t s → ℝ) :
    slotCost market t s ⬝ᵥ x =
      ∑ b : B, ((∑ k : ΩD t s b, market.demBid t s b k * x (.inl (.inr ⟨b, k⟩))) -
        (∑ k : ΩG t s b, market.genCost t s b k * x (.inl (.inl ⟨b, k⟩)))) := by
  simp only [slotCost, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma, zero_mul,
    Finset.sum_const_zero, add_zero, neg_mul, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
  ring

private lemma slotIneqRHS_dotProduct [Fintype J] (net : TransmissionNetwork B L)
    (spec : ExpansionSpec L J) (market : WholesaleMarket ΩG ΩD)
    (upper : UpperDecision (Fin T) L J) (t : Fin T) (s : S)
    (y : SlotEq B L → ℝ) (z : SlotIneq ΩG ΩD L t s → ℝ) :
    (0 : SlotEq B L → ℝ) ⬝ᵥ y + slotIneqRHS net spec market upper t s ⬝ᵥ z =
      (∑ b : B, ∑ k : ΩG t s b,
          (z (.inl (.inl (.inl ⟨b, k⟩))) * market.genMax t s b k -
            z (.inl (.inl (.inr ⟨b, k⟩))) * market.genMin t s b k)) +
        (∑ b : B, ∑ k : ΩD t s b,
          (z (.inl (.inr (.inl ⟨b, k⟩))) * market.demMax t s b k -
            z (.inl (.inr (.inr ⟨b, k⟩))) * market.demMin t s b k)) +
        (∑ l : L, lineCap net spec upper t l *
          (z (.inr (.inl (.inl l))) + z (.inr (.inl (.inr l))))) +
        (∑ b : B, net.maxAngle b *
          (z (.inr (.inr (.inl b))) + z (.inr (.inr (.inr b))))) := by
  simp only [Pi.zero_apply, slotIneqRHS, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma,
    zero_mul, Finset.sum_const_zero, zero_add, neg_mul, Finset.sum_neg_distrib,
    Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib]
  simp_rw [mul_comm (market.genMax _ _ _ _) _, mul_comm (market.genMin _ _ _ _) _,
    mul_comm (market.demMax _ _ _ _) _, mul_comm (market.demMin _ _ _ _) _]
  ring

private lemma slotGap_dotProduct [Fintype J] (t : Fin T) (s : S)
    [DecidableEq B] [DecidableEq L]
    [∀ b, DecidableEq (ΩG t s b)] [∀ b, DecidableEq (ΩD t s b)]
    (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (upper : UpperDecision (Fin T) L J)
    (x : SlotVar ΩG ΩD L t s → ℝ) (z : SlotIneq ΩG ΩD L t s → ℝ) :
    z ⬝ᵥ (slotIneqRHS net spec market upper t s - slotIneqMat t s *ᵥ x) =
      (∑ b : B, ∑ k : ΩG t s b,
          (z (.inl (.inl (.inl ⟨b, k⟩))) * (market.genMax t s b k - x (.inl (.inl ⟨b, k⟩))) +
            z (.inl (.inl (.inr ⟨b, k⟩))) * (x (.inl (.inl ⟨b, k⟩)) - market.genMin t s b k))) +
        (∑ b : B, ∑ k : ΩD t s b,
          (z (.inl (.inr (.inl ⟨b, k⟩))) * (market.demMax t s b k - x (.inl (.inr ⟨b, k⟩))) +
            z (.inl (.inr (.inr ⟨b, k⟩))) * (x (.inl (.inr ⟨b, k⟩)) - market.demMin t s b k))) +
        (∑ l : L,
          (z (.inr (.inl (.inl l))) * (lineCap net spec upper t l - x (.inr (.inl l))) +
            z (.inr (.inl (.inr l))) * (lineCap net spec upper t l + x (.inr (.inl l))))) +
        (∑ b : B,
          (z (.inr (.inr (.inl b))) * (net.maxAngle b - x (.inr (.inr b))) +
            z (.inr (.inr (.inr b))) * (x (.inr (.inr b)) + net.maxAngle b))) := by
  simp only [dotProduct, Pi.sub_apply, slotIneqMat_mulVec, slotIneqRHS, Fintype.sum_sum_type,
    Fintype.sum_sigma, Finset.sum_add_distrib, sub_neg_eq_add, neg_add_eq_sub]
  simp only [add_comm (net.maxAngle _)]
  ring

private lemma isPeriodLowerPrimalFeasible_iff_forall_slot [Fintype J]
    (t : Fin T) [DecidableEq B] [DecidableEq L]
    [∀ s b, DecidableEq (ΩG t s b)] [∀ s b, DecidableEq (ΩD t s b)]
    (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (upper : UpperDecision (Fin T) L J)
    (prim : LowerPrimal L ΩG ΩD) :
    IsPeriodLowerPrimalFeasible net spec market upper prim t ↔
      ∀ s : S, IsMixedPrimalFeasible (slotEqMat net t s) (0 : SlotEq B L → ℝ)
        (slotIneqMat t s) (slotIneqRHS net spec market upper t s) (slotPrimalVec prim t s) := by
  rw [isPeriodLowerPrimalFeasible_iff]
  simp only [isMixedPrimalFeasible_iff]
  constructor
  · rintro ⟨hBal, hG, hD, hFlow, hFMax, hFMin, hA, hRef⟩ s
    refine ⟨funext fun r ↦ ?_, fun i ↦ ?_⟩
    · rcases r with (b | l) | ⟨⟩
      · rw [slotEqMat_mulVec_bus]
        exact hBal s b
      · rw [slotEqMat_mulVec_line]
        exact sub_eq_zero.mpr (hFlow s l)
      · rw [slotEqMat_mulVec_ref]
        exact hRef s
    · rw [slotIneqMat_mulVec]
      rcases i with ((⟨b, k⟩ | ⟨b, k⟩) | (⟨b, k⟩ | ⟨b, k⟩)) | ((l | l) | (b | b))
      · exact (hG s b k).2
      · exact neg_le_neg (hG s b k).1
      · exact (hD s b k).2
      · exact neg_le_neg (hD s b k).1
      · exact hFMax s l
      · exact hFMin s l
      · exact (hA s b).2
      · exact neg_le.mp (hA s b).1
  · intro hslot
    refine ⟨fun s b ↦ ?_, fun s b k ↦ ?_, fun s b k ↦ ?_, fun s l ↦ ?_,
      fun s l ↦ ?_, fun s l ↦ ?_, fun s b ↦ ?_, fun s ↦ ?_⟩
    · have h := congrFun (hslot s).1 (.inl (.inl b))
      rw [slotEqMat_mulVec_bus] at h
      exact h
    · have h1 := (hslot s).2 (.inl (.inl (.inr ⟨b, k⟩)))
      have h2 := (hslot s).2 (.inl (.inl (.inl ⟨b, k⟩)))
      rw [slotIneqMat_mulVec] at h1 h2
      exact ⟨neg_le_neg_iff.mp h1, h2⟩
    · have h1 := (hslot s).2 (.inl (.inr (.inr ⟨b, k⟩)))
      have h2 := (hslot s).2 (.inl (.inr (.inl ⟨b, k⟩)))
      rw [slotIneqMat_mulVec] at h1 h2
      exact ⟨neg_le_neg_iff.mp h1, h2⟩
    · have h := congrFun (hslot s).1 (.inl (.inr l))
      rw [slotEqMat_mulVec_line] at h
      exact sub_eq_zero.mp h
    · have h := (hslot s).2 (.inr (.inl (.inl l)))
      rw [slotIneqMat_mulVec] at h
      exact h
    · have h := (hslot s).2 (.inr (.inl (.inr l)))
      rw [slotIneqMat_mulVec] at h
      exact h
    · have h1 := (hslot s).2 (.inr (.inr (.inr b)))
      have h2 := (hslot s).2 (.inr (.inr (.inl b)))
      rw [slotIneqMat_mulVec] at h1 h2
      exact ⟨neg_le.mp h1, h2⟩
    · have h := congrFun (hslot s).1 (.inr ())
      rw [slotEqMat_mulVec_ref] at h
      exact h

private lemma isPeriodLowerDualFeasible_iff_forall_slot (t : Fin T)
    [DecidableEq B] [DecidableEq L]
    [∀ s b, DecidableEq (ΩG t s b)] [∀ s b, DecidableEq (ΩD t s b)]
    (net : TransmissionNetwork B L) (market : WholesaleMarket ΩG ΩD)
    (dual : LowerDual L ΩG ΩD) :
    IsPeriodLowerDualFeasible net market dual t ↔
      ∀ s : S, IsMixedDualFeasible (slotEqMat net t s) (slotIneqMat t s)
        (slotCost market t s) (slotDualY dual t s) (slotDualZ dual t s) := by
  rw [isPeriodLowerDualFeasible_iff]
  simp only [isMixedDualFeasible_iff]
  constructor
  · rintro ⟨hG, hD, hF, hANe, hARef, hPG, hPD, hM, hX⟩ s
    refine ⟨fun i ↦ ?_, funext fun v ↦ ?_⟩
    · rcases i with ((⟨b, k⟩ | ⟨b, k⟩) | (⟨b, k⟩ | ⟨b, k⟩)) | ((l | l) | (b | b))
      · exact (hPG s b k).2
      · exact (hPG s b k).1
      · exact (hPD s b k).2
      · exact (hPD s b k).1
      · exact (hM s l).2
      · exact (hM s l).1
      · exact (hX s b).2
      · exact (hX s b).1
    · rcases v with (⟨b, k⟩ | ⟨b, k⟩) | (l | b)
      · rw [Pi.add_apply, slotEqMat_transpose_mulVec_gen (ΩG := ΩG) (ΩD := ΩD),
          slotIneqMat_transpose_mulVec]
        simp only [slotDualY, slotDualZ, slotCost]
        linarith [hG s b k]
      · rw [Pi.add_apply, slotEqMat_transpose_mulVec_dem (ΩG := ΩG) (ΩD := ΩD),
          slotIneqMat_transpose_mulVec]
        simp only [slotDualY, slotDualZ, slotCost]
        linarith [hD s b k]
      · rw [Pi.add_apply, slotEqMat_transpose_mulVec_flow (ΩG := ΩG) (ΩD := ΩD),
          slotIneqMat_transpose_mulVec]
        simp only [slotDualY, slotDualZ, slotCost]
        linarith [hF s l]
      · rw [Pi.add_apply, slotEqMat_transpose_mulVec_angle (ΩG := ΩG) (ΩD := ΩD),
          slotIneqMat_transpose_mulVec]
        simp only [slotDualY, slotDualZ, slotCost]
        by_cases hb : b = net.refBus
        · subst hb; simp only [↓reduceIte]; linarith [hARef s]
        · simp only [hb, ↓reduceIte, add_zero]; linarith [hANe s b hb]
  · intro hslot
    refine ⟨fun s b k ↦ ?_, fun s b k ↦ ?_, fun s l ↦ ?_, fun s b hb ↦ ?_,
      fun s ↦ ?_, fun s b k ↦ ?_, fun s b k ↦ ?_, fun s l ↦ ?_, fun s b ↦ ?_⟩
    · have h := congrFun (hslot s).2 (.inl (.inl ⟨b, k⟩))
      rw [Pi.add_apply, slotEqMat_transpose_mulVec_gen (ΩG := ΩG) (ΩD := ΩD),
        slotIneqMat_transpose_mulVec] at h
      simp only [slotDualY, slotDualZ, slotCost] at h; linarith
    · have h := congrFun (hslot s).2 (.inl (.inr ⟨b, k⟩))
      rw [Pi.add_apply, slotEqMat_transpose_mulVec_dem (ΩG := ΩG) (ΩD := ΩD),
        slotIneqMat_transpose_mulVec] at h
      simp only [slotDualY, slotDualZ, slotCost] at h; linarith
    · have h := congrFun (hslot s).2 (.inr (.inl l))
      rw [Pi.add_apply, slotEqMat_transpose_mulVec_flow (ΩG := ΩG) (ΩD := ΩD),
        slotIneqMat_transpose_mulVec] at h
      simp only [slotDualY, slotDualZ, slotCost] at h; linarith
    · have h := congrFun (hslot s).2 (.inr (.inr b))
      rw [Pi.add_apply, slotEqMat_transpose_mulVec_angle (ΩG := ΩG) (ΩD := ΩD),
        slotIneqMat_transpose_mulVec] at h
      simp only [slotDualY, slotDualZ, slotCost, hb, ↓reduceIte, add_zero] at h; linarith
    · have h := congrFun (hslot s).2 (.inr (.inr net.refBus))
      rw [Pi.add_apply, slotEqMat_transpose_mulVec_angle (ΩG := ΩG) (ΩD := ΩD),
        slotIneqMat_transpose_mulVec] at h
      simp only [slotDualY, slotDualZ, slotCost, ↓reduceIte] at h; linarith
    · exact ⟨(hslot s).1 (.inl (.inl (.inr ⟨b, k⟩))), (hslot s).1 (.inl (.inl (.inl ⟨b, k⟩)))⟩
    · exact ⟨(hslot s).1 (.inl (.inr (.inr ⟨b, k⟩))), (hslot s).1 (.inl (.inr (.inl ⟨b, k⟩)))⟩
    · exact ⟨(hslot s).1 (.inr (.inl (.inr l))), (hslot s).1 (.inr (.inl (.inl l)))⟩
    · exact ⟨(hslot s).1 (.inr (.inr (.inr b))), (hslot s).1 (.inr (.inr (.inl b)))⟩

private lemma periodLowerPrimalObj_eq_sum_slot [Fintype S]
    (market : WholesaleMarket ΩG ΩD) (prim : LowerPrimal L ΩG ΩD) (t : Fin T) :
    periodLowerPrimalObj market prim t =
      ∑ s : S, slotCost market t s ⬝ᵥ slotPrimalVec prim t s := by
  rw [periodLowerPrimalObj_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [slotCost_dotProduct]
  rfl

private lemma periodLowerDualObj_eq_sum_slot [Fintype S] [Fintype J]
    (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (upper : UpperDecision (Fin T) L J)
    (dual : LowerDual L ΩG ΩD) (t : Fin T) :
    periodLowerDualObj net spec market upper dual t =
      ∑ s : S, ((0 : SlotEq B L → ℝ) ⬝ᵥ slotDualY dual t s +
        slotIneqRHS net spec market upper t s ⬝ᵥ slotDualZ dual t s) := by
  rw [periodLowerDualObj_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [slotIneqRHS_dotProduct]
  rfl

end SlotIdentities

end SlotEncoding

section GapNonneg
variable {T : ℕ} {S B L J : Type*} {ΩG ΩD : Fin T → S → B → Type*}
  [Fintype B] [Fintype L] [Fintype J]
  [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]
  {net : TransmissionNetwork B L} {spec : ExpansionSpec L J}
  {market : WholesaleMarket ΩG ΩD} {upper : UpperDecision (Fin T) L J}
  {prim : LowerPrimal L ΩG ΩD} {dual : LowerDual L ΩG ΩD} {t : Fin T}

private lemma period_gap_term_nonneg
    (hP : IsPeriodLowerPrimalFeasible net spec market upper prim t)
    (hD : IsPeriodLowerDualFeasible net market dual t) (s : S) :
    0 ≤
      ((∑ b : B, ∑ k : ΩG t s b,
          (dual.phiGMax t s b k * (market.genMax t s b k - prim.gen t s b k) +
            dual.phiGMin t s b k * (prim.gen t s b k - market.genMin t s b k))) +
        (∑ b : B, ∑ k : ΩD t s b,
          (dual.phiDMax t s b k * (market.demMax t s b k - prim.dem t s b k) +
            dual.phiDMin t s b k * (prim.dem t s b k - market.demMin t s b k))) +
        (∑ l : L,
          (dual.muMax t s l * (lineCap net spec upper t l - prim.flow t s l) +
            dual.muMin t s l * (lineCap net spec upper t l + prim.flow t s l))) +
        (∑ b : B,
          (dual.xiMax t s b * (net.maxAngle b - prim.angle t s b) +
            dual.xiMin t s b * (prim.angle t s b + net.maxAngle b)))) := by
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
  · exact Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun k _ ↦ add_nonneg
      (mul_nonneg (hD.phiGMax_nonneg s b k) (sub_nonneg.mpr (hP.gen_bounds s b k).2))
      (mul_nonneg (hD.phiGMin_nonneg s b k) (sub_nonneg.mpr (hP.gen_bounds s b k).1))
  · exact Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun k _ ↦ add_nonneg
      (mul_nonneg (hD.phiDMax_nonneg s b k) (sub_nonneg.mpr (hP.dem_bounds s b k).2))
      (mul_nonneg (hD.phiDMin_nonneg s b k) (sub_nonneg.mpr (hP.dem_bounds s b k).1))
  · exact Finset.sum_nonneg fun l _ ↦ add_nonneg
      (mul_nonneg (hD.muMax_nonneg s l) (sub_nonneg.mpr (hP.flow_le s l)))
      (mul_nonneg (hD.muMin_nonneg s l) (by linarith [hP.neg_flow_le s l]))
  · exact Finset.sum_nonneg fun b _ ↦ add_nonneg
      (mul_nonneg (hD.xiMax_nonneg s b) (sub_nonneg.mpr (hP.angle_bounds s b).2))
      (mul_nonneg (hD.xiMin_nonneg s b) (by linarith [(hP.angle_bounds s b).1]))

end GapNonneg

section MainDuality
variable {T : ℕ} {S B L J : Type*} {ΩG ΩD : Fin T → S → B → Type*}
  [Fintype S] [Fintype B] [Fintype L] [Fintype J]
  [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]
  {net : TransmissionNetwork B L} {spec : ExpansionSpec L J}
  {market : WholesaleMarket ΩG ΩD} {upper : UpperDecision (Fin T) L J}
  {prim : LowerPrimal L ΩG ΩD} {dual : LowerDual L ΩG ΩD} {t : Fin T}

/-! ### 1. Blockwise duality gap identity and weak duality -/

/-- Exact periodwise duality gap identity for the lower-level DC-OPF WSM LP: under primal and dual
feasibility at planning period `t`, `periodLowerDualObj - periodLowerPrimalObj` equals the sum
over operational periods `s : S` of all eight complementary slackness products. -/
theorem period_duality_gap_identity
    (hP : IsPeriodLowerPrimalFeasible net spec market upper prim t)
    (hD : IsPeriodLowerDualFeasible net market dual t) :
    periodLowerDualObj net spec market upper dual t - periodLowerPrimalObj market prim t =
      ∑ s : S,
        ((∑ b : B, ∑ k : ΩG t s b,
            (dual.phiGMax t s b k * (market.genMax t s b k - prim.gen t s b k) +
              dual.phiGMin t s b k * (prim.gen t s b k - market.genMin t s b k))) +
          (∑ b : B, ∑ k : ΩD t s b,
            (dual.phiDMax t s b k * (market.demMax t s b k - prim.dem t s b k) +
              dual.phiDMin t s b k * (prim.dem t s b k - market.demMin t s b k))) +
          (∑ l : L,
            (dual.muMax t s l * (lineCap net spec upper t l - prim.flow t s l) +
              dual.muMin t s l * (lineCap net spec upper t l + prim.flow t s l))) +
          (∑ b : B,
            (dual.xiMax t s b * (net.maxAngle b - prim.angle t s b) +
              dual.xiMin t s b * (prim.angle t s b + net.maxAngle b)))) := by
  classical
  have hPs := (isPeriodLowerPrimalFeasible_iff_forall_slot t net spec market upper prim).mp hP
  have hDs := (isPeriodLowerDualFeasible_iff_forall_slot t net market dual).mp hD
  rw [periodLowerDualObj_eq_sum_slot, periodLowerPrimalObj_eq_sum_slot, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mixed_duality_gap_eq (hPs s).mulVec_eq (hDs s).dual_eq, slotGap_dotProduct]
  simp only [slotDualZ, slotPrimalVec]

/-- Periodwise lower-level weak duality: for any primal and dual feasible solutions at period `t`,
the primal objective is bounded above by the dual objective. -/
theorem period_lower_weak_duality
    (hP : IsPeriodLowerPrimalFeasible net spec market upper prim t)
    (hD : IsPeriodLowerDualFeasible net market dual t) :
    periodLowerPrimalObj market prim t ≤ periodLowerDualObj net spec market upper dual t := by
  rw [← sub_nonneg, period_duality_gap_identity hP hD]
  exact Finset.sum_nonneg fun s _ ↦ period_gap_term_nonneg hP hD s

/-- Full-horizon lower-level weak duality: for any primal and dual feasible solutions across the
planning horizon, `lowerPrimalObj market prim ≤ lowerDualObj net spec market upper dual`. -/
theorem lower_weak_duality
    (hP : IsLowerPrimalFeasible net spec market upper prim)
    (hD : IsLowerDualFeasible net market dual) :
    lowerPrimalObj market prim ≤ lowerDualObj net spec market upper dual := by
  rw [lowerPrimalObj_def, lowerDualObj_def]
  exact Finset.sum_le_sum fun t _ ↦ period_lower_weak_duality (hP.period t) (hD.period t)

/-! ### 2. Blockwise-to-aggregated strong duality and complementary slackness -/

/-- Under primal and dual feasibility, full-horizon lower-level strong duality holds iff the primal
and dual period objectives coincide in every planning period `t`. -/
theorem isLowerStrongDuality_iff_forall_period
    (hP : IsLowerPrimalFeasible net spec market upper prim)
    (hD : IsLowerDualFeasible net market dual) :
    IsLowerStrongDuality net spec market upper prim dual ↔
      ∀ t : Fin T,
        periodLowerPrimalObj market prim t = periodLowerDualObj net spec market upper dual t := by
  rw [isLowerStrongDuality_iff, lowerPrimalObj_def, lowerDualObj_def]
  constructor
  · intro hEq t
    have hsum : ∑ t' : Fin T,
        (periodLowerDualObj net spec market upper dual t' -
          periodLowerPrimalObj market prim t') = 0 := by
      rw [Finset.sum_sub_distrib, ← hEq, sub_self]
    have hnonneg : ∀ t' ∈ (Finset.univ : Finset (Fin T)),
        0 ≤ periodLowerDualObj net spec market upper dual t' -
          periodLowerPrimalObj market prim t' := fun t' _ ↦
      sub_nonneg.mpr (period_lower_weak_duality (hP.period t') (hD.period t'))
    have ht := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum t (Finset.mem_univ t)
    exact (sub_eq_zero.mp ht).symm
  · intro hEq
    exact Finset.sum_congr rfl fun t _ ↦ hEq t

/-- Periodwise complementary slackness characterization: under period primal and dual feasibility at
`t`, equal period objectives hold iff all eight complementary slackness products vanish across all
operational periods `s : S`, buses `b : B`, lines `l : L`, and market participants `k`. -/
theorem period_complementary_slackness_iff
    (hP : IsPeriodLowerPrimalFeasible net spec market upper prim t)
    (hD : IsPeriodLowerDualFeasible net market dual t) :
    periodLowerPrimalObj market prim t = periodLowerDualObj net spec market upper dual t ↔
      (∀ s b (k : ΩG t s b),
        dual.phiGMax t s b k * (market.genMax t s b k - prim.gen t s b k) = 0) ∧
      (∀ s b (k : ΩG t s b),
        dual.phiGMin t s b k * (prim.gen t s b k - market.genMin t s b k) = 0) ∧
      (∀ s b (k : ΩD t s b),
        dual.phiDMax t s b k * (market.demMax t s b k - prim.dem t s b k) = 0) ∧
      (∀ s b (k : ΩD t s b),
        dual.phiDMin t s b k * (prim.dem t s b k - market.demMin t s b k) = 0) ∧
      (∀ s l,
        dual.muMax t s l * (lineCap net spec upper t l - prim.flow t s l) = 0) ∧
      (∀ s l,
        dual.muMin t s l * (lineCap net spec upper t l + prim.flow t s l) = 0) ∧
      (∀ s b,
        dual.xiMax t s b * (net.maxAngle b - prim.angle t s b) = 0) ∧
      (∀ s b,
        dual.xiMin t s b * (prim.angle t s b + net.maxAngle b) = 0) := by
  classical
  have hPs := (isPeriodLowerPrimalFeasible_iff_forall_slot t net spec market upper prim).mp hP
  have hDs := (isPeriodLowerDualFeasible_iff_forall_slot t net market dual).mp hD
  rw [eq_comm, ← sub_eq_zero, period_duality_gap_identity hP hD]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ period_gap_term_nonneg hP hD s]
  constructor
  · intro hzero
    have hslot : ∀ s : S,
        slotDualZ dual t s ⬝ᵥ
          (slotIneqRHS net spec market upper t s - slotIneqMat t s *ᵥ slotPrimalVec prim t s) =
        0 := fun s ↦ by
      rw [slotGap_dotProduct]
      exact hzero s (Finset.mem_univ s)
    have hcs : ∀ s : S, ∀ i : SlotIneq ΩG ΩD L t s,
        slotDualZ dual t s i *
          (slotIneqRHS net spec market upper t s i -
            (slotIneqMat t s *ᵥ slotPrimalVec prim t s) i) =
        0 := fun s i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg ((hDs s).nonneg j) (sub_nonneg.mpr ((hPs s).mulVec_le j))).mp (hslot s) i
          (Finset.mem_univ i)
    refine ⟨fun s b k ↦ ?_, fun s b k ↦ ?_, fun s b k ↦ ?_, fun s b k ↦ ?_,
      fun s l ↦ ?_, fun s l ↦ ?_, fun s b ↦ ?_, fun s b ↦ ?_⟩
    · simpa [slotDualZ, slotIneqRHS, slotIneqMat_mulVec, slotPrimalVec] using
        hcs s (.inl (.inl (.inl ⟨b, k⟩)))
    · simpa [slotDualZ, slotIneqRHS, slotIneqMat_mulVec, slotPrimalVec, sub_neg_eq_add,
        neg_add_eq_sub] using hcs s (.inl (.inl (.inr ⟨b, k⟩)))
    · simpa [slotDualZ, slotIneqRHS, slotIneqMat_mulVec, slotPrimalVec] using
        hcs s (.inl (.inr (.inl ⟨b, k⟩)))
    · simpa [slotDualZ, slotIneqRHS, slotIneqMat_mulVec, slotPrimalVec, sub_neg_eq_add,
        neg_add_eq_sub] using hcs s (.inl (.inr (.inr ⟨b, k⟩)))
    · simpa [slotDualZ, slotIneqRHS, slotIneqMat_mulVec, slotPrimalVec] using
        hcs s (.inr (.inl (.inl l)))
    · simpa [slotDualZ, slotIneqRHS, slotIneqMat_mulVec, slotPrimalVec, sub_neg_eq_add] using
        hcs s (.inr (.inl (.inr l)))
    · simpa [slotDualZ, slotIneqRHS, slotIneqMat_mulVec, slotPrimalVec] using
        hcs s (.inr (.inr (.inl b)))
    · simpa [slotDualZ, slotIneqRHS, slotIneqMat_mulVec, slotPrimalVec, sub_neg_eq_add,
        add_comm] using hcs s (.inr (.inr (.inr b)))
  · rintro ⟨hGMax, hGMin, hDMax, hDMin, hMMax, hMMin, hXMax, hXMin⟩ s _
    simp [hGMax s, hGMin s, hDMax s, hDMin s, hMMax s, hMMin s, hXMax s, hXMin s]

/-- Full-horizon complementary slackness characterization: under lower primal and dual feasibility,
`IsLowerStrongDuality` holds iff all eight complementary slackness products vanish for all
`t : Fin T`, `s : S`, buses `b : B`, lines `l : L`, and participants `k`. -/
theorem complementary_slackness_iff_isLowerStrongDuality
    (hP : IsLowerPrimalFeasible net spec market upper prim)
    (hD : IsLowerDualFeasible net market dual) :
    IsLowerStrongDuality net spec market upper prim dual ↔
      (∀ t s b (k : ΩG t s b),
        dual.phiGMax t s b k * (market.genMax t s b k - prim.gen t s b k) = 0) ∧
      (∀ t s b (k : ΩG t s b),
        dual.phiGMin t s b k * (prim.gen t s b k - market.genMin t s b k) = 0) ∧
      (∀ t s b (k : ΩD t s b),
        dual.phiDMax t s b k * (market.demMax t s b k - prim.dem t s b k) = 0) ∧
      (∀ t s b (k : ΩD t s b),
        dual.phiDMin t s b k * (prim.dem t s b k - market.demMin t s b k) = 0) ∧
      (∀ t s l,
        dual.muMax t s l * (lineCap net spec upper t l - prim.flow t s l) = 0) ∧
      (∀ t s l,
        dual.muMin t s l * (lineCap net spec upper t l + prim.flow t s l) = 0) ∧
      (∀ t s b,
        dual.xiMax t s b * (net.maxAngle b - prim.angle t s b) = 0) ∧
      (∀ t s b,
        dual.xiMin t s b * (prim.angle t s b + net.maxAngle b) = 0) := by
  rw [isLowerStrongDuality_iff_forall_period hP hD]
  simp only [fun t ↦ period_complementary_slackness_iff (hP.period t) (hD.period t)]
  aesop

/-- Periodwise zero duality gap certifies lower-level primal optimality at period `t`. -/
theorem isPeriodLowerPrimalOptimal_of_periodEq
    (hP : IsPeriodLowerPrimalFeasible net spec market upper prim t)
    (hD : IsPeriodLowerDualFeasible net market dual t)
    (hEq : periodLowerPrimalObj market prim t =
      periodLowerDualObj net spec market upper dual t) :
    IsPeriodLowerPrimalOptimal net spec market upper prim t :=
  ⟨hP, fun _ hP' ↦ (period_lower_weak_duality hP' hD).trans_eq hEq.symm⟩

/-- Periodwise zero duality gap certifies lower-level dual optimality at period `t`. -/
theorem isPeriodLowerDualOptimal_of_periodEq
    (hP : IsPeriodLowerPrimalFeasible net spec market upper prim t)
    (hD : IsPeriodLowerDualFeasible net market dual t)
    (hEq : periodLowerPrimalObj market prim t =
      periodLowerDualObj net spec market upper dual t) :
    IsPeriodLowerDualOptimal net spec market upper dual t :=
  ⟨hD, fun _ hD' ↦ hEq.symm.trans_le (period_lower_weak_duality hP hD')⟩

/-- Full-horizon strong duality certifies lower-level primal optimality. -/
theorem isLowerPrimalOptimal_of_isLowerStrongDuality
    (hP : IsLowerPrimalFeasible net spec market upper prim)
    (hD : IsLowerDualFeasible net market dual)
    (hSD : IsLowerStrongDuality net spec market upper prim dual) :
    IsLowerPrimalOptimal net spec market upper prim :=
  ⟨hP, fun _ hP' ↦ (lower_weak_duality hP' hD).trans_eq hSD.symm⟩

/-- Full-horizon strong duality certifies lower-level dual optimality. -/
theorem isLowerDualOptimal_of_isLowerStrongDuality
    (hP : IsLowerPrimalFeasible net spec market upper prim)
    (hD : IsLowerDualFeasible net market dual)
    (hSD : IsLowerStrongDuality net spec market upper prim dual) :
    IsLowerDualOptimal net spec market upper dual :=
  ⟨hD, fun _ hD' ↦ hSD.symm.trans_le (lower_weak_duality hP hD')⟩

/-! ### 3. Unconditional strong LP duality via `MixedLPDuality` -/

private lemma le_of_sum_le_of_ne_eq {α : Type*} [Fintype α]
    {f g : α → ℝ} {a : α} (hle : ∑ b, f b ≤ ∑ b, g b) (hne : ∀ b ≠ a, f b = g b) :
    f a ≤ g a := by
  classical
  have hf := Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)
  have hg := Finset.add_sum_erase Finset.univ g (Finset.mem_univ a)
  have heq : ∑ b ∈ Finset.univ.erase a, f b = ∑ b ∈ Finset.univ.erase a, g b :=
    Finset.sum_congr rfl fun b hb ↦ hne b (Finset.ne_of_mem_erase hb)
  linarith

/-- Full-horizon lower-level primal optimality holds iff periodwise lower-level primal optimality
holds for every planning period `t : Fin T`. -/
theorem isLowerPrimalOptimal_iff_forall_period :
    IsLowerPrimalOptimal net spec market upper prim ↔
      ∀ t : Fin T, IsPeriodLowerPrimalOptimal net spec market upper prim t := by
  classical
  constructor
  · intro hopt t
    refine ⟨hopt.feasible.period t, fun prim₀ hP₀ ↦ ?_⟩
    let patched := patchPeriodPrimal prim prim₀ t
    have hpatched : IsLowerPrimalFeasible net spec market upper patched := fun t' ↦ by
      rw [isPeriodLowerPrimalFeasible_iff]
      by_cases ht : t' = t
      · subst ht; simpa [patched, patchPeriodPrimal] using hP₀
      · simpa [patched, patchPeriodPrimal, ht] using hopt.feasible.period t'
    have hle := hopt.le hpatched
    rw [lowerPrimalObj_def, lowerPrimalObj_def] at hle
    have hle_t := le_of_sum_le_of_ne_eq (a := t) hle
      (fun t' ht ↦ by simp [periodLowerPrimalObj_def, patched, patchPeriodPrimal, ht])
    simpa [periodLowerPrimalObj_def, patched, patchPeriodPrimal] using hle_t
  · intro hopt
    refine ⟨fun t ↦ (hopt t).feasible, fun prim' hP' ↦ ?_⟩
    rw [lowerPrimalObj_def, lowerPrimalObj_def]
    exact Finset.sum_le_sum fun t _ ↦ (hopt t).le (hP'.period t)

/-- Full-horizon lower-level dual optimality holds iff periodwise lower-level dual optimality holds
for every planning period `t : Fin T`. -/
theorem isLowerDualOptimal_iff_forall_period :
    IsLowerDualOptimal net spec market upper dual ↔
      ∀ t : Fin T, IsPeriodLowerDualOptimal net spec market upper dual t := by
  classical
  constructor
  · intro hopt t
    refine ⟨hopt.feasible.period t, fun dual₀ hD₀ ↦ ?_⟩
    let patched := patchPeriodDual dual dual₀ t
    have hpatched : IsLowerDualFeasible net market patched := fun t' ↦ by
      rw [isPeriodLowerDualFeasible_iff]
      by_cases ht : t' = t
      · subst ht; simpa [patched, patchPeriodDual] using hD₀
      · simpa [patched, patchPeriodDual, ht] using hopt.feasible.period t'
    have hle := hopt.le hpatched
    rw [lowerDualObj_def, lowerDualObj_def] at hle
    have hle_t := le_of_sum_le_of_ne_eq (a := t) hle
      (fun t' ht ↦ by simp [periodLowerDualObj_def, patched, patchPeriodDual, ht])
    simpa [periodLowerDualObj_def, patched, patchPeriodDual] using hle_t
  · intro hopt
    refine ⟨fun t ↦ (hopt t).feasible, fun dual' hD' ↦ ?_⟩
    rw [lowerDualObj_def, lowerDualObj_def]
    exact Finset.sum_le_sum fun t _ ↦ (hopt t).le (hD'.period t)

private lemma slotPrimalVec_isMixedPrimalOptimal (t : Fin T)
    [DecidableEq B] [DecidableEq L]
    [∀ s b, DecidableEq (ΩG t s b)] [∀ s b, DecidableEq (ΩD t s b)]
    (hopt : IsPeriodLowerPrimalOptimal net spec market upper prim t) (s : S) :
    IsMixedPrimalOptimal (slotEqMat net t s) (0 : SlotEq B L → ℝ)
      (slotIneqMat t s) (slotIneqRHS net spec market upper t s)
      (slotCost market t s) (slotPrimalVec prim t s) := by
  classical
  have hPs := (isPeriodLowerPrimalFeasible_iff_forall_slot t net spec market upper prim).mp
    hopt.feasible
  refine ⟨hPs s, fun x' hx' ↦ ?_⟩
  let patched := patchSlotPrimal prim t s x'
  have hpatched : IsPeriodLowerPrimalFeasible net spec market upper patched t := by
    rw [isPeriodLowerPrimalFeasible_iff_forall_slot]
    intro s'
    by_cases hs : s' = s
    · subst hs; rw [slotPrimalVec_patchSlotPrimal]; exact hx'
    · rw [slotPrimalVec_patchSlotPrimal_ne prim t hs x']; exact hPs s'
  have hle := hopt.le hpatched
  rw [periodLowerPrimalObj_eq_sum_slot, periodLowerPrimalObj_eq_sum_slot] at hle
  have hle_s := le_of_sum_le_of_ne_eq (a := s) hle
    (fun s' hs ↦ by rw [slotPrimalVec_patchSlotPrimal_ne prim t hs x'])
  rwa [slotPrimalVec_patchSlotPrimal] at hle_s

private lemma slotDualYZ_isMixedDualOptimal (t : Fin T)
    [DecidableEq B] [DecidableEq L]
    [∀ s b, DecidableEq (ΩG t s b)] [∀ s b, DecidableEq (ΩD t s b)]
    (hopt : IsPeriodLowerDualOptimal net spec market upper dual t) (s : S) :
    IsMixedDualOptimal (slotEqMat net t s) (0 : SlotEq B L → ℝ)
      (slotIneqMat t s) (slotIneqRHS net spec market upper t s)
      (slotCost market t s) (slotDualY dual t s) (slotDualZ dual t s) := by
  classical
  have hDs := (isPeriodLowerDualFeasible_iff_forall_slot t net market dual).mp hopt.feasible
  refine ⟨hDs s, fun y' z' hyz' ↦ ?_⟩
  let patched := patchSlotDual dual t s y' z'
  have hpatched : IsPeriodLowerDualFeasible net market patched t := by
    rw [isPeriodLowerDualFeasible_iff_forall_slot]
    intro s'
    by_cases hs : s' = s
    · subst hs; rw [slotDualY_patchSlotDual, slotDualZ_patchSlotDual]; exact hyz'
    · rw [slotDualY_patchSlotDual_ne dual t hs y' z', slotDualZ_patchSlotDual_ne dual t hs y' z']
      exact hDs s'
  have hle := hopt.le hpatched
  rw [periodLowerDualObj_eq_sum_slot, periodLowerDualObj_eq_sum_slot] at hle
  have hle_s := le_of_sum_le_of_ne_eq (a := s) hle
    (fun s' hs ↦ by
      rw [slotDualY_patchSlotDual_ne dual t hs y' z', slotDualZ_patchSlotDual_ne dual t hs y' z'])
  rwa [slotDualY_patchSlotDual, slotDualZ_patchSlotDual] at hle_s

/-- Unconditional periodwise strong LP duality (primal optimal to dual optimal): every period-`t`
lower-level primal optimal solution admits a period-`t` lower-level dual optimal solution attaining
equal period objective value. -/
theorem exists_isPeriodLowerDualOptimal_of_isPeriodLowerPrimalOptimal
    (hprim : IsPeriodLowerPrimalOptimal net spec market upper prim t) :
    ∃ dual : LowerDual L ΩG ΩD,
      IsPeriodLowerDualOptimal net spec market upper dual t ∧
        periodLowerPrimalObj market prim t =
          periodLowerDualObj net spec market upper dual t := by
  classical
  have hslot : ∀ s : S, ∃ y z,
      IsMixedDualOptimal (slotEqMat net t s) (0 : SlotEq B L → ℝ)
        (slotIneqMat t s) (slotIneqRHS net spec market upper t s)
        (slotCost market t s) y z ∧
      (0 : SlotEq B L → ℝ) ⬝ᵥ y + slotIneqRHS net spec market upper t s ⬝ᵥ z =
        slotCost market t s ⬝ᵥ slotPrimalVec prim t s :=
    fun s ↦ exists_isMixedDualOptimal_of_isMixedPrimalOptimal
      (slotPrimalVec_isMixedPrimalOptimal t hprim s)
  let dual := singlePeriodDual t
    (fun s ↦ Classical.choose (hslot s))
    (fun s ↦ Classical.choose (Classical.choose_spec (hslot s)))
  have hdual_slot : ∀ s : S,
      IsMixedDualOptimal (slotEqMat net t s) (0 : SlotEq B L → ℝ)
        (slotIneqMat t s) (slotIneqRHS net spec market upper t s)
        (slotCost market t s) (slotDualY dual t s) (slotDualZ dual t s) ∧
      (0 : SlotEq B L → ℝ) ⬝ᵥ slotDualY dual t s +
        slotIneqRHS net spec market upper t s ⬝ᵥ slotDualZ dual t s =
        slotCost market t s ⬝ᵥ slotPrimalVec prim t s := fun s ↦ by
    rw [slotDualY_singlePeriodDual, slotDualZ_singlePeriodDual]
    exact Classical.choose_spec (Classical.choose_spec (hslot s))
  have hD : IsPeriodLowerDualFeasible net market dual t :=
    (isPeriodLowerDualFeasible_iff_forall_slot t net market dual).mpr
      fun s ↦ (hdual_slot s).1.isMixedDualFeasible
  have hEq : periodLowerPrimalObj market prim t =
      periodLowerDualObj net spec market upper dual t := by
    rw [periodLowerPrimalObj_eq_sum_slot, periodLowerDualObj_eq_sum_slot]
    exact Finset.sum_congr rfl fun s _ ↦ (hdual_slot s).2.symm
  exact ⟨dual, isPeriodLowerDualOptimal_of_periodEq hprim.feasible hD hEq, hEq⟩

/-- Unconditional periodwise strong LP duality (dual optimal to primal optimal): every period-`t`
lower-level dual optimal solution admits a period-`t` lower-level primal optimal solution attaining
equal period objective value. -/
theorem exists_isPeriodLowerPrimalOptimal_of_isPeriodLowerDualOptimal
    (hdual : IsPeriodLowerDualOptimal net spec market upper dual t) :
    ∃ prim : LowerPrimal L ΩG ΩD,
      IsPeriodLowerPrimalOptimal net spec market upper prim t ∧
        periodLowerPrimalObj market prim t =
          periodLowerDualObj net spec market upper dual t := by
  classical
  have hslot : ∀ s : S, ∃ x,
      IsMixedPrimalOptimal (slotEqMat net t s) (0 : SlotEq B L → ℝ)
        (slotIneqMat t s) (slotIneqRHS net spec market upper t s)
        (slotCost market t s) x ∧
      slotCost market t s ⬝ᵥ x =
        (0 : SlotEq B L → ℝ) ⬝ᵥ slotDualY dual t s +
          slotIneqRHS net spec market upper t s ⬝ᵥ slotDualZ dual t s :=
    fun s ↦ exists_isMixedPrimalOptimal_of_isMixedDualOptimal
      (slotDualYZ_isMixedDualOptimal t hdual s)
  let prim := singlePeriodPrimal t (fun s ↦ Classical.choose (hslot s))
  have hprim_slot : ∀ s : S,
      IsMixedPrimalOptimal (slotEqMat net t s) (0 : SlotEq B L → ℝ)
        (slotIneqMat t s) (slotIneqRHS net spec market upper t s)
        (slotCost market t s) (slotPrimalVec prim t s) ∧
      slotCost market t s ⬝ᵥ slotPrimalVec prim t s =
        (0 : SlotEq B L → ℝ) ⬝ᵥ slotDualY dual t s +
          slotIneqRHS net spec market upper t s ⬝ᵥ slotDualZ dual t s := fun s ↦ by
    rw [slotPrimalVec_singlePeriodPrimal]
    exact Classical.choose_spec (hslot s)
  have hP : IsPeriodLowerPrimalFeasible net spec market upper prim t :=
    (isPeriodLowerPrimalFeasible_iff_forall_slot t net spec market upper prim).mpr
      fun s ↦ (hprim_slot s).1.isMixedPrimalFeasible
  have hEq : periodLowerPrimalObj market prim t =
      periodLowerDualObj net spec market upper dual t := by
    rw [periodLowerPrimalObj_eq_sum_slot, periodLowerDualObj_eq_sum_slot]
    exact Finset.sum_congr rfl fun s _ ↦ (hprim_slot s).2
  exact ⟨prim, isPeriodLowerPrimalOptimal_of_periodEq hP hdual.feasible hEq, hEq⟩

/-- Unconditional full-horizon strong LP duality (primal optimal to dual optimal): every
lower-level primal optimal solution `prim` admits a lower-level dual optimal solution `dual` with
`IsLowerStrongDuality net spec market upper prim dual`. -/
theorem exists_isLowerDualOptimal_of_isLowerPrimalOptimal
    (hprim : IsLowerPrimalOptimal net spec market upper prim) :
    ∃ dual : LowerDual L ΩG ΩD,
      IsLowerDualOptimal net spec market upper dual ∧
        IsLowerStrongDuality net spec market upper prim dual := by
  classical
  have hp : ∀ t : Fin T, ∃ dual_t : LowerDual L ΩG ΩD,
      IsPeriodLowerDualOptimal net spec market upper dual_t t ∧
        periodLowerPrimalObj market prim t =
          periodLowerDualObj net spec market upper dual_t t :=
    fun t ↦ exists_isPeriodLowerDualOptimal_of_isPeriodLowerPrimalOptimal
      ((isLowerPrimalOptimal_iff_forall_period.mp hprim) t)
  let dual := ofSlotDual
    (fun t s ↦ slotDualY (Classical.choose (hp t)) t s)
    (fun t s ↦ slotDualZ (Classical.choose (hp t)) t s)
  have hD : IsLowerDualFeasible net market dual := fun t ↦ by
    rw [isPeriodLowerDualFeasible_iff_forall_slot]
    intro s
    rw [slotDualY_ofSlotDual, slotDualZ_ofSlotDual]
    exact ((isPeriodLowerDualFeasible_iff_forall_slot t net market (Classical.choose (hp t))).mp
      (Classical.choose_spec (hp t)).1.feasible) s
  have hSD : IsLowerStrongDuality net spec market upper prim dual := by
    rw [isLowerStrongDuality_iff_forall_period hprim.feasible hD]
    intro t
    have hEq := (Classical.choose_spec (hp t)).2
    rw [periodLowerDualObj_eq_sum_slot] at hEq ⊢
    refine hEq.trans (Finset.sum_congr rfl fun s _ ↦ ?_)
    rw [slotDualY_ofSlotDual, slotDualZ_ofSlotDual]
  exact ⟨dual, isLowerDualOptimal_of_isLowerStrongDuality hprim.feasible hD hSD, hSD⟩

/-- Unconditional full-horizon strong LP duality (dual optimal to primal optimal): every
lower-level dual optimal solution `dual` admits a lower-level primal optimal solution `prim` with
`IsLowerStrongDuality net spec market upper prim dual`. -/
theorem exists_isLowerPrimalOptimal_of_isLowerDualOptimal
    (hdual : IsLowerDualOptimal net spec market upper dual) :
    ∃ prim : LowerPrimal L ΩG ΩD,
      IsLowerPrimalOptimal net spec market upper prim ∧
        IsLowerStrongDuality net spec market upper prim dual := by
  classical
  have hp : ∀ t : Fin T, ∃ prim_t : LowerPrimal L ΩG ΩD,
      IsPeriodLowerPrimalOptimal net spec market upper prim_t t ∧
        periodLowerPrimalObj market prim_t t =
          periodLowerDualObj net spec market upper dual t :=
    fun t ↦ exists_isPeriodLowerPrimalOptimal_of_isPeriodLowerDualOptimal
      ((isLowerDualOptimal_iff_forall_period.mp hdual) t)
  let prim := ofSlotPrimal (fun t s ↦ slotPrimalVec (Classical.choose (hp t)) t s)
  have hP : IsLowerPrimalFeasible net spec market upper prim := fun t ↦ by
    rw [isPeriodLowerPrimalFeasible_iff_forall_slot]
    intro s
    rw [slotPrimalVec_ofSlotPrimal]
    exact ((isPeriodLowerPrimalFeasible_iff_forall_slot t net spec market upper
      (Classical.choose (hp t))).mp (Classical.choose_spec (hp t)).1.feasible) s
  have hSD : IsLowerStrongDuality net spec market upper prim dual := by
    rw [isLowerStrongDuality_iff_forall_period hP hdual.feasible]
    intro t
    have hEq := (Classical.choose_spec (hp t)).2
    rw [periodLowerPrimalObj_eq_sum_slot] at hEq ⊢
    refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans hEq
    rw [slotPrimalVec_ofSlotPrimal]
  exact ⟨prim, isLowerPrimalOptimal_of_isLowerStrongDuality hP hdual.feasible hSD, hSD⟩

/-- Unconditional strong LP duality from joint feasibility: whenever the lower-level WSM problem is
both primal feasible and dual feasible, there exist primal optimal `prim` and dual optimal `dual`
attaining `IsLowerStrongDuality net spec market upper prim dual`. -/
theorem exists_isLowerPrimalOptimal_and_isLowerDualOptimal_of_feasible
    (hP : ∃ prim, IsLowerPrimalFeasible net spec market upper prim)
    (hD : ∃ dual, IsLowerDualFeasible net market dual) :
    ∃ prim dual,
      IsLowerPrimalOptimal net spec market upper prim ∧
        IsLowerDualOptimal net spec market upper dual ∧
        IsLowerStrongDuality net spec market upper prim dual := by
  classical
  obtain ⟨prim₀, hprim₀⟩ := hP
  obtain ⟨dual₀, hdual₀⟩ := hD
  have hslot : ∀ (t : Fin T) (s : S),
      ∃ x y z,
        IsMixedPrimalOptimal (slotEqMat net t s) (0 : SlotEq B L → ℝ)
          (slotIneqMat t s) (slotIneqRHS net spec market upper t s)
          (slotCost market t s) x ∧
        IsMixedDualOptimal (slotEqMat net t s) (0 : SlotEq B L → ℝ)
          (slotIneqMat t s) (slotIneqRHS net spec market upper t s)
          (slotCost market t s) y z ∧
        slotCost market t s ⬝ᵥ x =
          (0 : SlotEq B L → ℝ) ⬝ᵥ y + slotIneqRHS net spec market upper t s ⬝ᵥ z := by
    intro t s
    have hPs := (isPeriodLowerPrimalFeasible_iff_forall_slot t net spec market upper prim₀).mp
      (hprim₀.period t) s
    have hDs := (isPeriodLowerDualFeasible_iff_forall_slot t net market dual₀).mp
      (hdual₀.period t) s
    exact exists_isMixedPrimalOptimal_and_isMixedDualOptimal_of_feasible
      ⟨slotPrimalVec prim₀ t s, hPs⟩ ⟨slotDualY dual₀ t s, slotDualZ dual₀ t s, hDs⟩
  let prim := ofSlotPrimal fun t s ↦ Classical.choose (hslot t s)
  let dual := ofSlotDual
    (fun t s ↦ Classical.choose (Classical.choose_spec (hslot t s)))
    (fun t s ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec (hslot t s))))
  have hPopt : IsLowerPrimalFeasible net spec market upper prim := fun t ↦ by
    rw [isPeriodLowerPrimalFeasible_iff_forall_slot]
    intro s
    rw [slotPrimalVec_ofSlotPrimal]
    exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (hslot t s)))).1.isMixedPrimalFeasible
  have hDopt : IsLowerDualFeasible net market dual := fun t ↦ by
    rw [isPeriodLowerDualFeasible_iff_forall_slot]
    intro s
    rw [slotDualY_ofSlotDual, slotDualZ_ofSlotDual]
    exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (hslot t s)))).2.1.isMixedDualFeasible
  have hSD : IsLowerStrongDuality net spec market upper prim dual := by
    rw [isLowerStrongDuality_iff_forall_period hPopt hDopt]
    intro t
    rw [periodLowerPrimalObj_eq_sum_slot, periodLowerDualObj_eq_sum_slot]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [slotPrimalVec_ofSlotPrimal, slotDualY_ofSlotDual, slotDualZ_ofSlotDual]
    exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hslot t s)))).2.2
  exact ⟨prim, dual,
    isLowerPrimalOptimal_of_isLowerStrongDuality hPopt hDopt hSD,
    isLowerDualOptimal_of_isLowerStrongDuality hPopt hDopt hSD,
    hSD⟩

/-- Zero-gap characterization of lower-level primal optimality: `prim` is lower-level primal optimal
iff it is primal feasible and admits a dual feasible `dual` satisfying `IsLowerStrongDuality`. -/
theorem isLowerPrimalOptimal_iff_exists_isLowerDualFeasible_strongDuality :
    IsLowerPrimalOptimal net spec market upper prim ↔
      IsLowerPrimalFeasible net spec market upper prim ∧
        ∃ dual : LowerDual L ΩG ΩD,
          IsLowerDualFeasible net market dual ∧
            IsLowerStrongDuality net spec market upper prim dual := by
  refine ⟨fun h ↦ ?_, fun ⟨hP, dual, hD, hSD⟩ ↦
    isLowerPrimalOptimal_of_isLowerStrongDuality hP hD hSD⟩
  obtain ⟨dual, hdual, hSD⟩ := exists_isLowerDualOptimal_of_isLowerPrimalOptimal h
  exact ⟨h.feasible, dual, hdual.feasible, hSD⟩

/-- Zero-gap characterization of lower-level dual optimality: `dual` is lower-level dual optimal iff
it is dual feasible and admits a primal feasible `prim` satisfying `IsLowerStrongDuality`. -/
theorem isLowerDualOptimal_iff_exists_isLowerPrimalFeasible_strongDuality :
    IsLowerDualOptimal net spec market upper dual ↔
      IsLowerDualFeasible net market dual ∧
        ∃ prim : LowerPrimal L ΩG ΩD,
          IsLowerPrimalFeasible net spec market upper prim ∧
            IsLowerStrongDuality net spec market upper prim dual := by
  refine ⟨fun h ↦ ?_, fun ⟨hD, prim, hP, hSD⟩ ↦
    isLowerDualOptimal_of_isLowerStrongDuality hP hD hSD⟩
  obtain ⟨prim, hprim, hSD⟩ := exists_isLowerPrimalOptimal_of_isLowerDualOptimal h
  exact ⟨h.feasible, prim, hprim.feasible, hSD⟩

/-! ### 4. Congestion rent decomposition of merchandising surplus -/

/-- Congestion-rent and angle-bound decomposition of single-period merchandising surplus: under
period-`t` lower primal feasibility, dual feasibility, and zero period duality gap,
`periodMerchSurplus spec prim dual t` equals `spec.scaleFactor` times the sum over `s : S` of
congested line capacity rents `lineCap * (muMax + muMin)` plus phase-angle shadow rents
`maxAngle * (xiMax + xiMin)`. -/
theorem periodMerchSurplus_eq_congestion_plus_angle
    (hP : IsPeriodLowerPrimalFeasible net spec market upper prim t)
    (hD : IsPeriodLowerDualFeasible net market dual t)
    (hEq : periodLowerPrimalObj market prim t =
      periodLowerDualObj net spec market upper dual t) :
    periodMerchSurplus spec prim dual t =
      spec.scaleFactor * ∑ s : S,
        ((∑ l : L, lineCap net spec upper t l * (dual.muMax t s l + dual.muMin t s l)) +
          (∑ b : B, net.maxAngle b * (dual.xiMax t s b + dual.xiMin t s b))) := by
  classical
  have hCS := (period_complementary_slackness_iff hP hD).mp hEq
  rcases hCS with ⟨_, _, _, _, hMMax, hMMin, hXMax, hXMin⟩
  rw [periodMerchSurplus_def, ← Finset.sum_sub_distrib]
  refine congrArg (spec.scaleFactor * ·) (Finset.sum_congr rfl fun s _ ↦ ?_)
  have hpi : (∑ b : B, ∑ k : ΩD t s b, dual.pi t s b * prim.dem t s b k) -
      (∑ b : B, ∑ k : ΩG t s b, dual.pi t s b * prim.gen t s b k) =
      ∑ b : B, dual.pi t s b *
        ((∑ k : ΩD t s b, prim.dem t s b k) - (∑ k : ΩG t s b, prim.gen t s b k)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [Finset.mul_sum, mul_sub]
  have hbal : ∀ b : B,
      (∑ k : ΩD t s b, prim.dem t s b k) - (∑ k : ΩG t s b, prim.gen t s b k) =
      (∑ l : L, net.recvMat l b * prim.flow t s l) -
        (∑ l : L, net.sendMat l b * prim.flow t s l) := fun b ↦ by
    linarith [hP.powerBalance s b]
  have hflow_sum :
      ∑ b : B, dual.pi t s b *
        ((∑ l : L, net.recvMat l b * prim.flow t s l) -
          (∑ l : L, net.sendMat l b * prim.flow t s l)) =
      ∑ l : L, prim.flow t s l *
        ((∑ b : B, net.recvMat l b * dual.pi t s b) -
          (∑ b : B, net.sendMat l b * dual.pi t s b)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have h1 : (∑ x : B, ∑ x_1 : L, dual.pi t s x * (net.recvMat x_1 x * prim.flow t s x_1)) =
        ∑ x : L, ∑ x_1 : B, prim.flow t s x * (net.recvMat x x_1 * dual.pi t s x_1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have h2 : (∑ x : B, ∑ x_1 : L, dual.pi t s x * (net.sendMat x_1 x * prim.flow t s x_1)) =
        ∑ x : L, ∑ x_1 : B, prim.flow t s x * (net.sendMat x x_1 * dual.pi t s x_1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [h1, h2]
  have hstatF : ∀ l : L,
      (∑ b : B, net.recvMat l b * dual.pi t s b) - (∑ b : B, net.sendMat l b * dual.pi t s b) =
        dual.gamma t s l + dual.muMax t s l - dual.muMin t s l := fun l ↦ by
    linarith [hD.stat_flow s l]
  have hgamma : (∑ l : L, prim.flow t s l * dual.gamma t s l) =
      ∑ b : B, prim.angle t s b *
        ((∑ l : L, net.susceptance l * net.sendMat l b * dual.gamma t s l) -
          (∑ l : L, net.susceptance l * net.recvMat l b * dual.gamma t s l)) := by
    calc ∑ l : L, prim.flow t s l * dual.gamma t s l
        = ∑ l : L,
            ((∑ b : B, prim.angle t s b *
                (net.susceptance l * net.sendMat l b * dual.gamma t s l)) -
              (∑ b : B, prim.angle t s b *
                (net.susceptance l * net.recvMat l b * dual.gamma t s l))) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hP.flow_eq s l, mul_sub, sub_mul, Finset.mul_sum, Finset.mul_sum,
            Finset.sum_mul, Finset.sum_mul]
          congr 1 <;> refine Finset.sum_congr rfl fun b _ ↦ by ring
      _ = (∑ l : L, ∑ b : B,
              prim.angle t s b * (net.susceptance l * net.sendMat l b * dual.gamma t s l)) -
            (∑ l : L, ∑ b : B,
              prim.angle t s b * (net.susceptance l * net.recvMat l b * dual.gamma t s l)) := by
          rw [Finset.sum_sub_distrib]
      _ = (∑ b : B, ∑ l : L,
              prim.angle t s b * (net.susceptance l * net.sendMat l b * dual.gamma t s l)) -
            (∑ b : B, ∑ l : L,
              prim.angle t s b * (net.susceptance l * net.recvMat l b * dual.gamma t s l)) := by
          rw [Finset.sum_comm]
          congr 1
          exact Finset.sum_comm
      _ = ∑ b : B,
            ((∑ l : L, prim.angle t s b *
                (net.susceptance l * net.sendMat l b * dual.gamma t s l)) -
              (∑ l : L, prim.angle t s b *
                (net.susceptance l * net.recvMat l b * dual.gamma t s l))) := by
          rw [Finset.sum_sub_distrib]
      _ = ∑ b : B, prim.angle t s b *
            ((∑ l : L, net.susceptance l * net.sendMat l b * dual.gamma t s l) -
              (∑ l : L, net.susceptance l * net.recvMat l b * dual.gamma t s l)) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub]
  have hstatA : ∀ b : B,
      prim.angle t s b *
        ((∑ l : L, net.susceptance l * net.sendMat l b * dual.gamma t s l) -
          (∑ l : L, net.susceptance l * net.recvMat l b * dual.gamma t s l)) =
      prim.angle t s b * (dual.xiMax t s b - dual.xiMin t s b) := fun b ↦ by
    by_cases hb : b = net.refBus
    · subst hb; simp [hP.angle_refBus s]
    · have h := hD.stat_angle_ne s hb
      have heq : (∑ l : L, net.susceptance l * net.sendMat l b * dual.gamma t s l) -
          (∑ l : L, net.susceptance l * net.recvMat l b * dual.gamma t s l) =
          dual.xiMax t s b - dual.xiMin t s b := by linarith
      rw [heq]
  have hline : (∑ l : L, prim.flow t s l * (dual.muMax t s l - dual.muMin t s l)) =
      ∑ l : L, lineCap net spec upper t l * (dual.muMax t s l + dual.muMin t s l) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    linarith [hMMax s l, hMMin s l]
  have hangle : (∑ b : B, prim.angle t s b * (dual.xiMax t s b - dual.xiMin t s b)) =
      ∑ b : B, net.maxAngle b * (dual.xiMax t s b + dual.xiMin t s b) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    linarith [hXMax s b, hXMin s b]
  rw [hpi]
  simp_rw [hbal]
  rw [hflow_sum]
  simp_rw [hstatF]
  have hsplit :
      (∑ l : L, prim.flow t s l * (dual.gamma t s l + dual.muMax t s l - dual.muMin t s l)) =
      (∑ l : L, prim.flow t s l * (dual.muMax t s l - dual.muMin t s l)) +
        (∑ l : L, prim.flow t s l * dual.gamma t s l) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hsplit, hgamma]
  simp_rw [hstatA]
  rw [hline, hangle]

/-- Generation and demand complementary slackness product equations under lower-level strong
duality (`\eqref{eq:linearise1c}`): `phiGMax * gen = phiGMax * genMax`,
`phiGMin * gen = phiGMin * genMin`, `phiDMax * dem = phiDMax * demMax`, and
`phiDMin * dem = phiDMin * demMin` pointwise across all `t`, `s`, `b`, and `k`. -/
theorem complementary_slackness_mul_eq_of_isLowerStrongDuality
    (hP : IsLowerPrimalFeasible net spec market upper prim)
    (hD : IsLowerDualFeasible net market dual)
    (hSD : IsLowerStrongDuality net spec market upper prim dual) :
    (∀ t s b (k : ΩG t s b),
      dual.phiGMax t s b k * prim.gen t s b k = dual.phiGMax t s b k * market.genMax t s b k) ∧
    (∀ t s b (k : ΩG t s b),
      dual.phiGMin t s b k * prim.gen t s b k = dual.phiGMin t s b k * market.genMin t s b k) ∧
    (∀ t s b (k : ΩD t s b),
      dual.phiDMax t s b k * prim.dem t s b k = dual.phiDMax t s b k * market.demMax t s b k) ∧
    (∀ t s b (k : ΩD t s b),
      dual.phiDMin t s b k * prim.dem t s b k = dual.phiDMin t s b k * market.demMin t s b k) := by
  have hCS := (complementary_slackness_iff_isLowerStrongDuality hP hD).mp hSD
  rcases hCS with ⟨hGMax, hGMin, hDMax, hDMin, _⟩
  refine ⟨fun t s b k ↦ ?_, fun t s b k ↦ ?_, fun t s b k ↦ ?_, fun t s b k ↦ ?_⟩
  · linarith [hGMax t s b k]
  · linarith [hGMin t s b k]
  · linarith [hDMax t s b k]
  · linarith [hDMin t s b k]

/-- Congestion-rent and angle-bound decomposition of total discounted merchandising surplus across
the planning horizon under lower-level primal feasibility, dual feasibility, and strong duality. -/
theorem merchSurplus_eq_congestion_plus_angle
    (hP : IsLowerPrimalFeasible net spec market upper prim)
    (hD : IsLowerDualFeasible net market dual)
    (hSD : IsLowerStrongDuality net spec market upper prim dual) :
    merchSurplus spec prim dual =
      ∑ t : Fin T, discountFactor spec.discountRate t *
        (spec.scaleFactor * ∑ s : S,
          ((∑ l : L, lineCap net spec upper t l * (dual.muMax t s l + dual.muMin t s l)) +
            (∑ b : B, net.maxAngle b * (dual.xiMax t s b + dual.xiMin t s b)))) := by
  have hper := (isLowerStrongDuality_iff_forall_period hP hD).mp hSD
  rw [merchSurplus_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [periodMerchSurplus_eq_congestion_plus_angle (hP.period t) (hD.period t) (hper t)]

end MainDuality

end Papers.arxiv_2401_03556
