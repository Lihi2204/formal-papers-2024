module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, Antonio Ledda,
   Jan Paseka, Gandolfo Vergottini, "Tense logics based on posets", arXiv:2406.20034,
   https://arxiv.org/abs/2406.20034. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_20034.Preliminaries

/-!
# Poset Tense Operators, Composition, Galois Connections, and Dynamic Posets

This module formalizes Section 3 of *Tense logics based on posets*
(`arXiv:2406.20034`):

- Time frames $\mathbf{T} = (T, R)$, serial and reflexive frames, and dual frames
  $\mathbf{T}^{op} = (T, R^{-1})$.
- Induced tense operators ${}_{\mathbf{T}} P_{\mathbf{A}}$, ${}_{\mathbf{T}} F_{\mathbf{A}}$,
  ${}_{\mathbf{T}} H_{\mathbf{A}}$, and ${}_{\mathbf{T}} G_{\mathbf{A}}$ on a bounded
  MLUB-complete poset $\mathbf{A}$ (Definition `\label{def:tnspr}`, Eq. `(To)`).
- Closure invariance, order-dual and isomorphism naturality, and antitone-involution duality.
- The transformation map $\varphi : (\mathcal{P}_+ A)^T \to \mathcal{P}_+(A^T)$, its injectivity
  and order-reflection properties, and
  tense operator composition $X * Y := X \circ \varphi \circ Y$.
- Reflexive bounds, union evaluation formulas, monotonicity,
  boundary, closure, and reflexivity laws (`\label{thm:ordrs}`, Eq. `(T3)`), the twelve mixed
  composition inequalities, and general operator bounds.
- Dynamic pairs, dynamic posets, tense Galois
  connections, their characterization (`\label{chaga}`,
  Remark `\label{remzero}`), and induced tense operators forming dynamic pairs.

## Main declarations

- `TimeFrame`, `TimeFrame.IsSerial`, `TimeFrame.IsReflexive`, `TimeFrame.dual`.
- `tenseP`, `tenseF`, `tenseH`, `tenseG`, `projEval`.
- `tenseP_lowerBounds`, `tenseF_lowerBounds`, `tenseH_upperBounds`, `tenseG_upperBounds`.
- `tenseP_eq_tenseH_dual`, `tenseP_eq_tenseF_op`, `tenseP_eq_tenseG_dual_op`,
  `map_tenseP_eq_tenseP_piLift`, `AntitoneInvolution.tenseP_eq_map_tenseH`.
- `transform`, `transform_injective`, `transform_singleton`, `funRelAll_iff_relAll_transform`,
  `funRelHoare_iff_relHoare_transform`, `funRelSmyth_iff_relSmyth_transform`,
  `funRelEx_iff_relEx_transform`, `funSubset_iff_subset_transform`, `tenseComp`.
- `relAll_singleton_transform_tenseP`, `tenseP_transform_apply`, `tenseH_relAll_tenseP`,
  `tenseP_lowerBounds_upperBounds`, `tenseH_relAll_projEval_relAll_tenseP`,
  `tenseP_relSmyth_comp_tenseF`, `tenseH_comp_relAll_self`.
- `IsDynamicPair`, `IsDynamicPoset`, `IsTenseGaloisConnection`, `isTenseGaloisConnection_iff`,
  `induced_isDynamicPair`, `induced_isDynamicPoset`.

## Source correspondence

- `main.tex`:
  - Definition 3.1 & serial frames: `TimeFrame`, `TimeFrame.IsSerial`, `TimeFrame.dual`.
  - Definition `\label{def:tnspr}`: `tenseP`, `tenseF`, `tenseH`, `tenseG`.
  - Lemma `\label{xproptense}`: `tenseP_lowerBounds`, `tenseF_lowerBounds`, `tenseH_upperBounds`,
    `tenseG_upperBounds`.
  - Theorem `\label{propdual}`: `tenseP_eq_tenseH_dual`, `tenseP_eq_tenseF_op`,
    `tenseP_eq_tenseG_dual_op`, `map_tenseP_eq_tenseP_piLift`, `map_tenseF_eq_tenseF_piLift`,
    `map_tenseH_eq_tenseH_piLift`, `map_tenseG_eq_tenseG_piLift`.
  - Remark `\label{duality}`: `AntitoneInvolution.tenseP_eq_map_tenseH`,
    `AntitoneInvolution.tenseF_eq_map_tenseG`.
  - Definition `\label{def:trsfm}` & Lemma `\label{lemchl}`: `transform`, `transform_injective`,
    `transform_singleton`, `funRelAll_iff_relAll_transform`, `funRelHoare_iff_relHoare_transform`,
    `funRelSmyth_iff_relSmyth_transform`, `funRelEx_iff_relEx_transform`,
    `funSubset_iff_subset_transform`.
  - Theorem `\label{prop3}`: `relAll_singleton_transform_tenseP`,
    `relAll_singleton_transform_tenseF`, `relAll_transform_tenseH_singleton`,
    `relAll_transform_tenseG_singleton`.
  - Theorem `\label{prop2}`: `tenseP_transform_apply`, `tenseF_transform_apply`,
    `tenseH_transform_apply`, `tenseG_transform_apply`.
  - Theorem `\label{thm:ordrs}`: `tenseP_mono_relHoare`, `tenseF_mono_relHoare`,
    `tenseH_mono_relSmyth`, `tenseG_mono_relSmyth`, `tenseH_relAll_tenseP`,
    `tenseG_relAll_tenseF`, `tenseP_lowerBounds_upperBounds`, `tenseF_lowerBounds_upperBounds`,
    `tenseG_upperBounds_lowerBounds`, `tenseH_upperBounds_lowerBounds`,
    `tenseH_relAll_projEval_relAll_tenseP`, `tenseG_relAll_projEval_relAll_tenseF`.
  - Theorem `\label{th2}`: `tenseP_relSmyth_comp_tenseF`, `tenseF_relSmyth_comp_tenseP`,
    `tenseH_relHoare_comp_tenseP`, `tenseG_relHoare_comp_tenseP`, `tenseP_comp_relSmyth_tenseP`,
    `tenseF_comp_relSmyth_tenseF`, `tenseH_relHoare_comp_tenseF`, `tenseG_relHoare_comp_tenseF`,
    `tenseP_compG_relSmyth_tenseP`, `tenseF_compG_relSmyth_tenseF`, `tenseH_compG_relHoare_tenseH`,
    `tenseG_compH_relHoare_tenseG`.
  - Theorem `\label{th1}`: `tenseH_comp_relAll_self`, `tenseG_comp_relAll_self`,
    `self_relAll_tenseP_comp`, `self_relAll_tenseF_comp`.
  - Definitions `\label{def:dymc}`, Theorem `\label{chaga}`,
    Remark `\label{remzero}`, Theorem `\label{tenseisdynamic}`: `IsDynamicPair`, `IsDynamicPoset`,
    `IsTenseGaloisConnection`, `isTenseGaloisConnection_iff`, `induced_isDynamicPair`,
    `induced_isDynamicPoset`.

## Formalization Notes

None.
-/

@[expose] public section

open Set OrderDual

namespace Papers.arxiv_2406_20034

/-! ### Time Frames -/

/-- A time frame $\mathbf{T} = (T, R)$ consists of a type of time points `T` equipped with a
binary preference relation `rel`. -/
@[ext]
structure TimeFrame (T : Type*) where
  /-- Time-preference relation $s \mathrel{R} t$ ("$s$ is before $t$"). -/
  rel : T → T → Prop

namespace TimeFrame

variable {T : Type*}

/-- A time frame `(T, R)` is *serial* if every instant has both an `R`-predecessor and an
`R`-successor. -/
def IsSerial (F : TimeFrame T) : Prop :=
  (∀ s : T, ∃ r : T, F.rel r s) ∧ (∀ s : T, ∃ t : T, F.rel s t)

/-- A time frame `(T, R)` is *reflexive* if `s R s` holds for all `s : T`. -/
def IsReflexive (F : TimeFrame T) : Prop :=
  ∀ s : T, F.rel s s

/-- Every reflexive time frame is serial. -/
theorem IsReflexive.isSerial {F : TimeFrame T} (hF : F.IsReflexive) : F.IsSerial :=
  ⟨fun s ↦ ⟨s, hF s⟩, fun s ↦ ⟨s, hF s⟩⟩

/-- The opposite time frame $\mathbf{T}^{op} = (T, R^{-1})$ with reversed time relation. -/
def dual (F : TimeFrame T) : TimeFrame T where
  rel s t := F.rel t s

/-- Definitional unfolding of `TimeFrame.dual`. -/
@[simp, grind =]
lemma dual_rel (F : TimeFrame T) (s t : T) : F.dual.rel s t ↔ F.rel t s := Iff.rfl

/-- Reversing a serial time frame yields a serial time frame. -/
theorem IsSerial.dual {F : TimeFrame T} (hF : F.IsSerial) : F.dual.IsSerial :=
  ⟨hF.2, hF.1⟩

/-- Reversing a reflexive time frame yields a reflexive time frame. -/
theorem IsReflexive.dual {F : TimeFrame T} (hF : F.IsReflexive) : F.dual.IsReflexive :=
  hF

end TimeFrame

/-! ### Induced Tense Operators -/

section Values

variable {α T : Type*}

/-- Past values $\{q(t) \mid q \in B \text{ and } t \mathrel{R} s\}$ of a set of propositions
`B : NonemptySet (T → α)` at time `s : T`. -/
def pastValues (F : TimeFrame T) (B : NonemptySet (T → α)) (s : T) : Set α :=
  {a : α | ∃ q ∈ B, ∃ t : T, F.rel t s ∧ q t = a}

/-- Future values $\{q(t) \mid q \in B \text{ and } s \mathrel{R} t\}$ of a set of propositions
`B : NonemptySet (T → α)` at time `s : T`. -/
def futureValues (F : TimeFrame T) (B : NonemptySet (T → α)) (s : T) : Set α :=
  {a : α | ∃ q ∈ B, ∃ t : T, F.rel s t ∧ q t = a}

/-- Membership in `pastValues`. -/
@[simp, grind =]
lemma mem_pastValues_iff {F : TimeFrame T} {B : NonemptySet (T → α)} {s : T} {a : α} :
    a ∈ pastValues F B s ↔ ∃ q ∈ B, ∃ t : T, F.rel t s ∧ q t = a := Iff.rfl

/-- Membership in `futureValues`. -/
@[simp, grind =]
lemma mem_futureValues_iff {F : TimeFrame T} {B : NonemptySet (T → α)} {s : T} {a : α} :
    a ∈ futureValues F B s ↔ ∃ q ∈ B, ∃ t : T, F.rel s t ∧ q t = a := Iff.rfl

/-- Pointwise evaluation projection $\{q(s) \mid q \in B\}$ of `B : NonemptySet (T → α)` at
time `s : T`. -/
def projEval (B : NonemptySet (T → α)) (s : T) : NonemptySet α :=
  B.map fun q ↦ q s

/-- Coercion of `projEval B s` to `Set α`. -/
@[simp, grind =]
lemma coe_projEval (B : NonemptySet (T → α)) (s : T) :
    (projEval B s : Set α) = (fun q : T → α ↦ q s) '' (B : Set (T → α)) := rfl

end Values

section InducedOperators

variable {α T : Type*} [PartialOrder α] [BoundedOrder α]

/-- Induced past existential tense operator
${}_{\mathbf{T}} P_{\mathbf{A}}(B)(s) := \Min U(\{q(t) \mid q \in B \text{ and } t \mathrel{R} s\})$
(Definition `\label{def:tnspr}`). -/
noncomputable def tenseP (hA : IsMLUBComplete α) (F : TimeFrame T)
    (B : NonemptySet (T → α)) (s : T) : NonemptySet α :=
  NonemptySet.minimalsUpperBounds hA (pastValues F B s)

/-- Induced future existential tense operator
${}_{\mathbf{T}} F_{\mathbf{A}}(B)(s) := \Min U(\{q(t) \mid q \in B \text{ and } s \mathrel{R} t\})$
(Definition `\label{def:tnspr}`). -/
noncomputable def tenseF (hA : IsMLUBComplete α) (F : TimeFrame T)
    (B : NonemptySet (T → α)) (s : T) : NonemptySet α :=
  NonemptySet.minimalsUpperBounds hA (futureValues F B s)

/-- Induced past universal tense operator
${}_{\mathbf{T}} H_{\mathbf{A}}(B)(s) := \Max L(\{q(t) \mid q \in B \text{ and } t \mathrel{R} s\})$
(Definition `\label{def:tnspr}`). -/
noncomputable def tenseH (hA : IsMLUBComplete α) (F : TimeFrame T)
    (B : NonemptySet (T → α)) (s : T) : NonemptySet α :=
  NonemptySet.maximalsLowerBounds hA (pastValues F B s)

/-- Induced future universal tense operator
${}_{\mathbf{T}} G_{\mathbf{A}}(B)(s) := \Max L(\{q(t) \mid q \in B \text{ and } s \mathrel{R} t\})$
(Definition `\label{def:tnspr}`). -/
noncomputable def tenseG (hA : IsMLUBComplete α) (F : TimeFrame T)
    (B : NonemptySet (T → α)) (s : T) : NonemptySet α :=
  NonemptySet.maximalsLowerBounds hA (futureValues F B s)

/-- Coercion of `tenseP hA F B s` to `Set α`. -/
@[simp, grind =]
lemma coe_tenseP (hA : IsMLUBComplete α) (F : TimeFrame T)
    (B : NonemptySet (T → α)) (s : T) :
    (tenseP hA F B s : Set α) = {y | Minimal (· ∈ upperBounds (pastValues F B s)) y} := rfl

/-- Coercion of `tenseF hA F B s` to `Set α`. -/
@[simp, grind =]
lemma coe_tenseF (hA : IsMLUBComplete α) (F : TimeFrame T)
    (B : NonemptySet (T → α)) (s : T) :
    (tenseF hA F B s : Set α) = {y | Minimal (· ∈ upperBounds (futureValues F B s)) y} := rfl

/-- Coercion of `tenseH hA F B s` to `Set α`. -/
@[simp, grind =]
lemma coe_tenseH (hA : IsMLUBComplete α) (F : TimeFrame T)
    (B : NonemptySet (T → α)) (s : T) :
    (tenseH hA F B s : Set α) = {y | Maximal (· ∈ lowerBounds (pastValues F B s)) y} := rfl

/-- Coercion of `tenseG hA F B s` to `Set α`. -/
@[simp, grind =]
lemma coe_tenseG (hA : IsMLUBComplete α) (F : TimeFrame T)
    (B : NonemptySet (T → α)) (s : T) :
    (tenseG hA F B s : Set α) = {y | Maximal (· ∈ lowerBounds (futureValues F B s)) y} := rfl

/-- Each value `(tenseP hA F B s : Set α)` is an antichain. -/
lemma isAntichain_tenseP (hA : IsMLUBComplete α) (F : TimeFrame T)
    (B : NonemptySet (T → α)) (s : T) :
    IsAntichain (· ≤ ·) (tenseP hA F B s : Set α) :=
  isAntichain_minimals _

/-- Each value `(tenseF hA F B s : Set α)` is an antichain. -/
lemma isAntichain_tenseF (hA : IsMLUBComplete α) (F : TimeFrame T)
    (B : NonemptySet (T → α)) (s : T) :
    IsAntichain (· ≤ ·) (tenseF hA F B s : Set α) :=
  isAntichain_minimals _

/-- Each value `(tenseH hA F B s : Set α)` is an antichain. -/
lemma isAntichain_tenseH (hA : IsMLUBComplete α) (F : TimeFrame T)
    (B : NonemptySet (T → α)) (s : T) :
    IsAntichain (· ≤ ·) (tenseH hA F B s : Set α) :=
  isAntichain_maximals _

/-- Each value `(tenseG hA F B s : Set α)` is an antichain. -/
lemma isAntichain_tenseG (hA : IsMLUBComplete α) (F : TimeFrame T)
    (B : NonemptySet (T → α)) (s : T) :
    IsAntichain (· ≤ ·) (tenseG hA F B s : Set α) :=
  isAntichain_maximals _

/-! ### Lemma `\label{xproptense}` -/

/-- Lemma `\label{xproptense}` (i): `P(L(B)) = P(Max L(B))`. -/
theorem tenseP_lowerBounds (hA : IsMLUBComplete α) (F : TimeFrame T) (B : NonemptySet (T → α)) :
    tenseP hA F (NonemptySet.lowerBoundsNonempty (B : Set (T → α))) =
      tenseP hA F (NonemptySet.maximalsLowerBounds (IsMLUBComplete.pi fun _ ↦ hA)
        (B : Set (T → α))) := by
  funext s
  apply SetLike.coe_injective
  have hU : upperBounds (pastValues F (NonemptySet.lowerBoundsNonempty (B : Set (T → α))) s) =
      upperBounds (pastValues F
        (NonemptySet.maximalsLowerBounds (IsMLUBComplete.pi fun _ ↦ hA) (B : Set (T → α))) s) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro r hr _ ⟨q, hq, t, hts, rfl⟩
      exact hr ⟨q, hq.1, t, hts, rfl⟩
    · rintro r hr _ ⟨p, hp, t, hts, rfl⟩
      obtain ⟨q, hq, hpq⟩ := (IsMLUBComplete.pi fun _ ↦ hA).2 (B : Set (T → α)) B.nonempty p hp
      exact (hpq t).trans (hr ⟨q, hq, t, hts, rfl⟩)
  simp only [coe_tenseP, hU]

/-- Lemma `\label{xproptense}` (ii): `F(L(B)) = F(Max L(B))`. -/
theorem tenseF_lowerBounds (hA : IsMLUBComplete α) (F : TimeFrame T) (B : NonemptySet (T → α)) :
    tenseF hA F (NonemptySet.lowerBoundsNonempty (B : Set (T → α))) =
      tenseF hA F (NonemptySet.maximalsLowerBounds (IsMLUBComplete.pi fun _ ↦ hA)
        (B : Set (T → α))) :=
  tenseP_lowerBounds hA F.dual B

/-- Lemma `\label{xproptense}` (iii): `H(U(B)) = H(Min U(B))`. -/
theorem tenseH_upperBounds (hA : IsMLUBComplete α) (F : TimeFrame T) (B : NonemptySet (T → α)) :
    tenseH hA F (NonemptySet.upperBoundsNonempty (B : Set (T → α))) =
      tenseH hA F (NonemptySet.minimalsUpperBounds (IsMLUBComplete.pi fun _ ↦ hA)
        (B : Set (T → α))) := by
  funext s
  apply SetLike.coe_injective
  have hL : lowerBounds (pastValues F (NonemptySet.upperBoundsNonempty (B : Set (T → α))) s) =
      lowerBounds (pastValues F
        (NonemptySet.minimalsUpperBounds (IsMLUBComplete.pi fun _ ↦ hA) (B : Set (T → α))) s) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro r hr _ ⟨q, hq, t, hts, rfl⟩
      exact hr ⟨q, hq.1, t, hts, rfl⟩
    · rintro r hr _ ⟨p, hp, t, hts, rfl⟩
      obtain ⟨q, hq, hqp⟩ := (IsMLUBComplete.pi fun _ ↦ hA).1 (B : Set (T → α)) B.nonempty p hp
      exact (hr ⟨q, hq, t, hts, rfl⟩).trans (hqp t)
  simp only [coe_tenseH, hL]

/-- Lemma `\label{xproptense}` (iv): `G(U(B)) = G(Min U(B))`. -/
theorem tenseG_upperBounds (hA : IsMLUBComplete α) (F : TimeFrame T) (B : NonemptySet (T → α)) :
    tenseG hA F (NonemptySet.upperBoundsNonempty (B : Set (T → α))) =
      tenseG hA F (NonemptySet.minimalsUpperBounds (IsMLUBComplete.pi fun _ ↦ hA)
        (B : Set (T → α))) :=
  tenseH_upperBounds hA F.dual B

/-! ### Theorem `\label{propdual}` and Remark `\label{duality}` -/

/-- Theorem `\label{propdual}` (first equality): ${}_{\mathbf{T}} P_{\mathbf{A}} =
{}_{\mathbf{T}} H_{\mathbf{A}^{op}}$. -/
theorem tenseP_eq_tenseH_dual (hA : IsMLUBComplete α) (F : TimeFrame T)
    (B : NonemptySet (T → α)) (s : T) :
    (tenseP hA F B s : Set α) =
      ofDual ⁻¹' (tenseH hA.dual F (NonemptySet.piLift toDual B) s : Set αᵒᵈ) := by
  ext a
  simp only [coe_tenseP, coe_tenseH, mem_ofPred_eq, mem_upperBounds, mem_lowerBounds,
    mem_pastValues_iff]
  constructor
  · rintro ⟨ha₁, ha₂⟩
    refine ⟨?_, fun y hy hyx ↦ ?_⟩
    · rintro _ ⟨_, ⟨q, hq, rfl⟩, t, hts, rfl⟩
      exact ha₁ (q t) ⟨q, hq, t, hts, rfl⟩
    · have hy' : ∀ x ∈ pastValues F B s, x ≤ ofDual y := by
        rintro _ ⟨q, hq, t, hts, rfl⟩
        exact hy (toDual (q t)) ⟨fun u ↦ toDual (q u), ⟨q, hq, rfl⟩, t, hts, rfl⟩
      exact ha₂ hy' hyx
  · rintro ⟨ha₁, ha₂⟩
    refine ⟨?_, fun y hy hyx ↦ ?_⟩
    · rintro _ ⟨q, hq, t, hts, rfl⟩
      exact ha₁ (toDual (q t)) ⟨fun u ↦ toDual (q u), ⟨q, hq, rfl⟩, t, hts, rfl⟩
    · have hy' : ∀ x ∈ pastValues F (NonemptySet.piLift toDual B) s, toDual y ≤ x := by
        rintro _ ⟨_, ⟨q, hq, rfl⟩, t, hts, rfl⟩
        exact hy (q t) ⟨q, hq, t, hts, rfl⟩
      exact ha₂ hy' hyx

/-- Theorem `\label{propdual}` (second equality): ${}_{\mathbf{T}} P_{\mathbf{A}} =
{}_{\mathbf{T}^{op}} F_{\mathbf{A}}$. -/
theorem tenseP_eq_tenseF_op (hA : IsMLUBComplete α) (F : TimeFrame T) :
    tenseP hA F = tenseF hA F.dual := rfl

/-- Theorem `\label{propdual}` (third equality): ${}_{\mathbf{T}} P_{\mathbf{A}} =
{}_{\mathbf{T}^{op}} G_{\mathbf{A}^{op}}$. -/
theorem tenseP_eq_tenseG_dual_op (hA : IsMLUBComplete α) (F : TimeFrame T)
    (B : NonemptySet (T → α)) (s : T) :
    (tenseP hA F B s : Set α) =
      ofDual ⁻¹' (tenseG hA.dual F.dual (NonemptySet.piLift toDual B) s : Set αᵒᵈ) :=
  tenseP_eq_tenseH_dual hA F B s

/-- Theorem `\label{propdual}` (naturality for `P`): an order isomorphism $f : \mathbf{A} \simeqo
\mathbf{A}'$ intertwines ${}_{\mathbf{T}} P_{\mathbf{A}}$ and
${}_{\mathbf{T}} P_{\mathbf{A}'}$. -/
theorem map_tenseP_eq_tenseP_piLift {β : Type*} [PartialOrder β] [BoundedOrder β]
    (hA : IsMLUBComplete α) (e : α ≃o β) (F : TimeFrame T) (B : NonemptySet (T → α)) :
    (fun s ↦ (tenseP hA F B s).map e) =
      tenseP ((OrderIso.isMLUBComplete_iff e).mp hA) F (NonemptySet.piLift e B) := by
  funext s
  apply SetLike.coe_injective
  ext a'
  simp only [NonemptySet.coe_map, coe_tenseP, mem_image, mem_ofPred_eq,
    mem_upperBounds, mem_pastValues_iff]
  constructor
  · rintro ⟨a, ⟨ha₁, ha₂⟩, rfl⟩
    refine ⟨?_, fun y' hy' hle ↦ ?_⟩
    · rintro _ ⟨_, ⟨q, hq, rfl⟩, t, hts, rfl⟩
      exact e.monotone (ha₁ (q t) ⟨q, hq, t, hts, rfl⟩)
    · have hy : ∀ x ∈ pastValues F B s, x ≤ e.symm y' := by
        rintro _ ⟨q, hq, t, hts, rfl⟩
        have h1 : e (q t) ≤ y' := hy' (e (q t)) ⟨fun u ↦ e (q u), ⟨q, hq, rfl⟩, t, hts, rfl⟩
        simpa using e.symm.monotone h1
      have hsymm : a ≤ e.symm y' := ha₂ hy (by simpa using e.symm.monotone hle)
      simpa using e.monotone hsymm
  · rintro ⟨ha'₁, ha'₂⟩
    refine ⟨e.symm a', ⟨?_, fun y hy hle ↦ ?_⟩, e.apply_symm_apply a'⟩
    · rintro _ ⟨q, hq, t, hts, rfl⟩
      have h1 : e (q t) ≤ a' := ha'₁ (e (q t)) ⟨fun u ↦ e (q u), ⟨q, hq, rfl⟩, t, hts, rfl⟩
      simpa using e.symm.monotone h1
    · have hy' : ∀ x' ∈ pastValues F (NonemptySet.piLift e B) s, x' ≤ e y := by
        rintro _ ⟨_, ⟨q, hq, rfl⟩, t, hts, rfl⟩
        exact e.monotone (hy (q t) ⟨q, hq, t, hts, rfl⟩)
      have h1 : a' ≤ e y := ha'₂ hy' (by simpa using e.monotone hle)
      simpa using e.symm.monotone h1

/-- Theorem `\label{propdual}` (naturality for `F`). -/
theorem map_tenseF_eq_tenseF_piLift {β : Type*} [PartialOrder β] [BoundedOrder β]
    (hA : IsMLUBComplete α) (e : α ≃o β) (F : TimeFrame T) (B : NonemptySet (T → α)) :
    (fun s ↦ (tenseF hA F B s).map e) =
      tenseF ((OrderIso.isMLUBComplete_iff e).mp hA) F (NonemptySet.piLift e B) :=
  map_tenseP_eq_tenseP_piLift hA e F.dual B

/-- Theorem `\label{propdual}` (naturality for `H`). -/
theorem map_tenseH_eq_tenseH_piLift {β : Type*} [PartialOrder β] [BoundedOrder β]
    (hA : IsMLUBComplete α) (e : α ≃o β) (F : TimeFrame T) (B : NonemptySet (T → α)) :
    (fun s ↦ (tenseH hA F B s).map e) =
      tenseH ((OrderIso.isMLUBComplete_iff e).mp hA) F (NonemptySet.piLift e B) := by
  funext s
  apply SetLike.coe_injective
  ext a'
  simp only [NonemptySet.coe_map, coe_tenseH, mem_image, mem_ofPred_eq,
    mem_lowerBounds, mem_pastValues_iff]
  constructor
  · rintro ⟨a, ⟨ha₁, ha₂⟩, rfl⟩
    refine ⟨?_, fun y' hy' hle ↦ ?_⟩
    · rintro _ ⟨_, ⟨q, hq, rfl⟩, t, hts, rfl⟩
      exact e.monotone (ha₁ (q t) ⟨q, hq, t, hts, rfl⟩)
    · have hy : ∀ x ∈ pastValues F B s, e.symm y' ≤ x := by
        rintro _ ⟨q, hq, t, hts, rfl⟩
        have h1 : y' ≤ e (q t) := hy' (e (q t)) ⟨fun u ↦ e (q u), ⟨q, hq, rfl⟩, t, hts, rfl⟩
        simpa using e.symm.monotone h1
      have hsymm : e.symm y' ≤ a := ha₂ hy (by simpa using e.symm.monotone hle)
      simpa using e.monotone hsymm
  · rintro ⟨ha'₁, ha'₂⟩
    refine ⟨e.symm a', ⟨?_, fun y hy hle ↦ ?_⟩, e.apply_symm_apply a'⟩
    · rintro _ ⟨q, hq, t, hts, rfl⟩
      have h1 : a' ≤ e (q t) := ha'₁ (e (q t)) ⟨fun u ↦ e (q u), ⟨q, hq, rfl⟩, t, hts, rfl⟩
      simpa using e.symm.monotone h1
    · have hy' : ∀ x' ∈ pastValues F (NonemptySet.piLift e B) s, e y ≤ x' := by
        rintro _ ⟨_, ⟨q, hq, rfl⟩, t, hts, rfl⟩
        exact e.monotone (hy (q t) ⟨q, hq, t, hts, rfl⟩)
      have h1 : e y ≤ a' := ha'₂ hy' (by simpa using e.monotone hle)
      simpa using e.symm.monotone h1

/-- Theorem `\label{propdual}` (naturality for `G`). -/
theorem map_tenseG_eq_tenseG_piLift {β : Type*} [PartialOrder β] [BoundedOrder β]
    (hA : IsMLUBComplete α) (e : α ≃o β) (F : TimeFrame T) (B : NonemptySet (T → α)) :
    (fun s ↦ (tenseG hA F B s).map e) =
      tenseG ((OrderIso.isMLUBComplete_iff e).mp hA) F (NonemptySet.piLift e B) :=
  map_tenseH_eq_tenseH_piLift hA e F.dual B

/-- Remark `\label{duality}`: in a poset equipped with an antitone involution `'`,
$P(B) = H(B')'$ and $F(B) = G(B')'$. -/
theorem AntitoneInvolution.tenseP_eq_map_tenseH (ι : AntitoneInvolution α)
    (hA : IsMLUBComplete α) (F : TimeFrame T) (B : NonemptySet (T → α)) (s : T) :
    tenseP hA F B s = (tenseH hA F (NonemptySet.piLift ι.neg B) s).map ι.neg := by
  apply SetLike.coe_injective
  ext a
  simp only [coe_tenseP, NonemptySet.coe_map, coe_tenseH, mem_image, mem_ofPred_eq,
    mem_upperBounds, mem_lowerBounds, mem_pastValues_iff]
  constructor
  · rintro ⟨ha₁, ha₂⟩
    refine ⟨ι.neg a, ⟨?_, fun y hy hle ↦ ?_⟩, ι.involutive' a⟩
    · rintro _ ⟨_, ⟨q, hq, rfl⟩, t, hts, rfl⟩
      exact ι.antitone' (ha₁ (q t) ⟨q, hq, t, hts, rfl⟩)
    · have hy' : ∀ x ∈ pastValues F B s, x ≤ ι.neg y := by
        rintro _ ⟨q, hq, t, hts, rfl⟩
        have h1 : y ≤ ι.neg (q t) :=
          hy (ι.neg (q t)) ⟨fun u ↦ ι.neg (q u), ⟨q, hq, rfl⟩, t, hts, rfl⟩
        simpa [ι.involutive'] using ι.antitone' h1
      have h2 : a ≤ ι.neg y := ha₂ hy' (by simpa [ι.involutive'] using ι.antitone' hle)
      simpa [ι.involutive'] using ι.antitone' h2
  · rintro ⟨b, ⟨hb₁, hb₂⟩, rfl⟩
    refine ⟨?_, fun y hy hle ↦ ?_⟩
    · rintro _ ⟨q, hq, t, hts, rfl⟩
      have h1 : b ≤ ι.neg (q t) :=
        hb₁ (ι.neg (q t)) ⟨fun u ↦ ι.neg (q u), ⟨q, hq, rfl⟩, t, hts, rfl⟩
      simpa [ι.involutive'] using ι.antitone' h1
    · have hy' : ∀ x ∈ pastValues F (NonemptySet.piLift ι.neg B) s, ι.neg y ≤ x := by
        rintro _ ⟨_, ⟨q, hq, rfl⟩, t, hts, rfl⟩
        exact ι.antitone' (hy (q t) ⟨q, hq, t, hts, rfl⟩)
      have h1 : ι.neg y ≤ b := hb₂ hy' (by simpa [ι.involutive'] using ι.antitone' hle)
      simpa [ι.involutive'] using ι.antitone' h1

/-- Remark `\label{duality}` (future counterpart): $F(B) = G(B')'$. -/
theorem AntitoneInvolution.tenseF_eq_map_tenseG (ι : AntitoneInvolution α)
    (hA : IsMLUBComplete α) (F : TimeFrame T) (B : NonemptySet (T → α)) (s : T) :
    tenseF hA F B s = (tenseG hA F (NonemptySet.piLift ι.neg B) s).map ι.neg :=
  ι.tenseP_eq_map_tenseH hA F.dual B s

end InducedOperators

/-! ### Transformation Function `\varphi` and Composition -/

section Transform

variable {α T : Type*}

/-- The transformation function $\varphi : (\mathcal{P}_+ A)^T \to \mathcal{P}_+(A^T)$ sending
$B$ to $\{q \in A^T \mid \forall t \in T, q(t) \in B(t)\}$ (Definition `\label{def:trsfm}`). -/
noncomputable def transform (B : T → NonemptySet α) : NonemptySet (T → α) where
  carrier := {q : T → α | ∀ t : T, q t ∈ B t}
  nonempty' := ⟨fun t ↦ (B t).nonempty.choose, fun t ↦ (B t).nonempty.choose_spec⟩

/-- Membership characterization for `transform B`. -/
@[simp, grind =]
lemma mem_transform_iff {B : T → NonemptySet α} {q : T → α} :
    q ∈ transform B ↔ ∀ t : T, q t ∈ B t := Iff.rfl

/-- Coercion of `transform B` to `Set (T → α)`. -/
@[simp, grind =]
lemma coe_transform (B : T → NonemptySet α) :
    (transform B : Set (T → α)) = {q : T → α | ∀ t : T, q t ∈ B t} := rfl

/-- Helper: in a nonempty family of nonempty sets, every coordinate value `a ∈ B t₀` extends to
some global section `q ∈ transform B` with `q t₀ = a`. -/
lemma exists_mem_transform_eq {B : T → NonemptySet α} {t₀ : T} {a : α} (ha : a ∈ B t₀) :
    ∃ q ∈ transform B, q t₀ = a := by
  classical
  refine ⟨Function.update (fun t ↦ (B t).nonempty.choose) t₀ a, fun t ↦ ?_, Function.update_self ..⟩
  by_cases ht : t = t₀
  · subst ht; simpa using ha
  · simp only [Function.update_of_ne ht]; exact (B t).nonempty.choose_spec

/-- Lemma `\label{lemchl}` (i): $\varphi$ is injective. -/
theorem transform_injective : Function.Injective (transform : (T → NonemptySet α) → _) := by
  intro B C hBC
  funext t
  apply NonemptySet.ext
  ext a
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
  · obtain ⟨q, hq, rfl⟩ := exists_mem_transform_eq ha
    have hqC : q ∈ transform C := hBC ▸ hq
    exact hqC t
  · obtain ⟨q, hq, rfl⟩ := exists_mem_transform_eq ha
    have hqB : q ∈ transform B := hBC.symm ▸ hq
    exact hqB t

/-- Lemma `\label{lemchl}` (ii): if $B(t) = \{p(t)\}$ for all $t \in T$,
then $\varphi(B) = \{p\}$. -/
theorem transform_singleton (p : T → α) :
    transform (fun t ↦ NonemptySet.singleton (p t)) = NonemptySet.singleton p := by
  apply SetLike.coe_injective
  ext q
  simp only [coe_transform, NonemptySet.coe_singleton, mem_ofPred_eq, mem_singleton_iff,
    funext_iff]
  rfl

/-- Lemma `\label{lemchl}` (vii): $B \subseteq C$ if and only if
$\varphi(B) \subseteq \varphi(C)$. -/
theorem funSubset_iff_subset_transform {B C : T → NonemptySet α} :
    funSubset B C ↔ (transform B : Set (T → α)) ⊆ (transform C : Set (T → α)) := by
  refine ⟨fun hBC q hq t ↦ hBC t (hq t), fun hsub t a ha ↦ ?_⟩
  obtain ⟨q, hq, rfl⟩ := exists_mem_transform_eq ha
  exact hsub hq t

section Ordered

variable [Preorder α]

/-- Lemma `\label{lemchl}` (iii): $B \le C$ if and only if $\varphi(B) \le \varphi(C)$. -/
theorem funRelAll_iff_relAll_transform {B C : T → NonemptySet α} :
    funRelAll B C ↔ relAll (transform B : Set (T → α)) (transform C : Set (T → α)) := by
  refine ⟨fun hBC p hp q hq t ↦ hBC t (p t) (hp t) (q t) (hq t), fun hrel t a ha b hb ↦ ?_⟩
  obtain ⟨p, hp, rfl⟩ := exists_mem_transform_eq ha
  obtain ⟨q, hq, rfl⟩ := exists_mem_transform_eq hb
  exact hrel p hp q hq t

/-- Lemma `\label{lemchl}` (iv): $B \le_1 C$ if and only if $\varphi(B) \le_1 \varphi(C)$. -/
theorem funRelHoare_iff_relHoare_transform {B C : T → NonemptySet α} :
    funRelHoare B C ↔ relHoare (transform B : Set (T → α)) (transform C : Set (T → α)) := by
  refine ⟨fun hBC p hp ↦ ?_, fun hrel t a ha ↦ ?_⟩
  · choose q hq hpq using fun t ↦ hBC t (p t) (hp t)
    exact ⟨q, hq, hpq⟩
  · obtain ⟨p, hp, rfl⟩ := exists_mem_transform_eq ha
    obtain ⟨q, hq, hpq⟩ := hrel p hp
    exact ⟨q t, hq t, hpq t⟩

/-- Lemma `\label{lemchl}` (v): $B \le_2 C$ if and only if $\varphi(B) \le_2 \varphi(C)$. -/
theorem funRelSmyth_iff_relSmyth_transform {B C : T → NonemptySet α} :
    funRelSmyth B C ↔ relSmyth (transform B : Set (T → α)) (transform C : Set (T → α)) := by
  refine ⟨fun hBC q hq ↦ ?_, fun hrel t b hb ↦ ?_⟩
  · choose p hp hpq using fun t ↦ hBC t (q t) (hq t)
    exact ⟨p, hp, hpq⟩
  · obtain ⟨q, hq, rfl⟩ := exists_mem_transform_eq hb
    obtain ⟨p, hp, hpq⟩ := hrel q hq
    exact ⟨p t, hp t, hpq t⟩

/-- Lemma `\label{lemchl}` (vi): $B \sqsubseteq C$ if and only if
$\varphi(B) \sqsubseteq \varphi(C)$. -/
theorem funRelEx_iff_relEx_transform {B C : T → NonemptySet α} :
    funRelEx B C ↔ relEx (transform B : Set (T → α)) (transform C : Set (T → α)) := by
  refine ⟨fun hBC ↦ ?_, fun ⟨p, hp, q, hq, hpq⟩ t ↦ ⟨p t, hp t, q t, hq t, hpq t⟩⟩
  choose p hp q hq hpq using hBC
  exact ⟨p, hp, q, hq, hpq⟩

end Ordered

/-- Composition $X * Y := X \circ \varphi \circ Y$ of two poset tense operators
(Definition 3.8). -/
noncomputable def tenseComp (X Y : NonemptySet (T → α) → T → NonemptySet α)
    (B : NonemptySet (T → α)) : T → NonemptySet α :=
  X (transform (Y B))

/-- Definitional unfolding of `tenseComp`. -/
lemma tenseComp_def (X Y : NonemptySet (T → α) → T → NonemptySet α) :
    tenseComp X Y = fun B ↦ X (transform (Y B)) := rfl

/-- Evaluation of `tenseComp X Y` on `B`. -/
@[simp, grind =]
lemma tenseComp_apply (X Y : NonemptySet (T → α) → T → NonemptySet α)
    (B : NonemptySet (T → α)) :
    tenseComp X Y B = X (transform (Y B)) := rfl

end Transform

/-! ### Theorems `\label{prop3}`, `\label{th2}` -/

section MainTenseTheorems

variable {α T : Type*} [PartialOrder α] [BoundedOrder α]

/-- Theorem `\label{prop3}` (for `P`): when `R` is reflexive, $q \le (\varphi \circ P)(q)$. -/
theorem relAll_singleton_transform_tenseP (hA : IsMLUBComplete α) {F : TimeFrame T}
    (hF : F.IsReflexive) (q : T → α) :
    relAll (NonemptySet.singleton q : Set (T → α))
      (transform (tenseP hA F (NonemptySet.singleton q))) := by
  intro q' hq' p hp s
  rw [NonemptySet.coe_singleton, mem_singleton_iff] at hq'
  subst hq'
  exact (hp s).1 ⟨q', rfl, s, hF s, rfl⟩

/-- Theorem `\label{prop3}` (for `F`): when `R` is reflexive, $q \le (\varphi \circ F)(q)$. -/
theorem relAll_singleton_transform_tenseF (hA : IsMLUBComplete α) {F : TimeFrame T}
    (hF : F.IsReflexive) (q : T → α) :
    relAll (NonemptySet.singleton q : Set (T → α))
      (transform (tenseF hA F (NonemptySet.singleton q))) :=
  relAll_singleton_transform_tenseP hA hF.dual q

/-- Theorem `\label{prop3}` (for `H`): when `R` is reflexive, $(\varphi \circ H)(q) \le q$. -/
theorem relAll_transform_tenseH_singleton (hA : IsMLUBComplete α) {F : TimeFrame T}
    (hF : F.IsReflexive) (q : T → α) :
    relAll (transform (tenseH hA F (NonemptySet.singleton q)))
      (NonemptySet.singleton q : Set (T → α)) := by
  intro p hp q' hq' s
  rw [NonemptySet.coe_singleton, mem_singleton_iff] at hq'
  subst hq'
  exact (hp s).1 ⟨q', rfl, s, hF s, rfl⟩

/-- Theorem `\label{prop3}` (for `G`): when `R` is reflexive, $(\varphi \circ G)(q) \le q$. -/
theorem relAll_transform_tenseG_singleton (hA : IsMLUBComplete α) {F : TimeFrame T}
    (hF : F.IsReflexive) (q : T → α) :
    relAll (transform (tenseG hA F (NonemptySet.singleton q)))
      (NonemptySet.singleton q : Set (T → α)) :=
  relAll_transform_tenseH_singleton hA hF.dual q

omit [PartialOrder α] [BoundedOrder α] in
/-- Helper: `pastValues F (transform B) s = ⋃ t ∈ {t | F.rel t s}, (B t : Set α)`. -/
lemma pastValues_transform (F : TimeFrame T) (B : T → NonemptySet α) (s : T) :
    pastValues F (transform B) s = ⋃ t ∈ {t : T | F.rel t s}, (B t : Set α) := by
  ext a
  simp only [mem_pastValues_iff, mem_transform_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
  refine ⟨fun ⟨q, hq, t, hts, hqa⟩ ↦ ⟨t, hts, hqa ▸ hq t⟩, fun ⟨t, hts, ha⟩ ↦ ?_⟩
  obtain ⟨q, hq, rfl⟩ := exists_mem_transform_eq ha
  exact ⟨q, hq, t, hts, rfl⟩

omit [PartialOrder α] [BoundedOrder α] in
/-- Helper: `futureValues F (transform B) s = ⋃ t ∈ {t | F.rel s t}, (B t : Set α)`. -/
lemma futureValues_transform (F : TimeFrame T) (B : T → NonemptySet α) (s : T) :
    futureValues F (transform B) s = ⋃ t ∈ {t : T | F.rel s t}, (B t : Set α) :=
  pastValues_transform F.dual B s

/-- Theorem `\label{prop2}` (for `P`): $P(\varphi(B))(s) = \Min U(\bigcup \{B(t) \mid t R s\})$. -/
theorem tenseP_transform_apply (hA : IsMLUBComplete α) (F : TimeFrame T)
    (B : T → NonemptySet α) (s : T) :
    tenseP hA F (transform B) s =
      NonemptySet.minimalsUpperBounds hA (⋃ t ∈ {t : T | F.rel t s}, (B t : Set α)) := by
  apply SetLike.coe_injective
  simp only [coe_tenseP, NonemptySet.coe_minimalsUpperBounds, pastValues_transform]

/-- Theorem `\label{prop2}` (for `F`): $F(\varphi(B))(s) = \Min U(\bigcup \{B(t) \mid s R t\})$. -/
theorem tenseF_transform_apply (hA : IsMLUBComplete α) (F : TimeFrame T)
    (B : T → NonemptySet α) (s : T) :
    tenseF hA F (transform B) s =
      NonemptySet.minimalsUpperBounds hA (⋃ t ∈ {t : T | F.rel s t}, (B t : Set α)) :=
  tenseP_transform_apply hA F.dual B s

/-- Theorem `\label{prop2}` (for `H`): $H(\varphi(B))(s) = \Max L(\bigcup \{B(t) \mid t R s\})$. -/
theorem tenseH_transform_apply (hA : IsMLUBComplete α) (F : TimeFrame T)
    (B : T → NonemptySet α) (s : T) :
    tenseH hA F (transform B) s =
      NonemptySet.maximalsLowerBounds hA (⋃ t ∈ {t : T | F.rel t s}, (B t : Set α)) := by
  apply SetLike.coe_injective
  simp only [coe_tenseH, NonemptySet.coe_maximalsLowerBounds, pastValues_transform]

/-- Theorem `\label{prop2}` (for `G`): $G(\varphi(B))(s) = \Max L(\bigcup \{B(t) \mid s R t\})$. -/
theorem tenseG_transform_apply (hA : IsMLUBComplete α) (F : TimeFrame T)
    (B : T → NonemptySet α) (s : T) :
    tenseG hA F (transform B) s =
      NonemptySet.maximalsLowerBounds hA (⋃ t ∈ {t : T | F.rel s t}, (B t : Set α)) :=
  tenseH_transform_apply hA F.dual B s

/-- Helper: in a bounded MLUB-complete poset, `upperBounds Y ⊆ upperBounds X` implies
`Min U(X) ≤₂ Min U(Y)` even when `X` or `Y` is empty. -/
lemma relSmyth_minimalsUpperBounds_of_subset (hA : IsMLUBComplete α) {X Y : Set α}
    (hU : upperBounds Y ⊆ upperBounds X) :
    relSmyth (NonemptySet.minimalsUpperBounds hA X : Set α)
      (NonemptySet.minimalsUpperBounds hA Y : Set α) := by
  intro y hy
  by_cases hX : X.Nonempty
  · obtain ⟨x, hx, hxy⟩ := hA.1 X hX y (hU hy.1)
    exact ⟨x, hx, hxy⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hX
    subst hX
    refine ⟨⊥, ?_, bot_le⟩
    rw [NonemptySet.coe_minimalsUpperBounds, upperBounds_empty]
    exact ⟨Set.mem_univ ⊥, fun _ _ _ ↦ bot_le⟩

/-- Helper: in a bounded MLUB-complete poset, `lowerBounds X ⊆ lowerBounds Y` implies
`Max L(X) ≤₁ Max L(Y)` even when `X` or `Y` is empty. -/
lemma relHoare_maximalsLowerBounds_of_subset (hA : IsMLUBComplete α) {X Y : Set α}
    (hL : lowerBounds X ⊆ lowerBounds Y) :
    relHoare (NonemptySet.maximalsLowerBounds hA X : Set α)
      (NonemptySet.maximalsLowerBounds hA Y : Set α) := by
  intro x hx
  by_cases hY : Y.Nonempty
  · obtain ⟨y, hy, hxy⟩ := hA.2 Y hY x (hL hx.1)
    exact ⟨y, hy, hxy⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hY
    subst hY
    refine ⟨⊤, ?_, le_top⟩
    rw [NonemptySet.coe_maximalsLowerBounds, lowerBounds_empty]
    exact ⟨Set.mem_univ ⊤, fun _ _ _ ↦ le_top⟩

/-- Theorem `\label{thm:ordrs}` (i), part `P`: if $C \subseteq D$ or $C \le_1 D$, then
$P(C) \le_2 P(D)$ and $L(P(C)(s)) \subseteq L(P(D)(s))$ for all $s \in T$. -/
theorem tenseP_mono_relHoare (hA : IsMLUBComplete α) (F : TimeFrame T)
    {C D : NonemptySet (T → α)}
    (hCD : (C : Set (T → α)) ⊆ (D : Set (T → α)) ∨ relHoare (C : Set (T → α)) (D : Set (T → α))) :
    funRelSmyth (tenseP hA F C) (tenseP hA F D) ∧
      ∀ s : T, lowerBounds (tenseP hA F C s : Set α) ⊆ lowerBounds (tenseP hA F D s : Set α) := by
  have h1 : relHoare (C : Set (T → α)) (D : Set (T → α)) :=
    hCD.elim (fun h ↦ (subset_relHoare_relSmyth h).1) id
  have hS : ∀ s : T, relSmyth (tenseP hA F C s : Set α) (tenseP hA F D s : Set α) := by
    intro s
    refine relSmyth_minimalsUpperBounds_of_subset hA ?_
    rintro y hy _ ⟨q, hq, t, hts, rfl⟩
    obtain ⟨p, hp, hqp⟩ := h1 q hq
    exact (hqp t).trans (hy ⟨p, hp, t, hts, rfl⟩)
  exact ⟨hS, fun s ↦ (relSmyth_lowerBounds (hS s)).1⟩

/-- Theorem `\label{thm:ordrs}` (i), part `F`. -/
theorem tenseF_mono_relHoare (hA : IsMLUBComplete α) (F : TimeFrame T)
    {C D : NonemptySet (T → α)}
    (hCD : (C : Set (T → α)) ⊆ (D : Set (T → α)) ∨ relHoare (C : Set (T → α)) (D : Set (T → α))) :
    funRelSmyth (tenseF hA F C) (tenseF hA F D) ∧
      ∀ s : T, lowerBounds (tenseF hA F C s : Set α) ⊆ lowerBounds (tenseF hA F D s : Set α) :=
  tenseP_mono_relHoare hA F.dual hCD

/-- Theorem `\label{thm:ordrs}` (ii), part `H`: if $D \subseteq C$ or $C \le_2 D$, then
$H(C) \le_1 H(D)$ and $U(H(D)(s)) \subseteq U(H(C)(s))$ for all $s \in T$. -/
theorem tenseH_mono_relSmyth (hA : IsMLUBComplete α) (F : TimeFrame T)
    {C D : NonemptySet (T → α)}
    (hCD : (D : Set (T → α)) ⊆ (C : Set (T → α)) ∨ relSmyth (C : Set (T → α)) (D : Set (T → α))) :
    funRelHoare (tenseH hA F C) (tenseH hA F D) ∧
      ∀ s : T, upperBounds (tenseH hA F D s : Set α) ⊆ upperBounds (tenseH hA F C s : Set α) := by
  have h2 : relSmyth (C : Set (T → α)) (D : Set (T → α)) :=
    hCD.elim (fun h ↦ (subset_relHoare_relSmyth h).2) id
  have hH : ∀ s : T, relHoare (tenseH hA F C s : Set α) (tenseH hA F D s : Set α) := by
    intro s
    refine relHoare_maximalsLowerBounds_of_subset hA ?_
    rintro x hx _ ⟨p, hp, t, hts, rfl⟩
    obtain ⟨q, hq, hqp⟩ := h2 p hp
    exact (hx ⟨q, hq, t, hts, rfl⟩).trans (hqp t)
  exact ⟨hH, fun s ↦ (relHoare_upperBounds (hH s)).1⟩

/-- Theorem `\label{thm:ordrs}` (ii), part `G`. -/
theorem tenseG_mono_relSmyth (hA : IsMLUBComplete α) (F : TimeFrame T)
    {C D : NonemptySet (T → α)}
    (hCD : (D : Set (T → α)) ⊆ (C : Set (T → α)) ∨ relSmyth (C : Set (T → α)) (D : Set (T → α))) :
    funRelHoare (tenseG hA F C) (tenseG hA F D) ∧
      ∀ s : T, upperBounds (tenseG hA F D s : Set α) ⊆ upperBounds (tenseG hA F C s : Set α) :=
  tenseH_mono_relSmyth hA F.dual hCD

/-- Theorem `\label{thm:ordrs}` (iii): in a serial time frame, $H(C) \le P(C)$ and
$G(C) \le F(C)$. -/
theorem tenseH_relAll_tenseP (hA : IsMLUBComplete α) {F : TimeFrame T} (hF : F.IsSerial)
    (C : NonemptySet (T → α)) :
    funRelAll (tenseH hA F C) (tenseP hA F C) ∧ funRelAll (tenseG hA F C) (tenseF hA F C) := by
  refine ⟨fun s x hx y hy ↦ ?_, fun s x hx y hy ↦ ?_⟩
  · obtain ⟨u, hus⟩ := hF.1 s
    obtain ⟨q, hq⟩ := C.nonempty
    exact (hx.1 ⟨q, hq, u, hus, rfl⟩).trans (hy.1 ⟨q, hq, u, hus, rfl⟩)
  · obtain ⟨u, hsu⟩ := hF.2 s
    obtain ⟨q, hq⟩ := C.nonempty
    exact (hx.1 ⟨q, hq, u, hsu, rfl⟩).trans (hy.1 ⟨q, hq, u, hsu, rfl⟩)

/-- Theorem `\label{thm:ordrs}` (iv), part `P`: $P(C) = P(LU(C))$. -/
theorem tenseP_lowerBounds_upperBounds (hA : IsMLUBComplete α) (F : TimeFrame T)
    (C : NonemptySet (T → α)) :
    tenseP hA F C =
      tenseP hA F (NonemptySet.lowerBoundsNonempty (upperBounds (C : Set (T → α)))) := by
  classical
  funext s
  apply SetLike.coe_injective
  have hU : upperBounds (pastValues F C s) =
      upperBounds (pastValues F
        (NonemptySet.lowerBoundsNonempty (upperBounds (C : Set (T → α)))) s) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro u hu _ ⟨q, hq, t, hts, rfl⟩
      have hu_fun : Function.update (fun _ ↦ (⊤ : α)) t u ∈ upperBounds (C : Set (T → α)) := by
        intro p hp r
        by_cases hrt : r = t
        · rw [hrt, Function.update_self]; exact hu ⟨p, hp, t, hts, rfl⟩
        · simp [hrt]
      simpa using hq hu_fun t
    · rintro u hu _ ⟨p, hp, t, hts, rfl⟩
      exact hu ⟨p, subset_lowerBounds_upperBounds _ hp, t, hts, rfl⟩
  simp only [coe_tenseP, hU]

/-- Theorem `\label{thm:ordrs}` (iv), part `F`: $F(C) = F(LU(C))$. -/
theorem tenseF_lowerBounds_upperBounds (hA : IsMLUBComplete α) (F : TimeFrame T)
    (C : NonemptySet (T → α)) :
    tenseF hA F C =
      tenseF hA F (NonemptySet.lowerBoundsNonempty (upperBounds (C : Set (T → α)))) :=
  tenseP_lowerBounds_upperBounds hA F.dual C

/-- Theorem `\label{thm:ordrs}` (iv), part `G`: $G(D) = G(UL(D))$. -/
theorem tenseG_upperBounds_lowerBounds (hA : IsMLUBComplete α) (F : TimeFrame T)
    (D : NonemptySet (T → α)) :
    tenseG hA F D =
      tenseG hA F (NonemptySet.upperBoundsNonempty (lowerBounds (D : Set (T → α)))) := by
  classical
  funext s
  apply SetLike.coe_injective
  have hL : lowerBounds (futureValues F D s) =
      lowerBounds (futureValues F
        (NonemptySet.upperBoundsNonempty (lowerBounds (D : Set (T → α)))) s) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro l hl _ ⟨q, hq, t, hst, rfl⟩
      have hl_fun : Function.update (fun _ ↦ (⊥ : α)) t l ∈ lowerBounds (D : Set (T → α)) := by
        intro p hp r
        by_cases hrt : r = t
        · rw [hrt, Function.update_self]; exact hl ⟨p, hp, t, hst, rfl⟩
        · simp [hrt]
      simpa using hq hl_fun t
    · rintro l hl _ ⟨p, hp, t, hst, rfl⟩
      exact hl ⟨p, subset_upperBounds_lowerBounds _ hp, t, hst, rfl⟩
  simp only [coe_tenseG, hL]

/-- Theorem `\label{thm:ordrs}` (iv), part `H`: $H(D) = H(UL(D))$. -/
theorem tenseH_upperBounds_lowerBounds (hA : IsMLUBComplete α) (F : TimeFrame T)
    (D : NonemptySet (T → α)) :
    tenseH hA F D =
      tenseH hA F (NonemptySet.upperBoundsNonempty (lowerBounds (D : Set (T → α)))) :=
  tenseG_upperBounds_lowerBounds hA F.dual D

/-- Theorem `\label{thm:ordrs}` (v): when `R` is reflexive,
$H(C) \le C \le P(C)$ and $G(C) \le C \le F(C)$. -/
theorem tenseH_relAll_projEval_relAll_tenseP (hA : IsMLUBComplete α) {F : TimeFrame T}
    (hF : F.IsReflexive) (C : NonemptySet (T → α)) :
    (funRelAll (tenseH hA F C) (projEval C) ∧ funRelAll (projEval C) (tenseP hA F C)) ∧
      (funRelAll (tenseG hA F C) (projEval C) ∧ funRelAll (projEval C) (tenseF hA F C)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro s x hx y hy
    rw [coe_projEval, mem_image] at hy
    obtain ⟨q, hq, rfl⟩ := hy
    exact hx.1 ⟨q, hq, s, hF s, rfl⟩
  · intro s x hx y hy
    rw [coe_projEval, mem_image] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    exact hy.1 ⟨q, hq, s, hF s, rfl⟩
  · intro s x hx y hy
    rw [coe_projEval, mem_image] at hy
    obtain ⟨q, hq, rfl⟩ := hy
    exact hx.1 ⟨q, hq, s, hF.dual s, rfl⟩
  · intro s x hx y hy
    rw [coe_projEval, mem_image] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    exact hy.1 ⟨q, hq, s, hF.dual s, rfl⟩

/-- Theorem `\label{th2}`: the twelve mixed composition inequalities when `R` is reflexive. -/
theorem tense_mixed_comp_ineqs (hA : IsMLUBComplete α) {F : TimeFrame T} (hF : F.IsReflexive)
    (B : NonemptySet (T → α)) :
    (funRelSmyth (tenseP hA F B) (tenseComp (tenseP hA F) (tenseF hA F) B) ∧
     funRelSmyth (tenseF hA F B) (tenseComp (tenseF hA F) (tenseP hA F) B) ∧
     funRelHoare (tenseH hA F B) (tenseComp (tenseH hA F) (tenseP hA F) B) ∧
     funRelHoare (tenseG hA F B) (tenseComp (tenseG hA F) (tenseP hA F) B)) ∧
    (funRelSmyth (tenseComp (tenseP hA F) (tenseH hA F) B) (tenseP hA F B) ∧
     funRelSmyth (tenseComp (tenseF hA F) (tenseH hA F) B) (tenseF hA F B) ∧
     funRelHoare (tenseH hA F B) (tenseComp (tenseH hA F) (tenseF hA F) B) ∧
     funRelHoare (tenseG hA F B) (tenseComp (tenseG hA F) (tenseF hA F) B)) ∧
    (funRelSmyth (tenseComp (tenseP hA F) (tenseG hA F) B) (tenseP hA F B) ∧
     funRelSmyth (tenseComp (tenseF hA F) (tenseG hA F) B) (tenseF hA F B) ∧
     funRelHoare (tenseComp (tenseH hA F) (tenseG hA F) B) (tenseH hA F B) ∧
     funRelHoare (tenseComp (tenseG hA F) (tenseH hA F) B) (tenseG hA F B)) := by
  have hT3 := tenseH_relAll_projEval_relAll_tenseP hA hF B
  have hB_le_P : relAll (B : Set (T → α)) (transform (tenseP hA F B)) := by
    intro q hq p hp s; exact hT3.1.2 s (q s) (Set.mem_image_of_mem _ hq) (p s) (hp s)
  have hB_le_F : relAll (B : Set (T → α)) (transform (tenseF hA F B)) := by
    intro q hq p hp s; exact hT3.2.2 s (q s) (Set.mem_image_of_mem _ hq) (p s) (hp s)
  have hH_le_B : relAll (transform (tenseH hA F B)) (B : Set (T → α)) := by
    intro p hp q hq s; exact hT3.1.1 s (p s) (hp s) (q s) (Set.mem_image_of_mem _ hq)
  have hG_le_B : relAll (transform (tenseG hA F B)) (B : Set (T → α)) := by
    intro p hp q hq s; exact hT3.2.1 s (p s) (hp s) (q s) (Set.mem_image_of_mem _ hq)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · exact (tenseP_mono_relHoare hA F (Or.inr (hB_le_F.to_relHoare (transform _).nonempty))).1
  · exact (tenseF_mono_relHoare hA F (Or.inr (hB_le_P.to_relHoare (transform _).nonempty))).1
  · exact (tenseH_mono_relSmyth hA F (Or.inr (hB_le_P.to_relSmyth B.nonempty))).1
  · exact (tenseG_mono_relSmyth hA F (Or.inr (hB_le_P.to_relSmyth B.nonempty))).1
  · exact (tenseP_mono_relHoare hA F (Or.inr (hH_le_B.to_relHoare B.nonempty))).1
  · exact (tenseF_mono_relHoare hA F (Or.inr (hH_le_B.to_relHoare B.nonempty))).1
  · exact (tenseH_mono_relSmyth hA F (Or.inr (hB_le_F.to_relSmyth B.nonempty))).1
  · exact (tenseG_mono_relSmyth hA F (Or.inr (hB_le_F.to_relSmyth B.nonempty))).1
  · exact (tenseP_mono_relHoare hA F (Or.inr (hG_le_B.to_relHoare B.nonempty))).1
  · exact (tenseF_mono_relHoare hA F (Or.inr (hG_le_B.to_relHoare B.nonempty))).1
  · exact (tenseH_mono_relSmyth hA F (Or.inr (hG_le_B.to_relSmyth (transform _).nonempty))).1
  · exact (tenseG_mono_relSmyth hA F (Or.inr (hH_le_B.to_relSmyth (transform _).nonempty))).1

/-- Theorem `\label{th1}` (general operator bounds): when `R` is reflexive, for any operator
$X : \mathcal{P}_+(A^T) \to (\mathcal{P}_+ A)^T$,
$H * X, G * X \le X \le P * X, F * X$. -/
theorem tense_comp_operator_bounds (hA : IsMLUBComplete α) {F : TimeFrame T} (hF : F.IsReflexive)
    (X : NonemptySet (T → α) → T → NonemptySet α) (B : NonemptySet (T → α)) :
    (funRelAll (tenseComp (tenseH hA F) X B) (X B) ∧
     funRelAll (tenseComp (tenseG hA F) X B) (X B)) ∧
    (funRelAll (X B) (tenseComp (tenseP hA F) X B) ∧
     funRelAll (X B) (tenseComp (tenseF hA F) X B)) := by
  refine ⟨⟨fun s x hx y hy ↦ ?_, fun s x hx y hy ↦ ?_⟩,
    ⟨fun s x hx y hy ↦ ?_, fun s x hx y hy ↦ ?_⟩⟩
  · rw [tenseComp_apply, tenseH_transform_apply] at hx
    exact hx.1 (Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hF s, hy⟩⟩)
  · rw [tenseComp_apply, tenseG_transform_apply] at hx
    exact hx.1 (Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hF.dual s, hy⟩⟩)
  · rw [tenseComp_apply, tenseP_transform_apply] at hy
    exact hy.1 (Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hF s, hx⟩⟩)
  · rw [tenseComp_apply, tenseF_transform_apply] at hy
    exact hy.1 (Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hF.dual s, hx⟩⟩)

/-- Theorem `\label{th1}` (special case): $P \le P * P$, $F \le F * F$, $H * H \le H$, and
$G * G \le G$ when `R` is reflexive. -/
theorem tense_self_comp_bounds (hA : IsMLUBComplete α) {F : TimeFrame T} (hF : F.IsReflexive)
    (B : NonemptySet (T → α)) :
    (funRelAll (tenseP hA F B) (tenseComp (tenseP hA F) (tenseP hA F) B) ∧
     funRelAll (tenseF hA F B) (tenseComp (tenseF hA F) (tenseF hA F) B)) ∧
    (funRelAll (tenseComp (tenseH hA F) (tenseH hA F) B) (tenseH hA F B) ∧
     funRelAll (tenseComp (tenseG hA F) (tenseG hA F) B) (tenseG hA F B)) :=
  ⟨⟨(tense_comp_operator_bounds hA hF (tenseP hA F) B).2.1,
    (tense_comp_operator_bounds hA hF (tenseF hA F) B).2.2⟩,
   ⟨(tense_comp_operator_bounds hA hF (tenseH hA F) B).1.1,
    (tense_comp_operator_bounds hA hF (tenseG hA F) B).1.2⟩⟩

end MainTenseTheorems

/-! ### Dynamic Pairs, Dynamic Posets, and Galois Connections -/

section GaloisConnection

variable {α T : Type*} [Preorder α]

/-- Definition `\label{def:gls}`: mappings `P, G` form a *Galois connection* if
$P(C) \le_2 D \iff C \le_1 G(D)$ (i.e. $\varphi(P(C)) \le_2 D \iff C \le_1 \varphi(G(D))$)
for all $C, D \in \mathcal{P}_+(A^T)$ (Eq. `(Ga)`). -/
def IsTenseGaloisConnection (P G : NonemptySet (T → α) → T → NonemptySet α) : Prop :=
  ∀ C D : NonemptySet (T → α),
    relSmyth (transform (P C)) (D : Set (T → α)) ↔
      relHoare (C : Set (T → α)) (transform (G D))

/-- Theorem `\label{chaga}`: `(P, G)` forms a Galois connection if and only if `(P, G)` satisfies
conditions `(T1)` and `(T2)`. -/
theorem isTenseGaloisConnection_iff (P G : NonemptySet (T → α) → T → NonemptySet α) :
    IsTenseGaloisConnection P G ↔
      ((∀ C D : NonemptySet (T → α),
          relHoare (C : Set (T → α)) (D : Set (T → α)) → funRelSmyth (P C) (P D)) ∧
       (∀ C D : NonemptySet (T → α),
          relSmyth (C : Set (T → α)) (D : Set (T → α)) → funRelHoare (G C) (G D))) ∧
      (∀ C : NonemptySet (T → α),
          relHoare (C : Set (T → α)) (transform (tenseComp G P C)) ∧
            relSmyth (transform (tenseComp P G C)) (C : Set (T → α))) := by
  constructor
  · intro hGa
    have hT2 : ∀ C : NonemptySet (T → α),
        relHoare (C : Set (T → α)) (transform (tenseComp G P C)) ∧
        relSmyth (transform (tenseComp P G C)) (C : Set (T → α)) := fun C ↦
      ⟨(hGa C (transform (P C))).mp (relSmyth_refl _),
       (hGa (transform (G C)) C).mpr (relHoare_refl _)⟩
    refine ⟨⟨fun C D hCD ↦ ?_, fun C D hCD ↦ ?_⟩, hT2⟩
    · rw [funRelSmyth_iff_relSmyth_transform, hGa]
      exact relHoare_trans hCD (hT2 D).1
    · rw [funRelHoare_iff_relHoare_transform, ← hGa]
      exact relSmyth_trans (hT2 C).2 hCD
  · rintro ⟨⟨hT1P, hT1G⟩, hT2⟩ C D
    refine ⟨fun hPCD ↦ ?_, fun hCGD ↦ ?_⟩
    · have h1 : relHoare (transform (tenseComp G P C) : Set (T → α))
          (transform (G D) : Set (T → α)) :=
        funRelHoare_iff_relHoare_transform.mp (hT1G _ _ hPCD)
      exact relHoare_trans (hT2 C).1 h1
    · have h1 : relSmyth (transform (P C) : Set (T → α))
          (transform (tenseComp P G D) : Set (T → α)) :=
        funRelSmyth_iff_relSmyth_transform.mp (hT1P _ _ hCGD)
      exact relSmyth_trans h1 (hT2 D).2

end GaloisConnection

section DynamicAndGalois

variable {α T : Type*} [PartialOrder α] [BoundedOrder α]

/-- Constant bottom proposition set $\{\bot\}$ in $\mathcal{P}_+(A^T)$. -/
def botPropSet : NonemptySet (T → α) :=
  NonemptySet.singleton (fun _ ↦ ⊥)

/-- Constant top proposition set $\{\top\}$ in $\mathcal{P}_+(A^T)$. -/
def topPropSet : NonemptySet (T → α) :=
  NonemptySet.singleton (fun _ ↦ ⊤)

/-- Constant bottom family $t \mapsto \{\bot\}$ in $(\mathcal{P}_+ A)^T$. -/
def botPropFun : T → NonemptySet α :=
  fun _ ↦ NonemptySet.singleton ⊥

/-- Constant top family $t \mapsto \{\top\}$ in $(\mathcal{P}_+ A)^T$. -/
def topPropFun : T → NonemptySet α :=
  fun _ ↦ NonemptySet.singleton ⊤

/-- Definition `\label{def:dymc}`: a pair `(P, G)` of mappings from $\mathcal{P}_+(A^T)$ to
$(\mathcal{P}_+ A)^T$ is a *dynamic pair* if it satisfies `(T0)`, `(T1)`, and `(T2)`. -/
def IsDynamicPair (P G : NonemptySet (T → α) → T → NonemptySet α) : Prop :=
  (G topPropSet = topPropFun ∧ P botPropSet = botPropFun) ∧
  ((∀ C D : NonemptySet (T → α),
      relHoare (C : Set (T → α)) (D : Set (T → α)) → funRelSmyth (P C) (P D)) ∧
   (∀ C D : NonemptySet (T → α),
      relSmyth (C : Set (T → α)) (D : Set (T → α)) → funRelHoare (G C) (G D))) ∧
  (∀ C : NonemptySet (T → α),
      relHoare (C : Set (T → α)) (transform (tenseComp G P C)) ∧
        relSmyth (transform (tenseComp P G C)) (C : Set (T → α)))

/-- Definition `\label{def:dymc2}`: a bounded poset with quadruple `(P, F, H, G)` is a
*dynamic poset* if `(P, G)` and `(F, H)` are dynamic pairs. -/
def IsDynamicPoset (P F H G : NonemptySet (T → α) → T → NonemptySet α) : Prop :=
  IsDynamicPair P G ∧ IsDynamicPair F H

/-- Remark `\label{remzero}` (first part): if `(P, G)` forms a Galois connection, then
$\bot \in P(\bot)(s)$ and $\top \in G(\top)(s)$ for all $s \in T$. -/
theorem IsTenseGaloisConnection.bot_mem_and_top_mem
    {P G : NonemptySet (T → α) → T → NonemptySet α}
    (hGa : IsTenseGaloisConnection P G) (s : T) :
    (⊥ : α) ∈ P botPropSet s ∧ (⊤ : α) ∈ G topPropSet s := by
  refine ⟨?_, ?_⟩
  · have h1 : relSmyth (transform (P (@botPropSet α T _ _)) : Set (T → α))
        ((@botPropSet α T _ _) : Set (T → α)) := by
      refine (hGa (@botPropSet α T _ _) (@botPropSet α T _ _)).mpr ?_
      intro x hx
      rw [botPropSet, NonemptySet.coe_singleton, mem_singleton_iff] at hx
      subst hx
      exact ⟨fun t ↦ (G (@botPropSet α T _ _) t).nonempty.choose,
        fun t ↦ (G (@botPropSet α T _ _) t).nonempty.choose_spec, fun _ ↦ bot_le⟩
    obtain ⟨p, hp, hp0⟩ := h1 (fun _ ↦ ⊥) rfl
    have hps : p s = ⊥ := le_antisymm (hp0 s) bot_le
    exact hps ▸ hp s
  · have h1 : relHoare ((@topPropSet α T _ _) : Set (T → α))
        (transform (G (@topPropSet α T _ _)) : Set (T → α)) := by
      refine (hGa (@topPropSet α T _ _) (@topPropSet α T _ _)).mp ?_
      intro x hx
      rw [topPropSet, NonemptySet.coe_singleton, mem_singleton_iff] at hx
      subst hx
      exact ⟨fun t ↦ (P (@topPropSet α T _ _) t).nonempty.choose,
        fun t ↦ (P (@topPropSet α T _ _) t).nonempty.choose_spec, fun _ ↦ le_top⟩
    obtain ⟨p, hp, hp1⟩ := h1 (fun _ ↦ ⊤) rfl
    have hps : p s = ⊤ := le_antisymm le_top (hp1 s)
    exact hps ▸ hp s

/-- Remark `\label{remzero}` (second part): if `(P, G)` forms a Galois connection and every
`P(0)(s)` and `G(1)(s)` is an antichain, then `(T0)` holds: $P(0) = 0$ and $G(1) = 1$. -/
theorem IsTenseGaloisConnection.t0_of_antichain
    {P G : NonemptySet (T → α) → T → NonemptySet α}
    (hGa : IsTenseGaloisConnection P G)
    (hPanti : ∀ s : T, IsAntichain (· ≤ ·) (P botPropSet s : Set α))
    (hGanti : ∀ s : T, IsAntichain (· ≤ ·) (G topPropSet s : Set α)) :
    G topPropSet = topPropFun ∧ P botPropSet = botPropFun := by
  refine ⟨funext fun s ↦ SetLike.coe_injective (Set.ext fun x ↦ ?_),
    funext fun s ↦ SetLike.coe_injective (Set.ext fun x ↦ ?_)⟩
  · have htop : (⊤ : α) ∈ G topPropSet s := (hGa.bot_mem_and_top_mem s).2
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ htop⟩
    by_contra hne
    exact hGanti s hx htop hne le_top
  · have hbot : (⊥ : α) ∈ P botPropSet s := (hGa.bot_mem_and_top_mem s).1
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hbot⟩
    by_contra hne
    exact hPanti s hbot hx (Ne.symm hne) bot_le

/-- Theorem `\label{tenseisdynamic}` (first part): the induced tense operators `(P, G)` form a
dynamic pair. -/
theorem induced_isDynamicPair (hA : IsMLUBComplete α) (F : TimeFrame T) :
    IsDynamicPair (tenseP hA F) (tenseG hA F) := by
  have hT1P : ∀ C D : NonemptySet (T → α),
      relHoare (C : Set (T → α)) (D : Set (T → α)) →
      funRelSmyth (tenseP hA F C) (tenseP hA F D) := fun _ _ hCD ↦
    (tenseP_mono_relHoare hA F (Or.inr hCD)).1
  have hT1G : ∀ C D : NonemptySet (T → α),
      relSmyth (C : Set (T → α)) (D : Set (T → α)) →
      funRelHoare (tenseG hA F C) (tenseG hA F D) := fun _ _ hCD ↦
    (tenseG_mono_relSmyth hA F (Or.inr hCD)).1
  have hT2 : ∀ B : NonemptySet (T → α),
      relHoare (B : Set (T → α)) (transform (tenseComp (tenseG hA F) (tenseP hA F) B)) ∧
      relSmyth (transform (tenseComp (tenseP hA F) (tenseG hA F) B))
        (B : Set (T → α)) := by
    intro B
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · have hex : ∀ s : T, ∃ z ∈ tenseComp (tenseG hA F) (tenseP hA F) B s, p s ≤ z := by
        intro s
        by_cases hexv : ∃ v, F.rel s v
        · obtain ⟨v, hsv⟩ := hexv
          obtain ⟨y, hy⟩ := (tenseP hA F B v).nonempty
          have hps_lb : p s ∈ lowerBounds (⋃ v ∈ {v : T | F.rel s v},
              (tenseP hA F B v : Set α)) := by
            intro w hw
            obtain ⟨u, hw⟩ := Set.mem_iUnion.mp hw
            obtain ⟨hsu, hwu⟩ := Set.mem_iUnion.mp hw
            exact hwu.1 ⟨p, hp, s, hsu, rfl⟩
          obtain ⟨z, hz, hpz⟩ := hA.2 _
            ⟨y, Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨hsv, hy⟩⟩⟩ (p s) hps_lb
          refine ⟨z, ?_, hpz⟩
          rw [tenseComp_apply, tenseG_transform_apply]
          exact hz
        · refine ⟨⊤, ?_, le_top⟩
          rw [tenseComp_apply, tenseG_transform_apply]
          refine ⟨fun a ha ↦ False.elim ?_, fun _ _ _ ↦ le_top⟩
          obtain ⟨v, hv⟩ := Set.mem_iUnion.mp ha
          exact hexv ⟨v, (Set.mem_iUnion.mp hv).1⟩
      choose q hq hpq using hex
      exact ⟨q, hq, hpq⟩
    · have hex : ∀ s : T, ∃ z ∈ tenseComp (tenseP hA F) (tenseG hA F) B s, z ≤ p s := by
        intro s
        by_cases hexv : ∃ v, F.rel v s
        · obtain ⟨v, hvs⟩ := hexv
          obtain ⟨y, hy⟩ := (tenseG hA F B v).nonempty
          have hps_ub : p s ∈ upperBounds (⋃ v ∈ {v : T | F.rel v s},
              (tenseG hA F B v : Set α)) := by
            intro w hw
            obtain ⟨u, hw⟩ := Set.mem_iUnion.mp hw
            obtain ⟨hus, hwu⟩ := Set.mem_iUnion.mp hw
            exact hwu.1 ⟨p, hp, s, hus, rfl⟩
          obtain ⟨z, hz, hzp⟩ := hA.1 _
            ⟨y, Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨hvs, hy⟩⟩⟩ (p s) hps_ub
          refine ⟨z, ?_, hzp⟩
          rw [tenseComp_apply, tenseP_transform_apply]
          exact hz
        · refine ⟨⊥, ?_, bot_le⟩
          rw [tenseComp_apply, tenseP_transform_apply]
          refine ⟨fun a ha ↦ False.elim ?_, fun _ _ _ ↦ bot_le⟩
          obtain ⟨v, hv⟩ := Set.mem_iUnion.mp ha
          exact hexv ⟨v, (Set.mem_iUnion.mp hv).1⟩
      choose q hq hqp using hex
      exact ⟨q, hq, hqp⟩
  have hGa : IsTenseGaloisConnection (tenseP hA F) (tenseG hA F) :=
    (isTenseGaloisConnection_iff (tenseP hA F) (tenseG hA F)).mpr ⟨⟨hT1P, hT1G⟩, hT2⟩
  have hT0 := hGa.t0_of_antichain (isAntichain_tenseP hA F botPropSet)
    (isAntichain_tenseG hA F topPropSet)
  exact ⟨hT0, ⟨hT1P, hT1G⟩, hT2⟩

/-- Theorem `\label{tenseisdynamic}` (full): the induced tense operators `(P, F, H, G)` make a
bounded MLUB-complete poset into a dynamic poset. -/
theorem induced_isDynamicPoset (hA : IsMLUBComplete α) (F : TimeFrame T) :
    IsDynamicPoset (tenseP hA F) (tenseF hA F) (tenseH hA F) (tenseG hA F) :=
  ⟨induced_isDynamicPair hA F, induced_isDynamicPair hA F.dual⟩

end DynamicAndGalois

end Papers.arxiv_2406_20034
