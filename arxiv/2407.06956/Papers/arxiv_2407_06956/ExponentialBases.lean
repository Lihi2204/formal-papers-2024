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

public import Papers.arxiv_2407_06956.StepFunctions
public import Papers.arxiv_2407_06956.IdealPresentations
public import Papers.arxiv_2407_06956.ContinuousBilimits
public import Papers.arxiv_2407_06956.ScottDInfty

/-!
# Exponentials with Small Bases and Algebraicity of Scott's `D_∞` (Section 9.2.3)

Formalization of Section 9.2.3 (`Exponentials with small bases`, lines 4420–4572) of
Tom de Jong and Martín Hötzel Escardó, *Continuous and algebraic domains in univalent foundations*
(`submission.tex`, `arXiv:2407.06956`), including closure of small
bases under finite joins via directification, `v`-sup-completeness of the reflexive round ideal
completion, specified small bases on exponentials via algebraic retracts, and the culminating
theorem that Scott's `D_∞` model of the untyped `λ`-calculus has a specified small compact basis
and is algebraic.

## Main declarations

- **Finite-join closure of small bases** (Sec. 9.2.3, ll. 4427–4451):
  `FiniteJoinClosedBasis`, `IsClosedUnderFiniteJoins`, `SmallBasis.directificationSmallBasis`,
  `SmallBasis.directificationJoinClosed`, `close_basis_under_finite_joins`
  (`\label{close-basis-under-finite-joins}`).
- **Sup-completeness of the ideal completion** (Sec. 9.2.3, ll. 4453–4507):
  `FiniteJoins.toSupComplete`, `FiniteJoinClosedBasis.ideal_mem_bot`,
  `FiniteJoinClosedBasis.ideal_mem_join`, `FiniteJoinClosedBasis.idlBot`,
  `FiniteJoinClosedBasis.idlJoin`, `FiniteJoinClosedBasis.idlFiniteJoins`,
  `FiniteJoinClosedBasis.idlSupComplete`, `idlDCPO_isSupComplete_of_joinClosed`
  (`\label{sup-complete-ideal-completion}`).
- **Exponentials with small bases via retracts** (Sec. 9.2.3, ll. 4509–4540):
  `ContinuousRetract.exp`, `dcpoExp_smallBasis`, `dcpoExp_hasSmallBasis`
  (`\label{exponentials-with-small-bases-via-retract}`).
- **Small compact basis and algebraicity of Scott's `D_∞`** (Sec. 9.2.3, ll. 4553–4571):
  `scottDInftyStage_zero_iso_omega`, `scottDInftyStage_supComplete`,
  `scottDInftyStage_smallCompactBasis`, `scottDInfty_smallCompactBasis`,
  `scottDInfty_hasSmallCompactBasis`, `scottDInfty_smallBasis`, `scottDInfty_hasSmallBasis`,
  `scottDInfty_algebraicityData`, `scottDInfty_isAlgebraic`, `scottDInfty_isContinuous`.
- **Concrete intended-domain benchmarks**:
  `dyadicsExpPowersetNat_benchmark`, `scottDInfty_algebraic_benchmark`.

## Source correspondence

- Section 9.2.3 (`Exponentials with small bases`, ll. 4420–4572):
  - Closure under finite joins (ll. 4427–4432) -> `FiniteJoinClosedBasis`,
    `IsClosedUnderFiniteJoins`.
  - `\label{close-basis-under-finite-joins}` (ll. 4434–4451) ->
    `SmallBasis.directificationSmallBasis`, `SmallBasis.directificationJoinClosed`,
    `close_basis_under_finite_joins`.
  - `\label{sup-complete-ideal-completion}` (ll. 4453–4507) -> `FiniteJoins.toSupComplete`,
    `FiniteJoinClosedBasis.idlFiniteJoins`, `FiniteJoinClosedBasis.idlSupComplete`,
    `idlDCPO_isSupComplete_of_joinClosed`.
  - `\label{exponentials-with-small-bases-via-retract}` (ll. 4509–4540) ->
    `ContinuousRetract.exp`, `dcpoExp_smallBasis`, `dcpoExp_hasSmallBasis`.
  - Theorem (Scott's `D_∞` has a small compact basis and is algebraic, ll. 4553–4571) ->
    `scottDInftyStage_supComplete`, `scottDInftyStage_smallCompactBasis`,
    `scottDInfty_smallCompactBasis`, `scottDInfty_hasSmallCompactBasis`, `scottDInfty_isAlgebraic`.
-/

namespace Papers.arxiv_2407_06956

@[expose] public section

universe v u t u' t' u₁ t₁ u₂ t₂

/-! ### Finite-join closure of small bases (Sec. 9.2.3, ll. 4427–4451) -/

/-- Structure equipping a small basis `β : B → D` for a `v`-sup-complete dcpo `D` with closure
under finite joins (Sec. 9.2.3, ll. 4427–4432): an index `botIdx : B` with `β(botIdx) = ⊥` and a
binary operation `joinIdx : B → B → B` with `β(joinIdx b c) = β(b) ∨ β(c)`. -/
structure FiniteJoinClosedBasis {D : DCPO.{v, u, t}} (hD : SupComplete.{v, u, t} D.toPoset)
    (β : SmallBasis D) : Type (max v u) where
  /-- Index `b_⊥ : B` representing the least element. -/
  botIdx : β.idx
  /-- Equality `β(b_⊥) = ⊥`. -/
  botEq' : PLift (β.toFun botIdx = hD.bot)
  /-- Index-level binary join `∨_B : B → B → B`. -/
  joinIdx : β.idx → β.idx → β.idx
  /-- Equality `β(b ∨_B c) = β(b) ∨ β(c)` for all `b, c : B`. -/
  joinEq' : ∀ b c : β.idx,
    PLift (β.toFun (joinIdx b c) = hD.toFiniteJoins.join (β.toFun b) (β.toFun c))

/-- `Prop`-valued predicate asserting that `β` is closed under finite joins. -/
def IsClosedUnderFiniteJoins {D : DCPO.{v, u, t}} (hD : SupComplete.{v, u, t} D.toPoset)
    (β : SmallBasis D) : Prop :=
  Nonempty (FiniteJoinClosedBasis hD β)

theorem isClosedUnderFiniteJoins_iff {D : DCPO.{v, u, t}} (hD : SupComplete.{v, u, t} D.toPoset)
    (β : SmallBasis D) :
    IsClosedUnderFiniteJoins hD β ↔ Nonempty (FiniteJoinClosedBasis hD β) := Iff.rfl

theorem FiniteJoinClosedBasis.bot_eq {D : DCPO.{v, u, t}} {hD : SupComplete.{v, u, t} D.toPoset}
    {β : SmallBasis D} (W : FiniteJoinClosedBasis hD β) :
    β.toFun W.botIdx = hD.bot := W.botEq'.down

theorem FiniteJoinClosedBasis.join_eq {D : DCPO.{v, u, t}} {hD : SupComplete.{v, u, t} D.toPoset}
    {β : SmallBasis D} (W : FiniteJoinClosedBasis hD β) (b c : β.idx) :
    β.toFun (W.joinIdx b c) = hD.toFiniteJoins.join (β.toFun b) (β.toFun c) :=
  (W.joinEq' b c).down

theorem FiniteJoinClosedBasis.isBinaryJoin {D : DCPO.{v, u, t}}
    {hD : SupComplete.{v, u, t} D.toPoset} {β : SmallBasis D}
    (W : FiniteJoinClosedBasis hD β) (b c : β.idx) :
    IsBinaryJoin D.toPoset (β.toFun b) (β.toFun c) (β.toFun (W.joinIdx b c)) := by
  rw [W.join_eq b c]
  exact hD.toFiniteJoins.isBinaryJoin (β.toFun b) (β.toFun c)

theorem FiniteJoinClosedBasis.bot_le {D : DCPO.{v, u, t}} {hD : SupComplete.{v, u, t} D.toPoset}
    {β : SmallBasis D} (W : FiniteJoinClosedBasis hD β) (x : D.carrier) :
    D.Le (β.toFun W.botIdx) x := by
  rw [W.bot_eq]
  exact hD.bot_le x

theorem FiniteJoinClosedBasis.le_join_left {D : DCPO.{v, u, t}}
    {hD : SupComplete.{v, u, t} D.toPoset} {β : SmallBasis D}
    (W : FiniteJoinClosedBasis hD β) (b c : β.idx) :
    D.Le (β.toFun b) (β.toFun (W.joinIdx b c)) :=
  (W.isBinaryJoin b c).1

theorem FiniteJoinClosedBasis.le_join_right {D : DCPO.{v, u, t}}
    {hD : SupComplete.{v, u, t} D.toPoset} {β : SmallBasis D}
    (W : FiniteJoinClosedBasis hD β) (b c : β.idx) :
    D.Le (β.toFun c) (β.toFun (W.joinIdx b c)) :=
  (W.isBinaryJoin b c).2.1

theorem FiniteJoinClosedBasis.join_le {D : DCPO.{v, u, t}} {hD : SupComplete.{v, u, t} D.toPoset}
    {β : SmallBasis D} (W : FiniteJoinClosedBasis hD β) {b c : β.idx} {x : D.carrier}
    (hb : D.Le (β.toFun b) x) (hc : D.Le (β.toFun c) x) :
    D.Le (β.toFun (W.joinIdx b c)) x :=
  (W.isBinaryJoin b c).2.2 x hb hc

/-- Lemma `\label{close-basis-under-finite-joins}` (Sec. 9.2.3, ll. 4434–4451), part 1:
if `D` is a `v`-sup-complete dcpo with a small basis `β`, then the directification
`directification hD.toFiniteJoins β.toFun : List β.idx → D` is also a small basis for `D`. -/
noncomputable def SmallBasis.directificationSmallBasis {D : DCPO.{v, u, t}}
    (β : SmallBasis D) (hD : SupComplete.{v, u, t} D.toPoset) : SmallBasis D :=
  let J := hD.toFiniteJoins
  let barBeta : List β.idx → D.carrier := directification J β.toFun
  let hwb := β.toWayBelowSmall
  have hsub : ∀ x : D.carrier,
      IsDirected D.toPoset (fun p : (Σ l : List β.idx, PLift (WayBelow D (barBeta l) x)) ↦
        barBeta p.1) ∧
      IsSupremum D.toPoset (fun p : (Σ l : List β.idx, PLift (WayBelow D (barBeta l) x)) ↦
        barBeta p.1) x := fun x ↦ by
    let σ : β.ddset x → Σ l : List β.idx, PLift (WayBelow D (barBeta l) x) :=
      fun ⟨b, ⟨hbw⟩⟩ ↦
        ⟨[b], PLift.up (by
          have hsing : barBeta [b] = β.toFun b := directification_singleton J β.toFun b
          rwa [hsing])⟩
    have hfam : (fun p : β.ddset x ↦ barBeta (σ p).1) = β.ddsetFam x :=
      funext fun ⟨b, _⟩ ↦ directification_singleton J β.toFun b
    exact subbasis_lemma x barBeta σ
      (hfam.symm ▸ β.isDirected x) (hfam.symm ▸ β.isSup x)
  { idx := List β.idx
    toFun := barBeta
    directed' := fun x ↦ PLift.up (hsub x).1
    isSup' := fun x ↦ PLift.up (hsub x).2
    wayBelowSmall := fun x l ↦ hwb (barBeta l) x }

@[simp] theorem SmallBasis.directificationSmallBasis_idx {D : DCPO.{v, u, t}}
    (β : SmallBasis D) (hD : SupComplete.{v, u, t} D.toPoset) :
    (β.directificationSmallBasis hD).idx = List β.idx := rfl

@[simp] theorem SmallBasis.directificationSmallBasis_toFun {D : DCPO.{v, u, t}}
    (β : SmallBasis D) (hD : SupComplete.{v, u, t} D.toPoset) :
    (β.directificationSmallBasis hD).toFun = directification hD.toFiniteJoins β.toFun := rfl

/-- Lemma `\label{close-basis-under-finite-joins}` (Sec. 9.2.3, ll. 4436–4437), part 2:
the directified small basis `β.directificationSmallBasis hD` is closed under finite joins via `[]`
and list concatenation `++`. -/
noncomputable def SmallBasis.directificationJoinClosed {D : DCPO.{v, u, t}}
    (β : SmallBasis D) (hD : SupComplete.{v, u, t} D.toPoset) :
    FiniteJoinClosedBasis hD (β.directificationSmallBasis hD) where
  botIdx := []
  botEq' := PLift.up rfl
  joinIdx := List.append
  joinEq' l₁ l₂ := PLift.up (directification_append hD.toFiniteJoins β.toFun l₁ l₂)

/-- Combined statement of Lemma `\label{close-basis-under-finite-joins}` (ll. 4434–4451). -/
theorem close_basis_under_finite_joins {D : DCPO.{v, u, t}}
    (hD : SupComplete.{v, u, t} D.toPoset) (β : SmallBasis D) :
    IsClosedUnderFiniteJoins hD (β.directificationSmallBasis hD) :=
  ⟨β.directificationJoinClosed hD⟩

/-! ### Sup-completeness of the ideal completion (Sec. 9.2.3, ll. 4453–4507) -/

/-- Any `v`-dcpo equipped with finite joins is `v`-sup-complete by taking the directed supremum of
the directification of any `Type v`-indexed family (Sec. 9.2.3, ll. 4459–4461). -/
def FiniteJoins.toSupComplete {D : DCPO.{v, u, t}} (J : FiniteJoins D.toPoset) :
    SupComplete.{v, u, t} D.toPoset where
  allSup _ α := D.sup (directification J α) (directification_isDirected J α)
  isSupAllSup _ α := PLift.up
    ((directification_isSupremum_iff J α _).mp
      (D.isSup_sup (directification J α) (directification_isDirected J α)))

/-- Every ideal `I` of `β.leAbstractBasis` contains `W.botIdx` (Sec. 9.2.3, l. 4478). -/
theorem FiniteJoinClosedBasis.ideal_mem_bot {D : DCPO.{v, u, t}}
    {hD : SupComplete.{v, u, t} D.toPoset} {β : SmallBasis D}
    (W : FiniteJoinClosedBasis hD β) (I : RoundIdeal β.leAbstractBasis) :
    I.mem W.botIdx := by
  rcases I.inhabited with ⟨c, hc⟩
  exact I.lower hc ((β.leAbstractBasis_lt W.botIdx c).mpr (W.bot_le (β.toFun c)))

/-- Every ideal `I` of `β.leAbstractBasis` is closed under `W.joinIdx` (Sec. 9.2.3, l. 4476). -/
theorem FiniteJoinClosedBasis.ideal_mem_join {D : DCPO.{v, u, t}}
    {hD : SupComplete.{v, u, t} D.toPoset} {β : SmallBasis D}
    (W : FiniteJoinClosedBasis hD β) (I : RoundIdeal β.leAbstractBasis)
    {c₁ c₂ : β.idx} (h₁ : I.mem c₁) (h₂ : I.mem c₂) :
    I.mem (W.joinIdx c₁ c₂) := by
  rcases I.semidirected h₁ h₂ with ⟨e, he, hle₁, hle₂⟩
  exact I.lower he ((β.leAbstractBasis_lt (W.joinIdx c₁ c₂) e).mpr
    (W.join_le ((β.leAbstractBasis_lt c₁ e).mp hle₁) ((β.leAbstractBasis_lt c₂ e).mp hle₂)))

/-- Least ideal `{b ∈ B | β(b) ≤ β(b_⊥)}` in `idlDCPO β.leAbstractBasis` (Sec. 9.2.3, l. 4465). -/
def FiniteJoinClosedBasis.idlBot {D : DCPO.{v, u, t}}
    {hD : SupComplete.{v, u, t} D.toPoset} {β : SmallBasis D}
    (W : FiniteJoinClosedBasis hD β) : RoundIdeal β.leAbstractBasis :=
  principalIdeal β.leAbstractBasis W.botIdx

/-- `W.idlBot` is below every round ideal `I` of `β.leAbstractBasis`. -/
theorem FiniteJoinClosedBasis.idlBot_le {D : DCPO.{v, u, t}}
    {hD : SupComplete.{v, u, t} D.toPoset} {β : SmallBasis D}
    (W : FiniteJoinClosedBasis hD β) (I : RoundIdeal β.leAbstractBasis) :
    (idlDCPO β.leAbstractBasis).Le W.idlBot I :=
  (principalIdeal_le_iff_mem_of_refl (B := β.leAbstractBasis)
    (β.leAbstractBasis_refl W.botIdx) I).mp (W.ideal_mem_bot I)

/-- Binary join `K := {b ∈ B | ∃ c ∈ I, ∃ d ∈ J, β(b) ≤ β(c ∨_B d)}` of two ideals in
`idlDCPO β.leAbstractBasis` (Sec. 9.2.3, ll. 4470–4491). -/
def FiniteJoinClosedBasis.idlJoin {D : DCPO.{v, u, t}}
    {hD : SupComplete.{v, u, t} D.toPoset} {β : SmallBasis D}
    (W : FiniteJoinClosedBasis hD β) (I J : RoundIdeal β.leAbstractBasis) :
    RoundIdeal β.leAbstractBasis :=
  let sub : Powerset.{v, v} β.leAbstractBasis.B := fun b ↦
    Omega.ofProp.{v} (∃ c : β.idx, I.mem c ∧ ∃ d : β.idx, J.mem d ∧
      D.Le (β.toFun b) (β.toFun (W.joinIdx c d)))
  RoundIdeal.ofSubset sub (by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact ⟨W.botIdx, (Omega.holds_ofProp _).mpr
        ⟨W.botIdx, W.ideal_mem_bot I, W.botIdx, W.ideal_mem_bot J,
          W.le_join_left W.botIdx W.botIdx⟩⟩
    · intro b₁ b₂ hb₁ hb₂
      rcases (Omega.holds_ofProp _).mp hb₁ with ⟨c₁, hc₁, d₁, hd₁, hle₁⟩
      rcases (Omega.holds_ofProp _).mp hb₂ with ⟨c₂, hc₂, d₂, hd₂, hle₂⟩
      let c := W.joinIdx c₁ c₂
      let d := W.joinIdx d₁ d₂
      have hc : I.mem c := W.ideal_mem_join I hc₁ hc₂
      have hd : J.mem d := W.ideal_mem_join J hd₁ hd₂
      have hcd₁ : D.Le (β.toFun (W.joinIdx c₁ d₁)) (β.toFun (W.joinIdx c d)) :=
        W.join_le
          (D.le_trans (W.le_join_left c₁ c₂) (W.le_join_left c d))
          (D.le_trans (W.le_join_left d₁ d₂) (W.le_join_right c d))
      have hcd₂ : D.Le (β.toFun (W.joinIdx c₂ d₂)) (β.toFun (W.joinIdx c d)) :=
        W.join_le
          (D.le_trans (W.le_join_right c₁ c₂) (W.le_join_left c d))
          (D.le_trans (W.le_join_right d₁ d₂) (W.le_join_right c d))
      exact ⟨W.joinIdx b₁ b₂,
        (Omega.holds_ofProp _).mpr ⟨c, hc, d, hd,
          W.join_le (D.le_trans hle₁ hcd₁) (D.le_trans hle₂ hcd₂)⟩,
        (β.leAbstractBasis_lt b₁ (W.joinIdx b₁ b₂)).mpr (W.le_join_left b₁ b₂),
        (β.leAbstractBasis_lt b₂ (W.joinIdx b₁ b₂)).mpr (W.le_join_right b₁ b₂)⟩
    · intro a b hb hab
      rcases (Omega.holds_ofProp _).mp hb with ⟨c, hc, d, hd, hle⟩
      exact (Omega.holds_ofProp _).mpr
        ⟨c, hc, d, hd, D.le_trans ((β.leAbstractBasis_lt a b).mp hab) hle⟩)

/-- Least-upper-bound proof that `W.idlJoin I J` is the binary join of `I` and `J`
(Sec. 9.2.3, ll. 4493–4506). -/
theorem FiniteJoinClosedBasis.idlJoin_isBinaryJoin {D : DCPO.{v, u, t}}
    {hD : SupComplete.{v, u, t} D.toPoset} {β : SmallBasis D}
    (W : FiniteJoinClosedBasis hD β) (I J : RoundIdeal β.leAbstractBasis) :
    IsBinaryJoin (idlDCPO β.leAbstractBasis).toPoset I J (W.idlJoin I J) := by
  refine ⟨?_, ?_, fun L hIL hJL ↦ ?_⟩
  · refine (idlDCPO_le_iff I (W.idlJoin I J)).mpr fun c hc ↦ ?_
    exact (Omega.holds_ofProp _).mpr
      ⟨c, (RoundIdeal.mem_def I c).mpr hc, W.botIdx, W.ideal_mem_bot J, W.le_join_left c W.botIdx⟩
  · refine (idlDCPO_le_iff J (W.idlJoin I J)).mpr fun d hd ↦ ?_
    exact (Omega.holds_ofProp _).mpr
      ⟨W.botIdx, W.ideal_mem_bot I, d, (RoundIdeal.mem_def J d).mpr hd, W.le_join_right W.botIdx d⟩
  · refine (idlDCPO_le_iff (W.idlJoin I J) L).mpr fun b hb ↦ ?_
    rcases (Omega.holds_ofProp _).mp hb with ⟨c, hc, d, hd, hle⟩
    have hcL : L.mem c := (RoundIdeal.mem_def L c).mpr
      ((idlDCPO_le_iff I L).mp hIL c ((RoundIdeal.mem_def I c).mp hc))
    have hdL : L.mem d := (RoundIdeal.mem_def L d).mpr
      ((idlDCPO_le_iff J L).mp hJL d ((RoundIdeal.mem_def J d).mp hd))
    have hcdL : L.mem (W.joinIdx c d) := W.ideal_mem_join L hcL hdL
    exact (RoundIdeal.mem_def L b).mp
      (L.lower hcdL ((β.leAbstractBasis_lt b (W.joinIdx c d)).mpr hle))

/-- Finite joins on `idlDCPO β.leAbstractBasis` from `FiniteJoinClosedBasis`. -/
def FiniteJoinClosedBasis.idlFiniteJoins {D : DCPO.{v, u, t}}
    {hD : SupComplete.{v, u, t} D.toPoset} {β : SmallBasis D}
    (W : FiniteJoinClosedBasis hD β) : FiniteJoins (idlDCPO β.leAbstractBasis).toPoset where
  bot := W.idlBot
  botLe' I := PLift.up (W.idlBot_le I)
  join := W.idlJoin
  isBinaryJoin' I J := PLift.up (W.idlJoin_isBinaryJoin I J)

/-- Lemma `\label{sup-complete-ideal-completion}` (Sec. 9.2.3, ll. 4453–4507):
if `D` is a `v`-sup-complete dcpo with a small basis `β` closed under finite joins, then
`idlDCPO β.leAbstractBasis` is `v`-sup-complete. -/
def FiniteJoinClosedBasis.idlSupComplete {D : DCPO.{v, u, t}}
    {hD : SupComplete.{v, u, t} D.toPoset} {β : SmallBasis D}
    (W : FiniteJoinClosedBasis hD β) :
    SupComplete.{v, v + 1, v} (idlDCPO β.leAbstractBasis).toPoset :=
  W.idlFiniteJoins.toSupComplete

/-- `Prop`-valued version of Lemma `\label{sup-complete-ideal-completion}`. -/
theorem idlDCPO_isSupComplete_of_joinClosed {D : DCPO.{v, u, t}}
    (hD : SupComplete.{v, u, t} D.toPoset) (β : SmallBasis D)
    (hclosed : IsClosedUnderFiniteJoins hD β) :
    IsSupComplete.{v, v + 1, v} (idlDCPO β.leAbstractBasis).toPoset :=
  let ⟨W⟩ := hclosed
  W.idlSupComplete.isSupComplete

/-! ### Exponentials with small bases via algebraic retracts (Sec. 9.2.3, ll. 4509–4540) -/

/-- Functorial action of `dcpoExp` on Scott continuous retracts (`s(f) := s_E ∘ f ∘ r_D`,
`r(g) := r_E ∘ g ∘ s_D`; Sec. 9.2.3, ll. 4528–4530). -/
def ContinuousRetract.exp {D₁ : DCPO.{v, u, t}} {E₁ : DCPO.{v, u₁, t₁}}
    {D₂ : DCPO.{v, u', t'}} {E₂ : DCPO.{v, u₂, t₂}}
    (R₁ : ContinuousRetract D₁ E₁) (R₂ : ContinuousRetract D₂ E₂) :
    ContinuousRetract (dcpoExp D₁ D₂) (dcpoExp E₁ E₂) where
  sectionHom :=
    { toFun := fun f ↦ R₂.sectionHom.comp (f.comp R₁.retractionHom)
      continuous' := PLift.up (fun α hdir ↦ by
        refine dcpoExp_isSup_of_coord
          (fun i ↦ R₂.sectionHom.comp ((α i).comp R₁.retractionHom))
          (R₂.sectionHom.comp (((dcpoExp D₁ D₂).sup α hdir).comp R₁.retractionHom)) fun y ↦ ?_
        have hsup := dcpoExp_sup_apply (D := D₁) (E := D₂) α hdir (R₁.retractionHom.toFun y)
        have hsc := R₂.sectionHom.continuous _
          (dcpoExp_coord_isDirected (D := D₁) (E := D₂) α hdir (R₁.retractionHom.toFun y))
        rw [← hsup] at hsc
        exact hsc) }
  retractionHom :=
    { toFun := fun g ↦ R₂.retractionHom.comp (g.comp R₁.sectionHom)
      continuous' := PLift.up (fun β hdir ↦ by
        refine dcpoExp_isSup_of_coord
          (fun i ↦ R₂.retractionHom.comp ((β i).comp R₁.sectionHom))
          (R₂.retractionHom.comp (((dcpoExp E₁ E₂).sup β hdir).comp R₁.sectionHom)) fun x ↦ ?_
        have hsup := dcpoExp_sup_apply (D := E₁) (E := E₂) β hdir (R₁.sectionHom.toFun x)
        have hsc := R₂.retractionHom.continuous _
          (dcpoExp_coord_isDirected (D := E₁) (E := E₂) β hdir (R₁.sectionHom.toFun x))
        rw [← hsup] at hsc
        exact hsc) }
  retractSpec f := PLift.up (ScottContinuousHom.ext fun x ↦ by
    change R₂.retractionHom.toFun (R₂.sectionHom.toFun
        (f.toFun (R₁.retractionHom.toFun (R₁.sectionHom.toFun x)))) =
      f.toFun x
    rw [R₁.retract x, R₂.retract])

/-- Theorem `\label{exponentials-with-small-bases-via-retract}` (Sec. 9.2.3, ll. 4509–4540):
the exponential `dcpoExp D E` has a specified `SmallBasis` whenever `D` and `E` have specified
small bases and `E` is `v`-sup-complete. -/
noncomputable def dcpoExp_smallBasis {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (β_D : SmallBasis D) (β_E : SmallBasis E) (hE : SupComplete.{v, u', t'} E.toPoset) :
    SmallBasis (dcpoExp D E) :=
  let β_E' := β_E.directificationSmallBasis hE
  let W_E := β_E.directificationJoinClosed hE
  let R_D := β_D.idlLeRetract
  let R_E := β_E'.idlLeRetract
  let κ_D_bar := idlDCPO_smallCompactBasis_of_refl β_D.leAbstractBasis_refl
  let κ_E_bar := idlDCPO_smallCompactBasis_of_refl β_E'.leAbstractBasis_refl
  let κ_exp_bar := dcpoExp_smallCompactBasis κ_D_bar κ_E_bar W_E.idlSupComplete
  SmallBasis.ofRetract (R_D.exp R_E) κ_exp_bar.toSmallBasis

/-- Unspecified (`Prop`-valued) form of Theorem
`\label{exponentials-with-small-bases-via-retract}`: if `D` and `E` have unspecified small bases
and `E` is `v`-sup-complete, then `dcpoExp D E` has an unspecified small basis (and is continuous).
-/
theorem dcpoExp_hasSmallBasis {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (hD : HasSmallBasis D) (hE : HasSmallBasis E) (hSup : IsSupComplete.{v, u', t'} E.toPoset) :
    HasSmallBasis (dcpoExp D E) := by
  rcases (hasSmallBasis_iff_nonempty D).mp hD with ⟨β_D⟩
  rcases (hasSmallBasis_iff_nonempty E).mp hE with ⟨β_E⟩
  exact (dcpoExp_smallBasis β_D β_E (SupComplete.ofIsSupComplete hSup)).hasSmallBasis

/-! ### Scott's `D_∞` has a small compact basis and is algebraic (Sec. 9.2.3, ll. 4553–4571) -/

/-- Transitive composition of `v`-dcpo isomorphisms. -/
def DCPOIso.trans {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}} {F : DCPO.{v, u₁, t₁}}
    (φ : DCPOIso D E) (ψ : DCPOIso E F) : DCPOIso D F where
  toHom := ψ.toHom.comp φ.toHom
  invHom := φ.invHom.comp ψ.invHom
  leftInv x := PLift.up (by
    change φ.invHom.toFun (ψ.invHom.toFun (ψ.toHom.toFun (φ.toHom.toFun x))) = x
    rw [(ψ.leftInv (φ.toHom.toFun x)).down, (φ.leftInv x).down])
  rightInv z := PLift.up (by
    change ψ.toHom.toFun (φ.toHom.toFun (φ.invHom.toFun (ψ.invHom.toFun z))) = z
    rw [(φ.rightInv (ψ.invHom.toFun z)).down, (ψ.rightInv z).down])

/-- Isomorphism `D_0 ≅ Ω_{U_0}` (Sec. 9.2.3, l. 4561). -/
noncomputable def scottDInftyStage_zero_iso_omega :
    DCPOIso (scottDInftyStage 0).toDCPO omegaDCPO.{0}.toDCPO :=
  scottDInftyStage_zero_iso_lifting.trans liftingOne_iso_omega.{0}

/-- Every finite stage `D_n` of Scott's `D_∞` is `U_0`-sup-complete (Sec. 9.2.3, ll. 4559–4564). -/
noncomputable def scottDInftyStage_supComplete :
    ∀ n : Nat, SupComplete.{0, 1, 1} (scottDInftyStage n).toDCPO.toPoset
  | 0 => SupComplete.ofIso scottDInftyStage_zero_iso_omega omegaDCPO_supComplete.{0}
  | n + 1 => dcpoExp_supComplete (scottDInftyStage n).toDCPO (scottDInftyStage_supComplete n)

/-- Every finite stage `D_n` of Scott's `D_∞` has a specified `SmallCompactBasis`
(Sec. 9.2.3, ll. 4558–4567). -/
noncomputable def scottDInftyStage_smallCompactBasis :
    ∀ n : Nat, SmallCompactBasis (scottDInftyStage n).toDCPO
  | 0 => (liftingDCPO_smallCompactBasis.{0} OneU.{0}).ofIso scottDInftyStage_zero_iso_lifting
  | n + 1 =>
      dcpoExp_smallCompactBasis
        (scottDInftyStage_smallCompactBasis n)
        (scottDInftyStage_smallCompactBasis n)
        (scottDInftyStage_supComplete n)

/-- Theorem (Sec. 9.2.3, ll. 4553–4571): Scott's `D_∞` has a specified `SmallCompactBasis`. -/
noncomputable def scottDInfty_smallCompactBasis : SmallCompactBasis scottDInfty.toDCPO :=
  bilimitDCPO_smallCompactBasis scottDInftyDiagram scottDInftyStage_smallCompactBasis

/-- Theorem (Sec. 9.2.3, ll. 4553–4556): Scott's `D_∞` has an unspecified small compact basis. -/
theorem scottDInfty_hasSmallCompactBasis : HasSmallCompactBasis scottDInfty.toDCPO :=
  scottDInfty_smallCompactBasis.hasSmallCompactBasis

/-- Specified `SmallBasis` on Scott's `D_∞`. -/
noncomputable def scottDInfty_smallBasis : SmallBasis scottDInfty.toDCPO :=
  scottDInfty_smallCompactBasis.toSmallBasis

/-- Scott's `D_∞` has an unspecified small basis. -/
theorem scottDInfty_hasSmallBasis : HasSmallBasis scottDInfty.toDCPO :=
  scottDInfty_smallBasis.hasSmallBasis

/-- Explicit `AlgebraicityData` on Scott's `D_∞`. -/
noncomputable def scottDInfty_algebraicityData : AlgebraicityData scottDInfty.toDCPO :=
  scottDInfty_smallCompactBasis.toAlgebraicityData

/-- Theorem (Sec. 9.2.3, ll. 4553–4556): Scott's `D_∞` is algebraic. -/
theorem scottDInfty_isAlgebraic : IsAlgebraic scottDInfty.toDCPO :=
  scottDInfty_hasSmallCompactBasis.isAlgebraic

/-- Scott's `D_∞` is continuous. -/
theorem scottDInfty_isContinuous : IsContinuous scottDInfty.toDCPO :=
  scottDInfty_isAlgebraic.isContinuous

/-! ### Concrete intended-domain non-vacuity benchmarks -/

/-- Non-vacuity benchmark on a genuinely *non-algebraic* domain:
`D = idlDCPO dyadicsAbstractBasis` has no compact elements (`¬ IsAlgebraic D`), yet has a specified
small basis (`dyadicsIdl_smallBasis`), and `E = (powersetDCPO.{0, 0} Nat).toDCPO` is
`U_0`-sup-complete with a small basis. Theorem `dcpoExp_smallBasis` equips `dcpoExp D E` with a
specified small basis, proving `HasSmallBasis (dcpoExp D E)` and `IsContinuous (dcpoExp D E)` on an
instance where `dcpoExp_smallCompactBasis` does not apply. -/
theorem dyadicsExpPowersetNat_benchmark :
    let D := idlDCPO dyadicsAbstractBasis
    let E := (powersetDCPO.{0, 0} Nat).toDCPO
    let βExp := dcpoExp_smallBasis
      dyadicsIdl_smallBasis
      (powersetDCPO_smallCompactBasis.{0} Nat).toSmallBasis
      (powersetDCPO_supComplete.{0, 0} Nat)
    ¬ IsAlgebraic D ∧
    HasSmallBasis D ∧
    HasSmallBasis (dcpoExp D E) ∧
    IsContinuous (dcpoExp D E) ∧
    (∃ b : βExp.idx,
      WayBelow (dcpoExp D E) (βExp.toFun b)
        (ScottContinuousHom.const D (Powerset.singleton.{0, 0} (0 : Nat)))) := by
  let D := idlDCPO dyadicsAbstractBasis
  let E := (powersetDCPO.{0, 0} Nat).toDCPO
  let βExp := dcpoExp_smallBasis
    dyadicsIdl_smallBasis
    (powersetDCPO_smallCompactBasis.{0} Nat).toSmallBasis
    (powersetDCPO_supComplete.{0, 0} Nat)
  exact ⟨dyadicsIdl_not_isAlgebraic,
    dyadicsIdl_smallBasis.hasSmallBasis,
    βExp.hasSmallBasis,
    βExp.hasSmallBasis.isContinuous,
    βExp.nullary_interpolation
      (ScottContinuousHom.const D (Powerset.singleton.{0, 0} (0 : Nat)))⟩

/-- Non-vacuity benchmark on `scottDInfty`: exhibits two distinct compact elements (`⊥` and
`ε_{0, ∞}(η(★))`) in `scottDInfty`, both realized in the image of `scottDInfty_smallCompactBasis`,
witnessing `scottDInfty_hasSmallCompactBasis` and `scottDInfty_isAlgebraic`. -/
theorem scottDInfty_algebraic_benchmark :
    HasSmallCompactBasis scottDInfty.toDCPO ∧
    IsAlgebraic scottDInfty.toDCPO ∧
    ∃ (c₀ c₁ : scottDInfty.toDCPO.carrier),
      c₀ ≠ c₁ ∧
      IsCompact scottDInfty.toDCPO c₀ ∧
      IsCompact scottDInfty.toDCPO c₁ ∧
      (∃ p₀ : scottDInfty_smallCompactBasis.idx,
        scottDInfty_smallCompactBasis.toFun p₀ = c₀) ∧
      (∃ p₁ : scottDInfty_smallCompactBasis.idx,
        scottDInfty_smallCompactBasis.toFun p₁ = c₁) := by
  let c₀ : scottDInfty.toDCPO.carrier := scottDInfty.bot
  let c₁ : scottDInfty.toDCPO.carrier := (scottStageEmb 0).toFun (Lifting.eta.{0, 0} OneU.star)
  have hc₀ : IsCompact scottDInfty.toDCPO c₀ := bot_isCompact scottDInfty
  have h_eta_D0 : IsCompact (scottDInftyStage 0).toDCPO (Lifting.eta.{0, 0} OneU.star) :=
    (embedding_preserves_and_reflects_compact
      scottDInftyStage_zero_iso_lifting.invHom scottDInftyStage_zero_iso_lifting.toHom
      (fun y ↦ (scottDInftyStage_zero_iso_lifting.rightInv y).down)
      (fun x ↦ by
        rw [(scottDInftyStage_zero_iso_lifting.leftInv x).down]
        exact (scottDInftyStage 0).toDCPO.le_refl x)).mp
      (lifting_eta_isCompact.{0, 0} OneU.star)
  have hc₁ : IsCompact scottDInfty.toDCPO c₁ :=
    (bilimitEmb_isCompact_iff scottDInftyDiagram (0 : Nat)).mp h_eta_D0
  have hne : c₀ ≠ c₁ := by
    intro heq
    have h0 : (scottStageProj 0).toFun c₀ = (scottStageProj 0).toFun c₁ :=
      congrArg (scottStageProj 0).toFun heq
    have h1 : (scottStageProj 0).toFun c₁ = Lifting.eta.{0, 0} OneU.star :=
      bilimitEmb_apply_val_self scottDInftyDiagram (0 : Nat) (Lifting.eta.{0, 0} OneU.star)
    have hbot : Lifting.bot.{0, 0} = Lifting.eta.{0, 0} OneU.star := h0.trans h1
    have hdom : (Lifting.eta.{0, 0} OneU.star).dom.Holds := by
      rw [liftingDCPO_eta_dom]
      exact Omega.holds_one_intro
    rw [← hbot] at hdom
    exact Omega.holds_zero hdom
  exact ⟨scottDInfty_hasSmallCompactBasis, scottDInfty_isAlgebraic, c₀, c₁, hne, hc₀, hc₁,
    scottDInfty_smallCompactBasis.exists_eq_of_isCompact hc₀,
    scottDInfty_smallCompactBasis.exists_eq_of_isCompact hc₁⟩

end
end Papers.arxiv_2407_06956
