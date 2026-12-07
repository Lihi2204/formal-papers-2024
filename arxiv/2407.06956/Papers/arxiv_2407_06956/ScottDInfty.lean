module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, Martín Hötzel Escardó,
   "Continuous and algebraic domains in univalent foundations", arXiv:2407.06956v5,
   https://arxiv.org/abs/2407.06956, DOI: https://doi.org/10.1016/j.jpaa.2025.108072. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06956.Bilimits

/-!
# Scott's `D_∞` Model of the Untyped Lambda-Calculus (Section 3.7)

Formalization of the predicative construction of Scott's `D_∞` as a directed bilimit of
iterated function spaces starting from `ℒ_{U_0}(1_{U_0})`, together with the isomorphism
`D_∞ ≅ D_∞^{D_∞}` and non-triviality, from Section 3.7 of Tom de Jong and Martín Hötzel Escardó,
*Continuous and algebraic domains in univalent foundations*
(`submission.tex`, lines 1666–1731).

## Main declarations

- **Order-universe lifting and stages**: `pointedDCPOOrderLift`, `pointedDCPOOrderLiftIso`,
  `scottDInftyStage`, `scottDInftyStageZeroIsoLifting`, `scottDInftyStageZeroLocallySmall`.
- **Step and composite ep-pairs**: `scottStepEP`, `scottChainEP`, `scottChainEP_id`,
  `scottChainEP_step`, `scottChainEP_succ`, `scottChainEP_comp`.
- **Scott's `D_∞` bilimit**: `natPreorder`, `scottDInftyDiagram`, `scottDInfty`.
- **Self-exponential isomorphism and non-triviality**: `scottPhiTerm`, `scottDInftyToExp`,
  `scottPsiVal`, `scottDInftyOfExp`, `scottDInftyIsoSelfExp`, `scottDInfty_nontrivial`.

## Source correspondence

- Section 3.7 (ll. 1666–1731): `scottDInftyStage` (l. 1674),
  `scottStepEP` (l. 1686), `scottChainEP` (l. 1713), `scottDInftyDiagram` / `scottDInfty`
  (l. 1717), `scottDInftyIsoSelfExp` (ll. 1725–1727), `scottDInfty_nontrivial` (ll. 1729–1730).
-/

namespace Papers.arxiv_2407_06956

public section

universe v u t t'

/-- Lift the order universe of a `PointedDCPO.{v, u, t}` to `max t t'` while preserving
the exact carrier, order relation, suprema, and least element. -/
@[expose]
def pointedDCPOOrderLift (D : PointedDCPO.{v, u, t}) :
    PointedDCPO.{v, u, max t t'} where
  toDCPO :=
    { toPoset :=
        { toPreorder :=
            { carrier := D.toDCPO.carrier
              le := fun x y ↦ Omega.ofProp.{max t t'} (D.toDCPO.Le x y)
              leRefl := fun x ↦
                Omega.witnessOfHolds ((Omega.holds_ofProp _).mpr (D.toDCPO.le_refl x))
              leTrans := fun _ _ _ h₁ h₂ ↦ Omega.witnessOfHolds ((Omega.holds_ofProp _).mpr
                (D.toDCPO.le_trans ((Omega.holds_ofProp _).mp (Omega.holdsOfWitness h₁))
                  ((Omega.holds_ofProp _).mp (Omega.holdsOfWitness h₂)))) }
          leAntisymm := fun _ _ h₁ h₂ ↦ PLift.up (D.toDCPO.le_antisymm
            ((Omega.holds_ofProp _).mp (Omega.holdsOfWitness h₁))
            ((Omega.holds_ofProp _).mp (Omega.holdsOfWitness h₂))) }
      dirSup := fun _ α hdir ↦
        D.toDCPO.sup α (by
          have h := (isDirected_iff _).mp hdir.down
          refine (isDirected_iff _).mpr ⟨h.1, fun i j ↦ ?_⟩
          rcases h.2 i j with ⟨k, hik, hjk⟩
          exact ⟨k, (Omega.holds_ofProp _).mp hik, (Omega.holds_ofProp _).mp hjk⟩)
      isSupDirSup := fun _ α hdir ↦ PLift.up (by
        have hdir' : IsDirected D.toDCPO.toPoset α := by
          have h := (isDirected_iff _).mp hdir.down
          refine (isDirected_iff _).mpr ⟨h.1, fun i j ↦ ?_⟩
          rcases h.2 i j with ⟨k, hik, hjk⟩
          exact ⟨k, (Omega.holds_ofProp _).mp hik, (Omega.holds_ofProp _).mp hjk⟩
        have hsup := D.toDCPO.isSup_sup α hdir'
        refine ⟨fun i ↦ (Omega.holds_ofProp _).mpr (hsup.1 i), fun y hy ↦ ?_⟩
        exact (Omega.holds_ofProp _).mpr (hsup.2 y fun i ↦ (Omega.holds_ofProp _).mp (hy i))) }
  bot := D.bot
  botLe := fun x ↦ Omega.witnessOfHolds ((Omega.holds_ofProp _).mpr (D.bot_le x))

@[simp] theorem pointedDCPOOrderLift_le_iff (D : PointedDCPO.{v, u, t})
    (x y : D.toDCPO.carrier) :
    (pointedDCPOOrderLift.{v, u, t, t'} D).toDCPO.Le x y ↔ D.toDCPO.Le x y :=
  Omega.holds_ofProp (D.toDCPO.Le x y)

/-- Canonical isomorphism between `D` and `pointedDCPOOrderLift D`. -/
@[expose]
def pointedDCPOOrderLiftIso (D : PointedDCPO.{v, u, t}) :
    DCPOIso (pointedDCPOOrderLift.{v, u, t, t'} D).toDCPO D.toDCPO where
  toHom :=
    { toFun := fun x ↦ x
      continuous' := ULift.up (PLift.up (fun α hdir ↦ by
        have h := (isDirected_iff (pointedDCPOOrderLift.{v, u, t, t'} D).toDCPO.toPoset).mp hdir
        have hdir' : IsDirected D.toDCPO.toPoset α := by
          refine (isDirected_iff D.toDCPO.toPoset).mpr ⟨h.1, fun i j ↦ ?_⟩
          rcases h.2 i j with ⟨k, hik, hjk⟩
          exact ⟨k, (pointedDCPOOrderLift_le_iff D _ _).mp hik,
            (pointedDCPOOrderLift_le_iff D _ _).mp hjk⟩
        have hsup := (pointedDCPOOrderLift.{v, u, t, t'} D).toDCPO.isSup_sup α hdir
        exact ⟨fun i ↦ (pointedDCPOOrderLift_le_iff D _ _).mp (hsup.1 i),
          fun y hy ↦ (pointedDCPOOrderLift_le_iff D _ _).mp
            (hsup.2 y fun i ↦ (pointedDCPOOrderLift_le_iff D _ _).mpr (hy i))⟩)) }
  invHom :=
    { toFun := fun x ↦ x
      continuous' := ULift.up (PLift.up (fun α hdir ↦ by
        have h := (isDirected_iff D.toDCPO.toPoset).mp hdir
        have hdir' : IsDirected (pointedDCPOOrderLift.{v, u, t, t'} D).toDCPO.toPoset α := by
          refine (isDirected_iff (pointedDCPOOrderLift.{v, u, t, t'} D).toDCPO.toPoset).mpr
            ⟨h.1, fun i j ↦ ?_⟩
          rcases h.2 i j with ⟨k, hik, hjk⟩
          exact ⟨k, (pointedDCPOOrderLift_le_iff D _ _).mpr hik,
            (pointedDCPOOrderLift_le_iff D _ _).mpr hjk⟩
        have hsup := D.toDCPO.isSup_sup α hdir
        exact ⟨fun i ↦ (pointedDCPOOrderLift_le_iff D _ _).mpr (hsup.1 i),
          fun y hy ↦ (pointedDCPOOrderLift_le_iff D _ _).mpr
            (hsup.2 y fun i ↦ (pointedDCPOOrderLift_le_iff D _ _).mp (hy i))⟩)) }
  leftInv _ := PLift.up rfl
  rightInv _ := PLift.up rfl

/-- Stages `D_n : PointedDCPO.{0, 1, 1}` of Scott's `D_∞` (Sec. 3.7, l. 1674):
`D_0 := ℒ_{U_0}(1_{U_0})` and `D_{n+1} := D_n^{D_n}`. -/
@[expose]
noncomputable def scottDInftyStage : Nat → PointedDCPO.{0, 1, 1}
  | 0 => pointedDCPOOrderLift.{0, 1, 1, 1} (liftingDCPO.{0, 0} OneU.{0})
  | n + 1 => pointedDcpoExp (scottDInftyStage n).toDCPO (scottDInftyStage n)

/-- Isomorphism `D_0 ≅ ℒ_{U_0}(1_{U_0})` (Sec. 3.7, l. 1677). -/
@[expose]
noncomputable def scottDInftyStageZeroIsoLifting :
    DCPOIso (scottDInftyStage 0).toDCPO (liftingDCPO.{0, 0} OneU.{0}).toDCPO :=
  pointedDCPOOrderLiftIso (liftingDCPO.{0, 0} OneU.{0})

/-- Predicative local smallness of `scottDInftyStage 0` (`D_0 ≅ ℒ_{U_0}(1_{U_0})`). -/
@[expose]
noncomputable def scottDInftyStageZeroLocallySmall :
    LocalSmall.{0, 1, 1} (scottDInftyStage 0).toDCPO :=
  fun x y ↦
    let D0 := liftingDCPO.{0, 0} OneU.{0}
    let e : (scottDInftyStage 0).toDCPO.LeWitness x y ≃ D0.toDCPO.LeWitness x y :=
      { toFun := fun w ↦ Omega.witnessOfHolds
          ((pointedDCPOOrderLift_le_iff.{0, 1, 1, 1} D0 x y).mp (Omega.holdsOfWitness w))
        invFun := fun w ↦ Omega.witnessOfHolds
          ((pointedDCPOOrderLift_le_iff.{0, 1, 1, 1} D0 x y).mpr (Omega.holdsOfWitness w))
        left_inv := fun _ ↦ (scottDInftyStage 0).toDCPO.toPoset.leWitness_isProp _ _ _ _
        right_inv := fun _ ↦ D0.toDCPO.toPoset.leWitness_isProp _ _ _ _ }
    IsSmall.ofEquiv e (liftingDCPOLocallySmall.{0} OneU.{0} x y)

/-- Step embedding-projection pairs `(ε_n, π_n)` from `D_n` to `D_{n+1}` (Sec. 3.7, l. 1686). -/
@[expose]
noncomputable def scottStepEP :
    (n : Nat) → EPPair (scottDInftyStage n).toDCPO (scottDInftyStage (n + 1)).toDCPO
  | 0 =>
    let D0 := scottDInftyStage 0
    { embedding :=
        { toFun := fun x ↦ ScottContinuousHom.const D0.toDCPO x
          continuous' := ULift.up (PLift.up (fun _ hdir ↦ by
            refine dcpoExp_isSup_of_coord _ _ fun _ ↦ ?_
            exact D0.toDCPO.isSup_sup _ hdir)) }
      projection :=
        { toFun := fun (f : (dcpoExp D0.toDCPO D0.toDCPO).carrier) ↦ f.toFun D0.bot
          continuous' := ULift.up (PLift.up (fun α hdir ↦ by
            have hsup := dcpoExp_sup_apply (D := D0.toDCPO) (E := D0.toDCPO) α hdir D0.bot
            have hsup0 := D0.toDCPO.isSup_sup (fun i ↦ (α i).toFun D0.bot)
              (dcpoExp_coord_isDirected (D := D0.toDCPO) (E := D0.toDCPO) α hdir D0.bot)
            rw [← hsup] at hsup0
            exact hsup0)) }
      sectionSpec _ := PLift.up rfl
      deflationSpec := PLift.up (fun (f : (dcpoExp D0.toDCPO D0.toDCPO).carrier) ↦
        (dcpoExp_le_iff (ScottContinuousHom.const D0.toDCPO (f.toFun D0.bot)) f).mpr fun y ↦
          f.monotone (D0.bot_le y)) }
  | n + 1 => EPPair.exp (scottStepEP n) (scottStepEP n)

@[simp] theorem scottStepEP_zero_emb_apply (x y : (scottDInftyStage 0).toDCPO.carrier) :
    ((scottStepEP 0).embedding.toFun x).toFun y = x := rfl

@[simp] theorem scottStepEP_zero_proj_apply (f : (scottDInftyStage 1).toDCPO.carrier) :
    (scottStepEP 0).projection.toFun f = f.toFun (scottDInftyStage 0).bot := rfl

@[simp] theorem scottStepEP_succ_eq (n : Nat) :
    scottStepEP (n + 1) = EPPair.exp (scottStepEP n) (scottStepEP n) := rfl

/-- Composite embedding-projection pairs `(ε_{n, m}, π_{n, m})` for `n ≤ m` (Sec. 3.7, l. 1713). -/
@[expose]
noncomputable def scottChainEP (n : Nat) :
    (m : Nat) → n ≤ m → EPPair (scottDInftyStage n).toDCPO (scottDInftyStage m).toDCPO
  | 0, h =>
    have hn : n = 0 := Nat.le_zero.mp h
    hn ▸ EPPair.id (scottDInftyStage 0).toDCPO
  | m + 1, h =>
    if hnm : n = m + 1 then
      hnm ▸ EPPair.id (scottDInftyStage (m + 1)).toDCPO
    else
      (scottStepEP m).comp (scottChainEP n m (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hnm)))

theorem scottChainEP_id (n : Nat) (h : n ≤ n) :
    scottChainEP n n h = EPPair.id (scottDInftyStage n).toDCPO := by
  cases n with
  | zero => rfl
  | succ m =>
    dsimp only [scottChainEP]
    split_ifs with h_eq
    · rfl
    · exact False.elim (h_eq rfl)

theorem scottChainEP_step (n m : Nat) (h : n ≤ m) :
    scottChainEP n (m + 1) (Nat.le_succ_of_le h) =
      (scottStepEP m).comp (scottChainEP n m h) := by
  dsimp only [scottChainEP]
  have hne : n ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le h)
  split_ifs with h_eq
  · exact False.elim (hne h_eq)
  · rfl

@[simp] theorem scottChainEP_succ (n : Nat) :
    scottChainEP n (n + 1) (Nat.le_succ n) = scottStepEP n := by
  rw [scottChainEP_step n n (Nat.le_refl n), scottChainEP_id n (Nat.le_refl n), EPPair.comp_id]

theorem scottChainEP_comp {n m k : Nat} (hnm : n ≤ m) (hmk : m ≤ k) (hnk : n ≤ k) :
    scottChainEP n k hnk = (scottChainEP m k hmk).comp (scottChainEP n m hnm) := by
  induction k generalizing m with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmk
    obtain rfl : n = 0 := Nat.le_zero.mp hnm
    rfl
  | succ k ih =>
    by_cases hmk_eq : m = k + 1
    · subst hmk_eq
      rw [scottChainEP_id (k + 1) hmk, EPPair.id_comp]
    · have hmk' : m ≤ k := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hmk hmk_eq)
      have hnk' : n ≤ k := Nat.le_trans hnm hmk'
      rw [scottChainEP_step n k hnk', scottChainEP_step m k hmk',
        ih hnm hmk' hnk', EPPair.comp_assoc]

/-- Natural numbers as a `Preorder.{0, 0}` under `≤`. -/
@[expose]
noncomputable def natPreorder : Preorder.{0, 0} where
  carrier := Nat
  le n m := Omega.ofProp (n ≤ m)
  leRefl n := Omega.witnessOfHolds ((Omega.holds_ofProp _).mpr (Nat.le_refl n))
  leTrans _ _ _ h₁ h₂ := Omega.witnessOfHolds ((Omega.holds_ofProp _).mpr
    (Nat.le_trans ((Omega.holds_ofProp _).mp (Omega.holdsOfWitness h₁))
      ((Omega.holds_ofProp _).mp (Omega.holdsOfWitness h₂))))

@[simp] theorem natPreorder_le_iff (n m : Nat) :
    natPreorder.Le n m ↔ n ≤ m :=
  Omega.holds_ofProp _

/-- Constructive directedness witness for `natPreorder`. -/
@[expose]
noncomputable def natPreorderIsDirectedTrunc :
    IsDirectedIndexPreorderTrunc natPreorder :=
  ⟨PropTrunc.mk (0 : Nat), fun i j ↦ ExistsTrunc.mk (Nat.max i j)
    ⟨Omega.witnessOfHolds ((natPreorder_le_iff _ _).mpr (Nat.le_max_left i j)),
     Omega.witnessOfHolds ((natPreorder_le_iff _ _).mpr (Nat.le_max_right i j))⟩⟩

theorem natPreorder_isDirected : IsDirectedIndexPreorder natPreorder :=
  isDirectedIndexPreorder_of_trunc natPreorderIsDirectedTrunc

/-- Directed ep-diagram `(D_n, ε_{n, m}, π_{n, m})` for Scott's `D_∞` (Sec. 3.7, l. 1717). -/
@[expose]
noncomputable def scottDInftyDiagram : DirectedEPDiagram.{0, 1, 1, 0} where
  I := natPreorder
  directedTrunc := natPreorderIsDirectedTrunc
  D := fun n ↦ (scottDInftyStage n).toDCPO
  ep := fun {n m} hnm ↦ scottChainEP n m ((natPreorder_le_iff n m).mp (Omega.holdsOfWitness hnm))
  epId := fun {n} hii ↦
    PLift.up (scottChainEP_id n ((natPreorder_le_iff n n).mp (Omega.holdsOfWitness hii)))
  epComp := fun {n m k} hij hjk hik ↦
    PLift.up (scottChainEP_comp
      ((natPreorder_le_iff n m).mp (Omega.holdsOfWitness hij))
      ((natPreorder_le_iff m k).mp (Omega.holdsOfWitness hjk))
      ((natPreorder_le_iff n k).mp (Omega.holdsOfWitness hik)))

/-- Scott's `D_∞ : PointedDCPO.{0, 1, 1}` as the pointed bilimit of `scottDInftyDiagram`
(Sec. 3.7, l. 1717). -/
@[expose]
noncomputable def scottDInfty : PointedDCPO.{0, 1, 1} :=
  pointedBilimitDCPO scottDInftyDiagram
    (fun n ↦ (scottDInftyStage n).bot)
    (fun n x ↦ (scottDInftyStage n).bot_le x)

@[simp] theorem scottDInfty_toDCPO :
    scottDInfty.toDCPO = bilimitDCPO scottDInftyDiagram := rfl

/-- Canonical projection `D_∞ → D_n` specialized to `scottDInfty`. -/
@[expose]
noncomputable def scottStageProj (n : Nat) :
    ScottContinuousHom scottDInfty.toDCPO (scottDInftyStage n).toDCPO :=
  bilimitProj scottDInftyDiagram n

/-- Canonical embedding `D_n → D_∞` specialized to `scottDInfty`. -/
@[expose]
noncomputable def scottStageEmb (n : Nat) :
    ScottContinuousHom (scottDInftyStage n).toDCPO scottDInfty.toDCPO :=
  bilimitEmb scottDInftyDiagram n

private theorem scottStageEmb_val_self (n : Nat) (x : (scottDInftyStage n).toDCPO.carrier) :
    (scottStageProj n).toFun ((scottStageEmb n).toFun x) = x :=
  bilimitEmb_apply_val_self scottDInftyDiagram n x

private theorem scottStageEmb_val_of_le {n m : Nat} (h : n ≤ m)
    (x : (scottDInftyStage n).toDCPO.carrier) :
    (scottStageProj m).toFun ((scottStageEmb n).toFun x) =
      (scottChainEP n m h).embedding.toFun x :=
  bilimitEmb_apply_val_of_le scottDInftyDiagram ((natPreorder_le_iff n m).mpr h) x

private theorem scottStageEmb_val_of_ge {n m : Nat} (h : m ≤ n)
    (x : (scottDInftyStage n).toDCPO.carrier) :
    (scottStageProj m).toFun ((scottStageEmb n).toFun x) =
      (scottChainEP m n h).projection.toFun x :=
  bilimitEmb_apply_val_of_ge scottDInftyDiagram ((natPreorder_le_iff m n).mpr h) x

private theorem scottStageProj_compat (σ : scottDInfty.toDCPO.carrier) {n m : Nat} (h : n ≤ m) :
    (scottChainEP n m h).projection.toFun ((scottStageProj m).toFun σ) =
      (scottStageProj n).toFun σ :=
  σ.proj_eq ((natPreorder_le_iff n m).mpr h)

private theorem scottStageProj_le {σ τ : scottDInfty.toDCPO.carrier}
    (h : scottDInfty.toDCPO.Le σ τ) (n : Nat) :
    (scottDInftyStage n).toDCPO.Le ((scottStageProj n).toFun σ) ((scottStageProj n).toFun τ) :=
  (bilimitDCPO_le_iff σ τ).mp h n

private theorem scottStageProj_sup {I : Type 0} (α : I → scottDInfty.toDCPO.carrier)
    (hdir : IsDirected scottDInfty.toDCPO.toPoset α) (n : Nat) :
    (scottStageProj n).toFun (scottDInfty.toDCPO.sup α hdir) =
      (scottDInftyStage n).toDCPO.sup (fun i ↦ (scottStageProj n).toFun (α i))
        (ScottContinuous.isDirected_image (scottStageProj n).continuous hdir) :=
  ScottContinuous.map_sup (scottStageProj n).continuous α hdir

private theorem scottDInfty_emb_succ (n : Nat) :
    (scottStageEmb (n + 1)).comp (scottStepEP n).embedding = scottStageEmb n := by
  have hle : scottDInftyDiagram.I.Le (n : Nat) (n + 1 : Nat) :=
    (natPreorder_le_iff n (n + 1)).mpr (Nat.le_succ n)
  have heq : scottDInftyDiagram.emb hle = (scottStepEP n).embedding := by
    change (scottChainEP n (n + 1) (Nat.le_succ n)).embedding = (scottStepEP n).embedding
    rw [scottChainEP_succ n]
  change (bilimitEmb scottDInftyDiagram (n + 1 : Nat)).comp (scottStepEP n).embedding =
    bilimitEmb scottDInftyDiagram (n : Nat)
  rw [← heq]
  exact bilimit_emb_comp_emb scottDInftyDiagram hle

private theorem scottDInfty_proj_succ (n : Nat) :
    (scottStepEP n).projection.comp (scottStageProj (n + 1)) = scottStageProj n := by
  have hle : scottDInftyDiagram.I.Le (n : Nat) (n + 1 : Nat) :=
    (natPreorder_le_iff n (n + 1)).mpr (Nat.le_succ n)
  have heq : scottDInftyDiagram.proj hle = (scottStepEP n).projection := by
    change (scottChainEP n (n + 1) (Nat.le_succ n)).projection = (scottStepEP n).projection
    rw [scottChainEP_succ n]
  change (scottStepEP n).projection.comp (bilimitProj scottDInftyDiagram (n + 1 : Nat)) =
    bilimitProj scottDInftyDiagram (n : Nat)
  rw [← heq]
  exact bilimit_proj_comp_proj scottDInftyDiagram hle

private theorem scottDInfty_compat_succ (σ : scottDInfty.toDCPO.carrier) (n : Nat) :
    (scottStepEP n).projection.toFun ((scottStageProj (n + 1)).toFun σ) =
      (scottStageProj n).toFun σ :=
  congrArg (fun f ↦ f.toFun σ) (scottDInfty_proj_succ n)

/-- Stage-`n` approximant `ε_{n, ∞} ∘ σ_{n+1} ∘ π_{n, ∞}` for `scottDInftyIsoSelfExp`. -/
@[expose]
noncomputable def scottPhiTerm (σ : scottDInfty.toDCPO.carrier) (n : Nat) :
    ScottContinuousHom scottDInfty.toDCPO scottDInfty.toDCPO :=
  let fn : ScottContinuousHom (scottDInftyStage n).toDCPO (scottDInftyStage n).toDCPO :=
    (scottStageProj (n + 1)).toFun σ
  (scottStageEmb n).comp (fn.comp (scottStageProj n))

private theorem scottPhiTerm_step (σ : scottDInfty.toDCPO.carrier) (n : Nat) :
    (dcpoExp scottDInfty.toDCPO scottDInfty.toDCPO).Le
      (scottPhiTerm σ n) (scottPhiTerm σ (n + 1)) := by
  refine (dcpoExp_le_iff _ _).mpr fun x ↦ ?_
  dsimp only [scottPhiTerm, ScottContinuousHom.comp_apply]
  let f1 : ScottContinuousHom (scottDInftyStage n).toDCPO (scottDInftyStage n).toDCPO :=
    (scottStageProj (n + 1)).toFun σ
  let f2 : ScottContinuousHom (scottDInftyStage (n + 1)).toDCPO
      (scottDInftyStage (n + 1)).toDCPO :=
    (scottStageProj (n + 2)).toFun σ
  have h_emb : (scottStageEmb n).toFun (f1.toFun ((scottStageProj n).toFun x)) =
      (scottStageEmb (n + 1)).toFun
        ((scottStepEP n).embedding.toFun (f1.toFun ((scottStageProj n).toFun x))) :=
    congrArg (fun g ↦ g.toFun (f1.toFun ((scottStageProj n).toFun x)))
      (scottDInfty_emb_succ n).symm
  have h_proj : (scottStepEP n).projection.toFun ((scottStageProj (n + 1)).toFun x) =
      (scottStageProj n).toFun x :=
    scottDInfty_compat_succ x n
  change scottDInfty.toDCPO.Le
    ((scottStageEmb n).toFun (f1.toFun ((scottStageProj n).toFun x)))
    ((scottStageEmb (n + 1)).toFun (f2.toFun ((scottStageProj (n + 1)).toFun x)))
  rw [h_emb, ← h_proj]
  refine (scottStageEmb (n + 1)).monotone ?_
  have hcompat : (scottStepEP (n + 1)).projection.toFun f2 = f1 :=
    scottDInfty_compat_succ σ (n + 1)
  change (scottDInftyStage (n + 1)).toDCPO.Le
    (((scottStepEP (n + 1)).embedding.toFun f1).toFun ((scottStageProj (n + 1)).toFun x))
    (f2.toFun ((scottStageProj (n + 1)).toFun x))
  rw [← hcompat]
  exact (dcpoExp_le_iff _ _).mp ((scottStepEP (n + 1)).emb_proj_le f2) _

private theorem scottPhiTerm_mono (σ : scottDInfty.toDCPO.carrier) {n m : Nat} (h : n ≤ m) :
    (dcpoExp scottDInfty.toDCPO scottDInfty.toDCPO).Le
      (scottPhiTerm σ n) (scottPhiTerm σ m) := by
  induction h with
  | refl => exact (dcpoExp scottDInfty.toDCPO scottDInfty.toDCPO).le_refl _
  | @step m' _ ih =>
    exact (dcpoExp scottDInfty.toDCPO scottDInfty.toDCPO).le_trans ih (scottPhiTerm_step σ m')

theorem scottPhiTerm_isDirected (σ : scottDInfty.toDCPO.carrier) :
    IsDirected (dcpoExp scottDInfty.toDCPO scottDInfty.toDCPO).toPoset (scottPhiTerm σ) := by
  refine (isDirected_iff (dcpoExp scottDInfty.toDCPO scottDInfty.toDCPO).toPoset).mpr ?_
  exact ⟨⟨0⟩, fun i j ↦ ⟨Nat.max i j,
    scottPhiTerm_mono σ (Nat.le_max_left i j),
    scottPhiTerm_mono σ (Nat.le_max_right i j)⟩⟩

private theorem scottPhiTerm_sigma_isSup {I : Type 0} (α : I → scottDInfty.toDCPO.carrier)
    (hdir : IsDirected scottDInfty.toDCPO.toPoset α) (n : Nat) :
    IsSupremum (dcpoExp scottDInfty.toDCPO scottDInfty.toDCPO).toPoset
      (fun i ↦ scottPhiTerm (α i) n) (scottPhiTerm (scottDInfty.toDCPO.sup α hdir) n) := by
  refine dcpoExp_isSup_of_coord _ _ fun x ↦ ?_
  dsimp only [scottPhiTerm, ScottContinuousHom.comp_apply]
  let β : I → ScottContinuousHom (scottDInftyStage n).toDCPO (scottDInftyStage n).toDCPO :=
    fun i ↦ (scottStageProj (n + 1)).toFun (α i)
  have hβ : IsDirected (dcpoExp (scottDInftyStage n).toDCPO (scottDInftyStage n).toDCPO).toPoset
      β :=
    ScottContinuous.isDirected_image (scottStageProj (n + 1)).continuous hdir
  have hsup_val : (scottStageProj (n + 1)).toFun (scottDInfty.toDCPO.sup α hdir) =
      (dcpoExp (scottDInftyStage n).toDCPO (scottDInftyStage n).toDCPO).sup β hβ :=
    scottStageProj_sup α hdir (n + 1)
  have hsup_app := dcpoExp_sup_apply β hβ ((scottStageProj n).toFun x)
  have hsc := (scottStageEmb n).continuous _
    (dcpoExp_coord_isDirected β hβ ((scottStageProj n).toFun x))
  rw [← hsup_app, ← hsup_val] at hsc
  exact hsc

/-- Forward map `D_∞ → D_∞^{D_∞}` for `scottDInftyIsoSelfExp`. -/
@[expose]
noncomputable def scottDInftyToExp :
    ScottContinuousHom scottDInfty.toDCPO (dcpoExp scottDInfty.toDCPO scottDInfty.toDCPO) where
  toFun σ :=
    (dcpoExp scottDInfty.toDCPO scottDInfty.toDCPO).sup
      (scottPhiTerm σ) (scottPhiTerm_isDirected σ)
  continuous' := ULift.up (PLift.up (fun {I} α hdir ↦ by
    let E := dcpoExp scottDInfty.toDCPO scottDInfty.toDCPO
    let s := scottDInfty.toDCPO.sup α hdir
    refine ⟨fun i ↦ E.sup_le (scottPhiTerm_isDirected (α i)) fun n ↦ ?_, fun G hG ↦ ?_⟩
    · have hle : scottDInfty.toDCPO.Le (α i) s := scottDInfty.toDCPO.le_sup α hdir i
      have hterm : E.Le (scottPhiTerm (α i) n) (scottPhiTerm s n) :=
        (dcpoExp_le_iff _ _).mpr fun x ↦ by
          dsimp only [scottPhiTerm, ScottContinuousHom.comp_apply]
          exact (scottStageEmb n).monotone
            ((dcpoExp_le_iff ((scottStageProj (n + 1)).toFun (α i))
              ((scottStageProj (n + 1)).toFun s)).mp
              (scottStageProj_le hle (n + 1)) ((scottStageProj n).toFun x))
      exact E.le_trans hterm (E.le_sup (scottPhiTerm s) (scottPhiTerm_isDirected s) n)
    · refine E.sup_le (scottPhiTerm_isDirected s) fun n ↦ ?_
      refine (scottPhiTerm_sigma_isSup α hdir n).2 G fun i ↦ ?_
      exact E.le_trans (E.le_sup (scottPhiTerm (α i)) (scottPhiTerm_isDirected (α i)) n) (hG i)))

/-- Coordinate projections `Ψ(F)_n` for `scottDInftyOfExp`. -/
@[expose]
noncomputable def scottPsiVal
    (F : ScottContinuousHom scottDInfty.toDCPO scottDInfty.toDCPO) :
    (n : Nat) → (scottDInftyStage n).toDCPO.carrier
  | 0 => (scottStepEP 0).projection.toFun
      ((scottStageProj 0).comp (F.comp (scottStageEmb 0)))
  | n + 1 => (scottStageProj n).comp (F.comp (scottStageEmb n))

theorem scottPsiVal_step (F : ScottContinuousHom scottDInfty.toDCPO scottDInfty.toDCPO)
    (n : Nat) :
    (scottStepEP n).projection.toFun (scottPsiVal F (n + 1)) = scottPsiVal F n := by
  cases n with
  | zero => rfl
  | succ k =>
    refine ScottContinuousHom.ext fun x ↦ ?_
    dsimp only [scottPsiVal, scottStepEP_succ_eq, EPPair.exp_projection_apply,
      ScottContinuousHom.comp_apply]
    have h1 := congrArg (fun g ↦ g.toFun x) (scottDInfty_emb_succ k)
    dsimp only [ScottContinuousHom.comp_apply] at h1
    change (scottStepEP k).projection.toFun ((scottStageProj (k + 1)).toFun
        (F.toFun ((scottStageEmb (k + 1)).toFun ((scottStepEP k).embedding.toFun x)))) =
      (scottStageProj k).toFun (F.toFun ((scottStageEmb k).toFun x))
    rw [h1]
    exact congrArg (fun g ↦ g.toFun (F.toFun ((scottStageEmb k).toFun x)))
      (scottDInfty_proj_succ k)

theorem scottPsiVal_compat (F : ScottContinuousHom scottDInfty.toDCPO scottDInfty.toDCPO)
    {n m : Nat} (h : n ≤ m) :
    (scottChainEP n m h).projection.toFun (scottPsiVal F m) = scottPsiVal F n := by
  induction h with
  | refl =>
    rw [scottChainEP_id n (Nat.le_refl n)]
    rfl
  | @step m' hnm ih =>
    rw [scottChainEP_step n m' hnm]
    dsimp only [EPPair.comp_projection, ScottContinuousHom.comp_apply]
    rw [scottPsiVal_step F m', ih]

/-- Inverse map `D_∞^{D_∞} → D_∞` for `scottDInftyIsoSelfExp`. -/
@[expose]
noncomputable def scottDInftyOfExp :
    ScottContinuousHom (dcpoExp scottDInfty.toDCPO scottDInfty.toDCPO) scottDInfty.toDCPO where
  toFun F :=
    { val := scottPsiVal F
      compat := fun n m hnm ↦ PLift.up (by
        change (scottChainEP n m ((natPreorder_le_iff n m).mp
          (Omega.holdsOfWitness hnm))).projection.toFun (scottPsiVal F m) = scottPsiVal F n
        exact scottPsiVal_compat F _) }
  continuous' := ULift.up (PLift.up (fun {I} α hdir ↦ by
    refine bilimitDCPO_isSup_of_coord _ _ fun n ↦ ?_
    have hsup_succ : ∀ k : Nat, IsSupremum (scottDInftyStage (k + 1)).toDCPO.toPoset
        (fun i ↦ scottPsiVal (α i) (k + 1))
        (scottPsiVal ((dcpoExp scottDInfty.toDCPO scottDInfty.toDCPO).sup α hdir) (k + 1)) := by
      intro k
      refine dcpoExp_isSup_of_coord _ _ fun x ↦ ?_
      dsimp only [scottPsiVal, ScottContinuousHom.comp_apply]
      have hsup := dcpoExp_sup_apply (D := scottDInfty.toDCPO) (E := scottDInfty.toDCPO)
        α hdir ((scottStageEmb k).toFun x)
      have hsc := (scottStageProj k).continuous _
        (dcpoExp_coord_isDirected (D := scottDInfty.toDCPO) (E := scottDInfty.toDCPO)
          α hdir ((scottStageEmb k).toFun x))
      rw [← hsup] at hsc
      exact hsc
    cases n with
    | zero =>
      have h := (isDirected_iff _).mp hdir
      have hdir1 : IsDirected (scottDInftyStage 1).toDCPO.toPoset
          (fun i ↦ scottPsiVal (α i) 1) := by
        refine (isDirected_iff _).mpr ⟨h.1, fun i j ↦ ?_⟩
        rcases h.2 i j with ⟨k, hik, hjk⟩
        refine ⟨k, ?_, ?_⟩
        · dsimp only [scottPsiVal]
          exact (dcpoExp_le_iff _ _).mpr fun x ↦ (scottStageProj 0).monotone
            ((dcpoExp_le_iff (α i) (α k)).mp hik ((scottStageEmb 0).toFun x))
        · dsimp only [scottPsiVal]
          exact (dcpoExp_le_iff _ _).mpr fun x ↦ (scottStageProj 0).monotone
            ((dcpoExp_le_iff (α j) (α k)).mp hjk ((scottStageEmb 0).toFun x))
      have hsc := (scottStepEP 0).projection.continuous (fun i ↦ scottPsiVal (α i) 1) hdir1
      have heq : (scottDInftyStage 1).toDCPO.sup (fun i ↦ scottPsiVal (α i) 1) hdir1 =
          scottPsiVal ((dcpoExp scottDInfty.toDCPO scottDInfty.toDCPO).sup α hdir) 1 :=
        isSupremum_unique _ ((scottDInftyStage 1).toDCPO.isSup_sup _ hdir1) (hsup_succ 0)
      rw [heq] at hsc
      exact hsc
    | succ k => exact hsup_succ k))

private theorem scottDInfty_leftInv_aux (σ : scottDInfty.toDCPO.carrier)
    (n m : Nat) (x : (scottDInftyStage n).toDCPO.carrier) :
    (scottStageProj n).toFun ((scottPhiTerm σ (n + m)).toFun ((scottStageEmb n).toFun x)) =
      ScottContinuousHom.toFun ((scottStageProj (n + 1)).toFun σ) x := by
  induction m with
  | zero =>
    simp only [Nat.add_zero]
    dsimp only [scottPhiTerm, ScottContinuousHom.comp_apply]
    rw [scottStageEmb_val_self]
    change ScottContinuousHom.toFun ((scottStageProj (n + 1)).toFun σ)
      ((scottStageProj n).toFun ((scottStageEmb n).toFun x)) = _
    rw [scottStageEmb_val_self]
  | succ m ih =>
    let embX := (scottStageEmb n).toFun x
    let term := (scottPhiTerm σ (n + m + 1)).toFun embX
    have hle : n ≤ n + m := Nat.le_add_right n m
    have hproj_n : (scottStageProj n).toFun term =
        (scottChainEP n (n + m) hle).projection.toFun ((scottStageProj (n + m)).toFun term) :=
      (scottStageProj_compat term hle).symm
    have hval_nm : (scottStageProj (n + m)).toFun term =
        (scottStepEP (n + m)).projection.toFun
          (ScottContinuousHom.toFun ((scottStageProj (n + m + 2)).toFun σ)
            ((scottStageProj (n + m + 1)).toFun embX)) := by
      dsimp only [term, scottPhiTerm, ScottContinuousHom.comp_apply]
      have h := scottStageEmb_val_of_ge (Nat.le_succ (n + m))
        (ScottContinuousHom.toFun ((scottStageProj (n + m + 2)).toFun σ)
          ((scottStageProj (n + m + 1)).toFun embX))
      rw [scottChainEP_succ (n + m)] at h
      exact h
    have hembX_step : (scottStageProj (n + m + 1)).toFun embX =
        (scottStepEP (n + m)).embedding.toFun ((scottStageProj (n + m)).toFun embX) := by
      rw [scottStageEmb_val_of_le (Nat.le_succ_of_le hle),
        scottStageEmb_val_of_le hle, scottChainEP_step n (n + m) hle]
      rfl
    have hval_nm' : (scottStageProj (n + m)).toFun term =
        ScottContinuousHom.toFun ((scottStageProj (n + m + 1)).toFun σ)
          ((scottStageProj (n + m)).toFun embX) := by
      rw [hval_nm, hembX_step]
      have hcompat : (scottStepEP (n + m)).projection.comp
          ((((scottStageProj (n + m + 2)).toFun σ :
            ScottContinuousHom (scottDInftyStage (n + m + 1)).toDCPO
              (scottDInftyStage (n + m + 1)).toDCPO)).comp
            (scottStepEP (n + m)).embedding) =
          (scottStageProj (n + m + 1)).toFun σ :=
        scottDInfty_compat_succ σ (n + m + 1)
      exact congrArg (fun f ↦ ScottContinuousHom.toFun f
        ((scottStageProj (n + m)).toFun embX)) hcompat
    have hprev : (scottStageProj n).toFun ((scottPhiTerm σ (n + m)).toFun embX) =
        (scottChainEP n (n + m) hle).projection.toFun
          (ScottContinuousHom.toFun ((scottStageProj (n + m + 1)).toFun σ)
            ((scottStageProj (n + m)).toFun embX)) := by
      dsimp only [scottPhiTerm, ScottContinuousHom.comp_apply]
      exact scottStageEmb_val_of_ge hle _
    have hgoal : (scottStageProj n).toFun
        ((scottPhiTerm σ (n + (m + 1))).toFun ((scottStageEmb n).toFun x)) =
        (scottStageProj n).toFun term := rfl
    rw [hgoal, hproj_n, hval_nm', ← hprev]
    exact ih

private theorem scottDInfty_emb_val_mono (x : scottDInfty.toDCPO.carrier)
    {m n : Nat} (hmn : m ≤ n) :
    scottDInfty.toDCPO.Le
      ((scottStageEmb m).toFun ((scottStageProj m).toFun x))
      ((scottStageEmb n).toFun ((scottStageProj n).toFun x)) := by
  have hle : scottDInftyDiagram.I.Le (m : Nat) (n : Nat) := (natPreorder_le_iff m n).mpr hmn
  have heq : (bilimitEmb scottDInftyDiagram (n : Nat)).toFun
      ((scottDInftyDiagram.emb hle).toFun ((scottStageProj m).toFun x)) =
      (bilimitEmb scottDInftyDiagram (m : Nat)).toFun ((scottStageProj m).toFun x) :=
    congrArg (fun f ↦ f.toFun ((scottStageProj m).toFun x))
      (bilimit_emb_comp_emb scottDInftyDiagram hle)
  change scottDInfty.toDCPO.Le
    ((bilimitEmb scottDInftyDiagram (m : Nat)).toFun ((scottStageProj m).toFun x))
    ((bilimitEmb scottDInftyDiagram (n : Nat)).toFun (x.val (n : Nat)))
  rw [← heq]
  refine (bilimitEmb scottDInftyDiagram (n : Nat)).monotone ?_
  have hx : (scottDInftyDiagram.proj hle).toFun (x.val (n : Nat)) =
      (scottStageProj m).toFun x :=
    x.proj_eq hle
  rw [← hx]
  exact (scottDInftyDiagram.epOfLe hle).emb_proj_le (x.val (n : Nat))

/-- Theorem (Sec. 3.7, ll. 1725–1727):
Scott's `D_∞` is isomorphic to its own exponential `D_∞^{D_∞}`. -/
@[expose]
noncomputable def scottDInftyIsoSelfExp :
    DCPOIso scottDInfty.toDCPO (dcpoExp scottDInfty.toDCPO scottDInfty.toDCPO) where
  toHom := scottDInftyToExp
  invHom := scottDInftyOfExp
  leftInv σ := PLift.up (by
    have hsucc : ∀ n : Nat,
        (scottStageProj (n + 1)).toFun (scottDInftyOfExp.toFun (scottDInftyToExp.toFun σ)) =
          (scottStageProj (n + 1)).toFun σ := by
      intro n
      refine ScottContinuousHom.ext fun x ↦ ?_
      have hsup_app := dcpoExp_sup_apply
        (D := scottDInfty.toDCPO) (E := scottDInfty.toDCPO)
        (scottPhiTerm σ) (scottPhiTerm_isDirected σ) ((scottStageEmb n).toFun x)
      have hsup_proj := scottStageProj_sup
        (fun m ↦ (scottPhiTerm σ m).toFun ((scottStageEmb n).toFun x))
        (dcpoExp_coord_isDirected (D := scottDInfty.toDCPO) (E := scottDInfty.toDCPO)
          (scottPhiTerm σ) (scottPhiTerm_isDirected σ) ((scottStageEmb n).toFun x))
        n
      change (scottStageProj n).toFun
        (((dcpoExp scottDInfty.toDCPO scottDInfty.toDCPO).sup
          (scottPhiTerm σ) (scottPhiTerm_isDirected σ)).toFun ((scottStageEmb n).toFun x)) = _
      rw [hsup_app, hsup_proj]
      refine isSupremum_unique (scottDInftyStage n).toDCPO.toPoset
        ((scottDInftyStage n).toDCPO.isSup_sup _ _) ⟨fun m ↦ ?_, fun y hy ↦ ?_⟩
      · let k := Nat.max n m
        have hmono : (scottDInftyStage n).toDCPO.Le
            ((scottStageProj n).toFun
              ((scottPhiTerm σ m).toFun ((scottStageEmb n).toFun x)))
            ((scottStageProj n).toFun
              ((scottPhiTerm σ k).toFun ((scottStageEmb n).toFun x))) :=
          scottStageProj_le ((dcpoExp_le_iff _ _).mp (scottPhiTerm_mono σ (Nat.le_max_right n m))
            ((scottStageEmb n).toFun x)) n
        have heq_k : (scottStageProj n).toFun
              ((scottPhiTerm σ k).toFun ((scottStageEmb n).toFun x)) =
            ScottContinuousHom.toFun ((scottStageProj (n + 1)).toFun σ) x := by
          have hk_eq : k = n + (k - n) := (Nat.add_sub_of_le (Nat.le_max_left n m)).symm
          rw [hk_eq]
          exact scottDInfty_leftInv_aux σ n (k - n) x
        rwa [heq_k] at hmono
      · have hy0 := hy n
        dsimp only at hy0
        have heq0 : (scottStageProj n).toFun
              ((scottPhiTerm σ n).toFun ((scottStageEmb n).toFun x)) =
            ScottContinuousHom.toFun ((scottStageProj (n + 1)).toFun σ) x := by
          simpa only [Nat.add_zero] using scottDInfty_leftInv_aux σ n 0 x
        rwa [heq0] at hy0
    refine BilimitElem.ext fun n ↦ ?_
    cases n with
    | zero =>
      have h0_lhs := scottPsiVal_step (scottDInftyToExp.toFun σ) 0
      have h0_rhs := scottDInfty_compat_succ σ 0
      change scottPsiVal (scottDInftyToExp.toFun σ) 0 = (scottStageProj 0).toFun σ
      rw [← h0_lhs, ← h0_rhs]
      exact congrArg (scottStepEP 0).projection.toFun (hsucc 0)
    | succ n => exact hsucc n)
  rightInv F := PLift.up (ScottContinuousHom.ext fun x ↦ by
    have hsup_app := dcpoExp_sup_apply
      (D := scottDInfty.toDCPO) (E := scottDInfty.toDCPO)
      (scottPhiTerm (scottDInftyOfExp.toFun F))
      (scottPhiTerm_isDirected (scottDInftyOfExp.toFun F)) x
    change ((dcpoExp scottDInfty.toDCPO scottDInfty.toDCPO).sup
      (scottPhiTerm (scottDInftyOfExp.toFun F))
      (scottPhiTerm_isDirected (scottDInftyOfExp.toFun F))).toFun x = F.toFun x
    rw [hsup_app]
    refine scottDInfty.toDCPO.le_antisymm ?_ ?_
    · refine scottDInfty.toDCPO.sup_le _ fun n ↦ ?_
      dsimp only [scottPhiTerm, ScottContinuousHom.comp_apply, scottDInftyOfExp, scottPsiVal]
      have h1 : scottDInfty.toDCPO.Le
          ((scottStageEmb n).toFun
            ((scottStageProj n).toFun (F.toFun ((scottStageEmb n).toFun
              ((scottStageProj n).toFun x)))))
          (F.toFun ((scottStageEmb n).toFun ((scottStageProj n).toFun x))) :=
        (bilimitEPPair scottDInftyDiagram (n : Nat)).emb_proj_le _
      have h2 : scottDInfty.toDCPO.Le
          (F.toFun ((scottStageEmb n).toFun ((scottStageProj n).toFun x))) (F.toFun x) :=
        F.monotone ((bilimitEPPair scottDInftyDiagram (n : Nat)).emb_proj_le x)
      exact scottDInfty.toDCPO.le_trans h1 h2
    · have hx_sup : x = scottDInfty.toDCPO.sup
          (fun i ↦ (bilimitEmb scottDInftyDiagram i).toFun (x.val i))
          (bilimit_sigma_family_isDirected scottDInftyDiagram x) :=
        bilimit_sigma_eq_sup scottDInftyDiagram x
      have hF_sup := F.continuous _ (bilimit_sigma_family_isDirected scottDInftyDiagram x)
      rw [← hx_sup] at hF_sup
      refine hF_sup.2 _ fun m ↦ ?_
      let ym := F.toFun ((scottStageEmb m).toFun ((scottStageProj m).toFun x))
      have hym_sup := bilimit_sigma_isSup scottDInftyDiagram ym
      refine hym_sup.2 _ fun k ↦ ?_
      let n := Nat.max m k
      have h_k := scottDInfty_emb_val_mono ym (Nat.le_max_right m k)
      have h_m : scottDInfty.toDCPO.Le
          ((scottStageEmb n).toFun ((scottStageProj n).toFun ym))
          ((scottStageEmb n).toFun ((scottStageProj n).toFun
            (F.toFun ((scottStageEmb n).toFun ((scottStageProj n).toFun x))))) :=
        (scottStageEmb n).monotone
          (scottStageProj_le (F.monotone (scottDInfty_emb_val_mono x (Nat.le_max_left m k))) n)
      let hd := dcpoExp_coord_isDirected
        (D := scottDInfty.toDCPO) (E := scottDInfty.toDCPO)
        (scottPhiTerm (scottDInftyOfExp.toFun F))
        (scottPhiTerm_isDirected (scottDInftyOfExp.toFun F)) x
      have h_le_sup : scottDInfty.toDCPO.Le
          ((scottStageEmb n).toFun ((scottStageProj n).toFun
            (F.toFun ((scottStageEmb n).toFun ((scottStageProj n).toFun x)))))
          (scottDInfty.toDCPO.sup
            (fun i ↦ (scottPhiTerm (scottDInftyOfExp.toFun F) i).toFun x) hd) :=
        scottDInfty.toDCPO.le_sup
          (fun i ↦ (scottPhiTerm (scottDInftyOfExp.toFun F) i).toFun x) hd n
      exact scottDInfty.toDCPO.le_trans h_k (scottDInfty.toDCPO.le_trans h_m h_le_sup))

/-- Non-triviality of `scottDInfty` (Sec. 3.7, ll. 1729–1730): `ε_{0, ∞}(η(★)) ≠ ⊥`. -/
theorem scottDInfty_nontrivial :
    ∃ x : scottDInfty.toDCPO.carrier, x ≠ scottDInfty.bot := by
  refine ⟨(scottStageEmb 0).toFun (Lifting.eta.{0, 0} OneU.star), ?_⟩
  intro heq
  have h0 := congrArg (scottStageProj 0).toFun heq
  have h1 := scottStageEmb_val_self 0 (Lifting.eta.{0, 0} OneU.star)
  change (scottStageProj 0).toFun ((scottStageEmb 0).toFun (Lifting.eta.{0, 0} OneU.star)) =
    Lifting.bot.{0, 0} at h0
  have hbot : (Lifting.eta.{0, 0} OneU.star) = Lifting.bot.{0, 0} := h1.symm.trans h0
  have hdom : (Lifting.eta.{0, 0} OneU.star).dom.Holds := by
    rw [liftingDCPO_eta_dom]
    exact Omega.holds_one_intro
  rw [hbot] at hdom
  change (Omega.zero.{0}).Holds at hdom
  exact Omega.holds_zero hdom

end
end Papers.arxiv_2407_06956
