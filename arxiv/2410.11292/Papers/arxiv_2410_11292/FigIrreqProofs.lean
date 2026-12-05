module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hidetada Wachi, "Decision problem on
   interactions", arXiv:2410.11292, https://arxiv.org/abs/2410.11292v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11292.FigIrreqDefs

/-!
# Irreducible Quantification Proofs for All Figure 2 Interactions (`fig:irreq`, `irrq.tex`)

Proves `IsIrreduciblyQuantified` for all 18 remaining five-state interactions
`interactionA`–`interactionC` and `interactionE`–`interactionS` from Figure 2 (`fig:irreq`,
`irrq.tex:1-1006`, `main.tex:682-685, 729-734`) of Hidetada Wachi, *Decision problem on
interactions* (`arXiv:2410.11292v1`), and combines them with `interactionD_isIrreduciblyQuantified`
(`InteractionDIrreq.lean`) into `forall_mem_figIrreqList_isIrreduciblyQuantified`.

Each interaction is verified via `isIrreduciblyQuantified_iff_cancel_and_powerCancel`
(`thm:ccpcs-is-irred-q`) by exhibiting conserved integer weight vectors and a certified
lexicographic normal-form reduction system on `ℕ^5`, proving injectivity of the induced
semigroup homomorphism into a torsion-free additive group.

## Main declarations

- `Papers.arxiv_2410_11292.interactionA_isIrreduciblyQuantified` ..
  `Papers.arxiv_2410_11292.interactionC_isIrreduciblyQuantified`,
  `Papers.arxiv_2410_11292.interactionE_isIrreduciblyQuantified` ..
  `Papers.arxiv_2410_11292.interactionS_isIrreduciblyQuantified`.
- `Papers.arxiv_2410_11292.forall_mem_figIrreqList_isIrreduciblyQuantified`: every interaction
  in `figIrreqList` is irreducibly quantified (`fig:irreq`, `main.tex:682-685, 729-734`).
-/

@[expose] public section

namespace Papers.arxiv_2410_11292

/-! ### 1. General Homomorphism and Certified Lex-Reduction Framework -/

private abbrev Vec5 (α : Type*) := α × α × α × α × α
private abbrev Perm5 := Vec5 (Fin 5)

private def vecNAt (u : Vec5 ℕ) : Fin 5 → ℕ
  | 0 => u.1
  | 1 => u.2.1
  | 2 => u.2.2.1
  | 3 => u.2.2.2.1
  | 4 => u.2.2.2.2

private def vecZAt (w : Vec5 ℤ) : ℕ → ℤ
  | 0 => w.1
  | 1 => w.2.1
  | 2 => w.2.2.1
  | 3 => w.2.2.2.1
  | 4 => w.2.2.2.2
  | _ => 0

private def dot5 (e : Fin 5 → ℕ) (w : Vec5 ℤ) : ℤ :=
  (e 0 : ℤ) * w.1 + (e 1 : ℤ) * w.2.1 + (e 2 : ℤ) * w.2.2.1 +
    (e 3 : ℤ) * w.2.2.2.1 + (e 4 : ℤ) * w.2.2.2.2

private def checkWeightsArcs5 (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (W : List (Vec5 ℤ)) : Bool :=
  W.all fun w ↦ L.all fun e ↦
    decide (vecZAt w e.1.1 + vecZAt w e.1.2 = vecZAt w e.2.1 + vecZAt w e.2.2)

private def unitVec5 : ℕ → Vec5 ℕ
  | 0 => (1, 0, 0, 0, 0)
  | 1 => (0, 1, 0, 0, 0)
  | 2 => (0, 0, 1, 0, 0)
  | 3 => (0, 0, 0, 1, 0)
  | 4 => (0, 0, 0, 0, 1)
  | _ => (0, 0, 0, 0, 0)

private def addVec5 (a b : Vec5 ℕ) : Vec5 ℕ :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2 + b.2.2.2.2)

private def arcVec (x y : ℕ) : Vec5 ℕ := addVec5 (unitVec5 x) (unitVec5 y)

private def divides5 (u a : Vec5 ℕ) : Bool :=
  decide (u.1 ≤ a.1 ∧ u.2.1 ≤ a.2.1 ∧ u.2.2.1 ≤ a.2.2.1 ∧
    u.2.2.2.1 ≤ a.2.2.2.1 ∧ u.2.2.2.2 ≤ a.2.2.2.2)

private def rewrite5 (a u v : Vec5 ℕ) : Vec5 ℕ :=
  (a.1 - u.1 + v.1, a.2.1 - u.2.1 + v.2.1, a.2.2.1 - u.2.2.1 + v.2.2.1,
    a.2.2.2.1 - u.2.2.2.1 + v.2.2.2.1, a.2.2.2.2 - u.2.2.2.2 + v.2.2.2.2)

private def isArcStep5 (e : (ℕ × ℕ) × (ℕ × ℕ)) (a b : Vec5 ℕ) : Bool :=
  decide (e.1.1 < 5 ∧ e.1.2 < 5 ∧ e.2.1 < 5 ∧ e.2.2 < 5) &&
    let u := arcVec e.1.1 e.1.2
    let v := arcVec e.2.1 e.2.2
    (divides5 u a && decide (rewrite5 a u v = b)) ||
      (divides5 v a && decide (rewrite5 a v u = b))

private def isOneStep5 (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (a b : Vec5 ℕ) : Bool :=
  L.any fun e ↦ isArcStep5 e a b

private def isChain5 (L : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    Vec5 ℕ → Vec5 ℕ → List (Vec5 ℕ) → Bool
  | u, v, [] => decide (u = v)
  | u, v, w :: rest => isOneStep5 L u w && isChain5 L w v rest

private def toTuple5 (p : Perm5) (e : Fin 5 → ℕ) : Vec5 ℕ :=
  (e p.1, e p.2.1, e p.2.2.1, e p.2.2.2.1, e p.2.2.2.2)

private def permVec5 (p : Perm5) (u : Vec5 ℕ) : Vec5 ℕ :=
  toTuple5 p (vecNAt u)

private def lexLtTuple5 (a b : Vec5 ℕ) : Bool :=
  if a.1 < b.1 then true else if b.1 < a.1 then false else
  if a.2.1 < b.2.1 then true else if b.2.1 < a.2.1 then false else
  if a.2.2.1 < b.2.2.1 then true else if b.2.2.1 < a.2.2.1 then false else
  if a.2.2.2.1 < b.2.2.2.1 then true else if b.2.2.2.1 < a.2.2.2.1 then false else
  decide (a.2.2.2.2 < b.2.2.2.2)

private def checkRules5 (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (p : Perm5)
    (G : List (Vec5 ℕ × Vec5 ℕ × List (Vec5 ℕ))) : Bool :=
  G.all fun r ↦ lexLtTuple5 (permVec5 p r.2.1) (permVec5 p r.1) && isChain5 L r.1 r.2.1 r.2.2

private def Lt5 : Vec5 ℕ → Vec5 ℕ → Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))))

private lemma wf_lt5 : WellFounded Lt5 :=
  Nat.lt_wfRel.wf.prod_lex <| Nat.lt_wfRel.wf.prod_lex <| Nat.lt_wfRel.wf.prod_lex <|
    Nat.lt_wfRel.wf.prod_lex Nat.lt_wfRel.wf

private def cLT (u x : ℕ) : Prop :=
  match u with
  | 0 => False
  | n + 1 => x ≤ n

private lemma cLT_zero (x : ℕ) : cLT 0 x = False := rfl
private lemma cLT_one (x : ℕ) : cLT 1 x = (x ≤ 0) := rfl
private lemma cLT_two (x : ℕ) : cLT 2 x = (x ≤ 1) := rfl
private lemma cLT_three (x : ℕ) : cLT 3 x = (x ≤ 2) := rfl

private lemma not_le_iff_cLT (u x : ℕ) : ¬ (u ≤ x) ↔ cLT u x := by
  cases u with
  | zero => simp [cLT]
  | succ n => simp [cLT]

private def NotDiv5 (u : Vec5 ℕ) (e : Fin 5 → ℕ) : Prop :=
  cLT u.1 (e 0) ∨ cLT u.2.1 (e 1) ∨ cLT u.2.2.1 (e 2) ∨
    cLT u.2.2.2.1 (e 3) ∨ cLT u.2.2.2.2 (e 4)

private lemma not_divides_iff_notDiv5 (u : Vec5 ℕ) (e : Fin 5 → ℕ) :
    ¬ (u.1 ≤ e 0 ∧ u.2.1 ≤ e 1 ∧ u.2.2.1 ≤ e 2 ∧
        u.2.2.2.1 ≤ e 3 ∧ u.2.2.2.2 ≤ e 4) ↔ NotDiv5 u e := by
  simp only [not_and_or, not_le_iff_cLT, NotDiv5]

private def AllIrred (e : Fin 5 → ℕ) :
    List (Vec5 ℕ × Vec5 ℕ × List (Vec5 ℕ)) → Prop
  | [] => True
  | r :: rs => NotDiv5 r.1 e ∧ AllIrred e rs

private def AllDotEq (e f : Fin 5 → ℕ) : List (Vec5 ℤ) → Prop
  | [] => True
  | w :: ws => dot5 e w = dot5 f w ∧ AllDotEq e f ws

private lemma fun5_eq {e f : Fin 5 → ℕ}
    (h : e 0 = f 0 ∧ e 1 = f 1 ∧ e 2 = f 2 ∧ e 3 = f 3 ∧ e 4 = f 4) : e = f := by
  rcases h with ⟨h0, h1, h2, h3, h4⟩
  ext j
  fin_cases j <;> assumption

private lemma cancel_and_powerCancel_of_inj_hom {n : ℕ} {I : Interaction (Fin n)} {K : Type*}
    (φ : interactionSemigroup I →ₙ* Multiplicative (K → ℤ))
    (hφ : Function.Injective φ) :
    IsCancelMul (interactionSemigroup I) ∧ IsPowerCancellative (interactionSemigroup I) := by
  refine ⟨{ mul_left_cancel := fun a b c h ↦ hφ <| mul_left_cancel <| by
              have hm := congrArg φ h; rwa [map_mul, map_mul] at hm
            mul_right_cancel := fun a b c h ↦ hφ <| mul_right_cancel <| by
              have hm := congrArg φ h; rwa [map_mul, map_mul] at hm },
    fun a b m h ↦ hφ <| Multiplicative.toAdd.injective <| funext fun k ↦ ?_⟩
  have hm := congrArg (fun z ↦ Multiplicative.toAdd (φ z) k) h
  rw [Semigroup.map_ppow, Semigroup.map_ppow, Semigroup.ppow_eq_pow, Semigroup.ppow_eq_pow,
    toAdd_pow, toAdd_pow, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul] at hm
  exact Int.eq_of_mul_eq_mul_left (Int.natCast_ne_zero.mpr m.ne_zero) hm

private lemma vecNAt_unitVec5 (x t : Fin 5) :
    vecNAt (unitVec5 x.1) t = if t = x then 1 else 0 := by
  fin_cases x <;> fin_cases t <;> rfl

private lemma vecNAt_addVec5 (a b : Vec5 ℕ) (t : Fin 5) :
    vecNAt (addVec5 a b) t = vecNAt a t + vecNAt b t := by
  fin_cases t <;> rfl

private lemma vecNAt_rewrite5 (a u v : Vec5 ℕ) (t : Fin 5) :
    vecNAt (rewrite5 a u v) t = vecNAt a t - vecNAt u t + vecNAt v t := by
  fin_cases t <;> rfl

private lemma divides5_iff {u a : Vec5 ℕ} :
    divides5 u a = true ↔ ∀ t : Fin 5, vecNAt u t ≤ vecNAt a t := by
  simp only [divides5, decide_eq_true_eq]
  refine ⟨fun ⟨h0, h1, h2, h3, h4⟩ t ↦ ?_, fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4⟩⟩
  fin_cases t <;> assumption

private def gen5 (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (i : Fin 5) :
    interactionSemigroup (ofArcList 5 L) :=
  PresentedSemigroup.of (interactionRels (ofArcList 5 L)) i

private def expMul {M : Type*} [Semigroup M] (g : Fin 5 → M) (e : Fin 5 → ℕ) : WithOne M :=
  (g 0 : WithOne M) ^ e 0 * (g 1 : WithOne M) ^ e 1 * (g 2 : WithOne M) ^ e 2 *
    (g 3 : WithOne M) ^ e 3 * (g 4 : WithOne M) ^ e 4

private lemma expMul_add {M : Type*} [CommSemigroup M] (g : Fin 5 → M) (a b : Fin 5 → ℕ) :
    expMul g (fun j ↦ a j + b j) = expMul g a * expMul g b := by
  simp only [expMul, pow_add]
  ac_rfl

private lemma expMul_single {M : Type*} [CommSemigroup M] (g : Fin 5 → M) (i : Fin 5) :
    expMul g (fun j ↦ if j = i then 1 else 0) = (g i : WithOne M) := by
  fin_cases i <;> simp [expMul]

private lemma exists_expMul (L : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (hexch : (ofArcList 5 L).IsExchangeable)
    (x : interactionSemigroup (ofArcList 5 L)) :
    ∃ e : Fin 5 → ℕ, (x : WithOne (interactionSemigroup (ofArcList 5 L))) =
      expMul (gen5 L) e := by
  let _ : CommSemigroup (interactionSemigroup (ofArcList 5 L)) :=
    commSemigroupOfExchangeable hexch
  induction x using PresentedSemigroup.inductionOn with | h w =>
  induction w using FreeSemigroup.recOnMul with
  | ih1 i => exact ⟨fun j ↦ if j = i then 1 else 0, (expMul_single (gen5 L) i).symm⟩
  | ih2 i w _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨fun j ↦ (if j = i then 1 else 0) + e j, ?_⟩
    rw [expMul_add, expMul_single, ← he, map_mul, PresentedSemigroup.mk_of, WithOne.coe_mul]
    rfl

private lemma expMul_arcVec {L : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hexch : (ofArcList 5 L).IsExchangeable) (x y : Fin 5) :
    expMul (gen5 L) (vecNAt (arcVec x.1 y.1)) =
      ((gen5 L x * gen5 L y : interactionSemigroup (ofArcList 5 L)) : WithOne _) := by
  let _ : CommSemigroup (interactionSemigroup (ofArcList 5 L)) :=
    commSemigroupOfExchangeable hexch
  have hfn : vecNAt (arcVec x.1 y.1) =
      fun t ↦ (if t = x then 1 else 0) + (if t = y then 1 else 0) := by
    funext t
    rw [arcVec, vecNAt_addVec5, vecNAt_unitVec5, vecNAt_unitVec5]
  rw [hfn, expMul_add, expMul_single, expMul_single, WithOne.coe_mul]

private lemma gen5_arc_eq {L : List ((ℕ × ℕ) × (ℕ × ℕ))} {x y z w : Fin 5}
    (hmem : ((x.1, y.1), (z.1, w.1)) ∈ L) :
    gen5 L x * gen5 L y = gen5 L z * gen5 L w := by
  by_cases heq : (x, y) = (z, w)
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
  · exact PresentedSemigroup.mk_eq_mk_of_mem <| mem_interactionRels_iff.mpr
      ⟨x, y, z, w, (ofArcList_adj 5 L (x, y) (z, w)).mpr ⟨heq, Or.inl hmem⟩, rfl⟩

private lemma isOneStep5_sound {L : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hexch : (ofArcList 5 L).IsExchangeable) {a b : Vec5 ℕ}
    (h : isOneStep5 L a b = true) :
    expMul (gen5 L) (vecNAt a) = expMul (gen5 L) (vecNAt b) := by
  let _ : CommSemigroup (interactionSemigroup (ofArcList 5 L)) :=
    commSemigroupOfExchangeable hexch
  simp only [isOneStep5, isArcStep5, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨e11, e12⟩, ⟨e21, e22⟩⟩, heL, ⟨h1, h2, h3, h4⟩, ⟨hdiv, rfl⟩ | ⟨hdiv, rfl⟩⟩ := h
  · let x : Fin 5 := ⟨e11, h1⟩
    let y : Fin 5 := ⟨e12, h2⟩
    let z : Fin 5 := ⟨e21, h3⟩
    let w : Fin 5 := ⟨e22, h4⟩
    have huv : expMul (gen5 L) (vecNAt (arcVec e11 e12)) =
        expMul (gen5 L) (vecNAt (arcVec e21 e22)) := by
      rw [expMul_arcVec hexch x y, expMul_arcVec hexch z w,
        gen5_arc_eq (x := x) (y := y) (z := z) (w := w) heL]
    have ha : vecNAt a = fun t ↦ (vecNAt a t - vecNAt (arcVec e11 e12) t) +
        vecNAt (arcVec e11 e12) t :=
      funext fun t ↦ (Nat.sub_add_cancel (divides5_iff.mp hdiv t)).symm
    have hb : vecNAt (rewrite5 a (arcVec e11 e12) (arcVec e21 e22)) =
        fun t ↦ (vecNAt a t - vecNAt (arcVec e11 e12) t) + vecNAt (arcVec e21 e22) t :=
      funext fun t ↦ vecNAt_rewrite5 _ _ _ t
    conv_lhs => rw [ha]
    rw [hb, expMul_add, expMul_add, huv]
  · let x : Fin 5 := ⟨e11, h1⟩
    let y : Fin 5 := ⟨e12, h2⟩
    let z : Fin 5 := ⟨e21, h3⟩
    let w : Fin 5 := ⟨e22, h4⟩
    have huv : expMul (gen5 L) (vecNAt (arcVec e21 e22)) =
        expMul (gen5 L) (vecNAt (arcVec e11 e12)) := by
      rw [expMul_arcVec hexch z w, expMul_arcVec hexch x y,
        ← gen5_arc_eq (x := x) (y := y) (z := z) (w := w) heL]
    have ha : vecNAt a = fun t ↦ (vecNAt a t - vecNAt (arcVec e21 e22) t) +
        vecNAt (arcVec e21 e22) t :=
      funext fun t ↦ (Nat.sub_add_cancel (divides5_iff.mp hdiv t)).symm
    have hb : vecNAt (rewrite5 a (arcVec e21 e22) (arcVec e11 e12)) =
        fun t ↦ (vecNAt a t - vecNAt (arcVec e21 e22) t) + vecNAt (arcVec e11 e12) t :=
      funext fun t ↦ vecNAt_rewrite5 _ _ _ t
    conv_lhs => rw [ha]
    rw [hb, expMul_add, expMul_add, huv]

private lemma isChain5_sound {L : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hexch : (ofArcList 5 L).IsExchangeable) :
    ∀ (u v : Vec5 ℕ) (ch : List (Vec5 ℕ)),
      isChain5 L u v ch = true →
      expMul (gen5 L) (vecNAt u) = expMul (gen5 L) (vecNAt v)
  | u, v, [], h => by
    simp only [isChain5, decide_eq_true_eq] at h
    rw [h]
  | u, v, w :: rest, h => by
    simp only [isChain5, Bool.and_eq_true] at h
    exact (isOneStep5_sound hexch h.1).trans (isChain5_sound hexch w v rest h.2)

private lemma lt5_step {p : Perm5} {u v : Vec5 ℕ} {e : Fin 5 → ℕ}
    (hdiv : ∀ j : Fin 5, vecNAt u j ≤ e j)
    (hlex : lexLtTuple5 (permVec5 p v) (permVec5 p u) = true) :
    Lt5 (toTuple5 p fun j ↦ e j - vecNAt u j + vecNAt v j) (toTuple5 p e) := by
  have h0 := hdiv p.1
  have h1 := hdiv p.2.1
  have h2 := hdiv p.2.2.1
  have h3 := hdiv p.2.2.2.1
  have h4 := hdiv p.2.2.2.2
  dsimp only [lexLtTuple5, permVec5, toTuple5] at hlex
  dsimp only [Lt5, toTuple5]
  by_cases c0 : vecNAt v p.1 < vecNAt u p.1
  · exact Prod.Lex.left _ _ (by omega)
  · by_cases c0' : vecNAt u p.1 < vecNAt v p.1
    · simp [c0, c0'] at hlex
    · rw [show e p.1 - vecNAt u p.1 + vecNAt v p.1 = e p.1 by omega]
      refine Prod.Lex.right _ ?_
      by_cases c1 : vecNAt v p.2.1 < vecNAt u p.2.1
      · exact Prod.Lex.left _ _ (by omega)
      · by_cases c1' : vecNAt u p.2.1 < vecNAt v p.2.1
        · simp [c0, c0', c1, c1'] at hlex
        · rw [show e p.2.1 - vecNAt u p.2.1 + vecNAt v p.2.1 = e p.2.1 by omega]
          refine Prod.Lex.right _ ?_
          by_cases c2 : vecNAt v p.2.2.1 < vecNAt u p.2.2.1
          · exact Prod.Lex.left _ _ (by omega)
          · by_cases c2' : vecNAt u p.2.2.1 < vecNAt v p.2.2.1
            · simp [c0, c0', c1, c1', c2, c2'] at hlex
            · rw [show e p.2.2.1 - vecNAt u p.2.2.1 + vecNAt v p.2.2.1 = e p.2.2.1 by omega]
              refine Prod.Lex.right _ ?_
              by_cases c3 : vecNAt v p.2.2.2.1 < vecNAt u p.2.2.2.1
              · exact Prod.Lex.left _ _ (by omega)
              · by_cases c3' : vecNAt u p.2.2.2.1 < vecNAt v p.2.2.2.1
                · simp [c0, c0', c1, c1', c2, c2', c3, c3'] at hlex
                · rw [show e p.2.2.2.1 - vecNAt u p.2.2.2.1 + vecNAt v p.2.2.2.1 =
                      e p.2.2.2.1 by omega]
                  refine Prod.Lex.right _ ?_
                  by_cases c4 : vecNAt v p.2.2.2.2 < vecNAt u p.2.2.2.2
                  · omega
                  · simp [c0, c0', c1, c1', c2, c2', c3, c3', c4] at hlex

private def weightHom (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (W : List (Vec5 ℤ))
    (hW : checkWeightsArcs5 L W = true) :
    interactionSemigroup (ofArcList 5 L) →ₙ* Multiplicative (Fin W.length → ℤ) :=
  PresentedSemigroup.lift
    (fun i ↦ Multiplicative.ofAdd (fun r : Fin W.length ↦ vecZAt W[r] i.1))
    (by
      rintro _ _ huv
      obtain ⟨i, j, k, l, hadj, hEq⟩ := mem_interactionRels_iff.mp huv
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      rw [ofArcList_adj] at hadj
      simp only [map_mul, FreeSemigroup.lift_of, ← ofAdd_add]
      congr 1; funext r
      have hL := List.all_eq_true.mp (List.all_eq_true.mp hW W[r] (List.getElem_mem r.2))
      rcases hadj.2 with hm | hm
      · exact decide_eq_true_eq.mp (hL _ hm)
      · exact (decide_eq_true_eq.mp (hL _ hm)).symm)

private def liftWithOne {α M : Type*} [Mul α] [Monoid M] (f : α →ₙ* M) : WithOne α →* M where
  toFun := WithOne.recOneCoe 1 f
  map_one' := rfl
  map_mul' x y := by
    cases x with
    | one => simp
    | coe a => cases y with | one => simp | coe b => simp [← WithOne.coe_mul]

private lemma liftWithOne_coe {α M : Type*} [Mul α] [Monoid M] (f : α →ₙ* M) (a : α) :
    liftWithOne f (a : WithOne α) = f a := rfl

private lemma toAdd_lift_weightHom_expMul {L : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hexch : (ofArcList 5 L).IsExchangeable) {W : List (Vec5 ℤ)}
    (hW : checkWeightsArcs5 L W = true) (e : Fin 5 → ℕ) {r : ℕ} (hr : r < W.length) :
    Multiplicative.toAdd (liftWithOne (weightHom L W hW) (expMul (gen5 L) e)) ⟨r, hr⟩ =
      dot5 e W[r] := by
  let _ : CommSemigroup (interactionSemigroup (ofArcList 5 L)) :=
    commSemigroupOfExchangeable hexch
  have hof (i : Fin 5) :
      Multiplicative.toAdd (liftWithOne (weightHom L W hW) (gen5 L i : WithOne _)) ⟨r, hr⟩ =
        vecZAt W[r] i.1 := by
    rw [liftWithOne_coe, gen5, weightHom, PresentedSemigroup.lift_of]
    rfl
  simp only [expMul, map_mul, map_pow, toAdd_mul, toAdd_pow, Pi.add_apply, Pi.smul_apply]
  rw [hof 0, hof 1, hof 2, hof 3, hof 4]
  simp only [nsmul_eq_mul]
  rfl

private lemma forall_mem_iff_allIrred {e : Fin 5 → ℕ} :
    ∀ G : List (Vec5 ℕ × Vec5 ℕ × List (Vec5 ℕ)),
      (∀ r ∈ G, ¬ (r.1.1 ≤ e 0 ∧ r.1.2.1 ≤ e 1 ∧ r.1.2.2.1 ≤ e 2 ∧
        r.1.2.2.2.1 ≤ e 3 ∧ r.1.2.2.2.2 ≤ e 4)) ↔ AllIrred e G
  | [] => by simp [AllIrred]
  | r :: rs => by
    simp only [AllIrred, List.mem_cons, forall_eq_or_imp]
    rw [not_divides_iff_notDiv5, forall_mem_iff_allIrred rs]

private lemma forall_mem_iff_allDotEq {e f : Fin 5 → ℕ} :
    ∀ W : List (Vec5 ℤ), (∀ w ∈ W, dot5 e w = dot5 f w) ↔ AllDotEq e f W
  | [] => by simp [AllDotEq]
  | w :: ws => by
    simp only [AllDotEq, List.mem_cons, forall_eq_or_imp, forall_mem_iff_allDotEq ws]

private lemma isIrreduciblyQuantified_of_cert {I : Interaction (Fin 5)}
    {L : List ((ℕ × ℕ) × (ℕ × ℕ))} (hI : I = ofArcList 5 L)
    (hsep : I.IsSeparable) (hexch : I.IsExchangeable)
    (W : List (Vec5 ℤ)) (p : Perm5) (G : List (Vec5 ℕ × Vec5 ℕ × List (Vec5 ℕ)))
    (hW : checkWeightsArcs5 L W = true) (hG : checkRules5 L p G = true)
    (hirred_inj : ∀ e f : Fin 5 → ℕ, AllIrred e G → AllIrred f G → AllDotEq e f W → e = f) :
    I.IsIrreduciblyQuantified := by
  subst hI
  let _ : CommSemigroup (interactionSemigroup (ofArcList 5 L)) :=
    commSemigroupOfExchangeable hexch
  have hred : ∀ e : Fin 5 → ℕ, ∃ e' : Fin 5 → ℕ,
      expMul (gen5 L) e = expMul (gen5 L) e' ∧ AllIrred e' G := by
    intro e
    induction e using (InvImage.wf (toTuple5 p) wf_lt5).induction with
    | h e ih =>
      by_cases hirr : ∀ r ∈ G, ¬ (r.1.1 ≤ e 0 ∧ r.1.2.1 ≤ e 1 ∧ r.1.2.2.1 ≤ e 2 ∧
          r.1.2.2.2.1 ≤ e 3 ∧ r.1.2.2.2.2 ≤ e 4)
      · exact ⟨e, rfl, (forall_mem_iff_allIrred G).mp hirr⟩
      · push Not at hirr
        obtain ⟨⟨u, v, ch⟩, hrG, hdiv⟩ := hirr
        have hdiv' : ∀ j : Fin 5, vecNAt u j ≤ e j := by
          intro j; fin_cases j <;> simp only [vecNAt] <;> tauto
        have hrCheck := List.all_eq_true.mp hG (u, v, ch) hrG
        simp only [Bool.and_eq_true] at hrCheck
        let e' : Fin 5 → ℕ := fun j ↦ e j - vecNAt u j + vecNAt v j
        obtain ⟨e'', heq'', hirr''⟩ := ih e' (lt5_step hdiv' hrCheck.1)
        have he_eq : e = fun j ↦ (e j - vecNAt u j) + vecNAt u j :=
          funext fun j ↦ (Nat.sub_add_cancel (hdiv' j)).symm
        have he'_eq : e' = fun j ↦ (e j - vecNAt u j) + vecNAt v j := rfl
        have hmul_uv : expMul (gen5 L) (vecNAt u) = expMul (gen5 L) (vecNAt v) :=
          isChain5_sound hexch u v ch hrCheck.2
        have hmul_e : expMul (gen5 L) e = expMul (gen5 L) e' := by
          conv_lhs => rw [he_eq]
          rw [he'_eq, expMul_add, expMul_add, hmul_uv]
        exact ⟨e'', hmul_e.trans heq'', hirr''⟩
  have hinj : Function.Injective (weightHom L W hW) := by
    intro x y hxy
    obtain ⟨ex, hx⟩ := exists_expMul L hexch x
    obtain ⟨ey, hy⟩ := exists_expMul L hexch y
    obtain ⟨ex', hex', hix⟩ := hred ex
    obtain ⟨ey', hey', hiy⟩ := hred ey
    have hw : AllDotEq ex' ey' W := (forall_mem_iff_allDotEq W).mp fun w hwmem ↦ by
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hwmem
      rw [← toAdd_lift_weightHom_expMul hexch hW ex' hr,
        ← toAdd_lift_weightHom_expMul hexch hW ey' hr, ← hex', ← hey', ← hx, ← hy]
      change Multiplicative.toAdd (weightHom L W hW x) ⟨r, hr⟩ =
        Multiplicative.toAdd (weightHom L W hW y) ⟨r, hr⟩
      rw [hxy]
    have heq : ex' = ey' := hirred_inj ex' ey' hix hiy hw
    exact WithOne.coe_injective (hx.trans (hex'.trans (heq ▸ hey'.symm.trans hy.symm)))
  rw [isIrreduciblyQuantified_iff_cancel_and_powerCancel hsep hexch]
  exact cancel_and_powerCancel_of_inj_hom (weightHom L W hW) hinj

/-! ### 2. Irreducible Quantification for Figure 2 `(A)`–`(C)` and `(E)`–`(S)` -/

/-- `interactionA` is irreducibly quantified (`irrq.tex:3-51`). -/
theorem interactionA_isIrreduciblyQuantified : interactionA.IsIrreduciblyQuantified := by
  refine isIrreduciblyQuantified_of_cert interactionA_def
    interactionA_isSeparable interactionA_isExchangeable
    [(1, 0, 0, 0, 0), (0, 1, 0, 0, 0), (0, 0, 1, 0, 0), (0, 0, 0, 1, 0), (0, 0, 0, 0, 1)]
    (0, 1, 2, 3, 4) []
    (by rw [interactionAArcs_def]; decide) (by decide) fun e f he hf hw ↦ by
      simp only [AllIrred, and_true, AllDotEq, dot5] at he hf hw
      exact fun5_eq (by omega)

/-- `interactionB` is irreducibly quantified (`irrq.tex:53-102`). -/
theorem interactionB_isIrreduciblyQuantified : interactionB.IsIrreduciblyQuantified := by
  refine isIrreduciblyQuantified_of_cert interactionB_def
    interactionB_isSeparable interactionB_isExchangeable
    [(1, 1, 1, 1, 1), (1, 2, 0, 0, 0), (1, 0, 2, 0, 0), (0, 0, 0, 1, 0), (0, 0, 0, 0, 1)]
    (0, 1, 2, 3, 4) [((2, 0, 0, 0, 0), (0, 1, 1, 0, 0), [(0, 1, 1, 0, 0)])]
    (by rw [interactionBArcs_def]; decide) (by decide) fun e f he hf hw ↦ by
      simp only [AllIrred, NotDiv5, cLT_zero, cLT_two, or_false, and_true,
        AllDotEq, dot5] at he hf hw
      exact fun5_eq (by omega)

/-- `interactionC` is irreducibly quantified (`irrq.tex:104-154`). -/
theorem interactionC_isIrreduciblyQuantified : interactionC.IsIrreduciblyQuantified := by
  refine isIrreduciblyQuantified_of_cert interactionC_def
    interactionC_isSeparable interactionC_isExchangeable
    [(1, 1, 1, 1, 1), (0, -1, 1, 0, 0), (1, 2, 0, 2, 0), (1, 2, 0, 0, 2)]
    (0, 3, 1, 2, 4)
    [((2, 0, 0, 0, 0), (0, 1, 1, 0, 0), [(0, 1, 1, 0, 0)]),
     ((0, 0, 0, 1, 1), (0, 1, 1, 0, 0), [(0, 1, 1, 0, 0)])]
    (by rw [interactionCArcs_def]; decide) (by decide) fun e f he hf hw ↦ by
      simp only [AllIrred, NotDiv5, cLT_zero, cLT_one, cLT_two, false_or, or_false,
        and_true, AllDotEq, dot5] at he hf hw
      exact fun5_eq (by omega)

/-- `interactionE` is irreducibly quantified (`irrq.tex:213-265`). -/
theorem interactionE_isIrreduciblyQuantified : interactionE.IsIrreduciblyQuantified := by
  refine isIrreduciblyQuantified_of_cert interactionE_def
    interactionE_isSeparable interactionE_isExchangeable
    [(1, 1, 1, 1, 1), (3, 4, 2, 6, 0), (3, 2, 4, 0, 6)]
    (0, 3, 1, 2, 4)
    [((2, 0, 0, 0, 0), (0, 1, 1, 0, 0), [(0, 1, 1, 0, 0)]),
     ((0, 0, 1, 1, 0), (0, 2, 0, 0, 0), [(0, 2, 0, 0, 0)]),
     ((0, 0, 0, 1, 1), (0, 1, 1, 0, 0), [(0, 1, 1, 0, 0)]),
     ((0, 1, 0, 0, 1), (0, 0, 2, 0, 0), [(0, 0, 2, 0, 0)])]
    (by rw [interactionEArcs_def]; decide) (by decide) fun e f he hf hw ↦ by
      simp only [AllIrred, NotDiv5, cLT_zero, cLT_one, cLT_two, false_or, or_false,
        and_true, AllDotEq, dot5] at he hf hw
      exact fun5_eq (by omega)

/-- `interactionF` is irreducibly quantified (`irrq.tex:267-318`). -/
theorem interactionF_isIrreduciblyQuantified : interactionF.IsIrreduciblyQuantified := by
  refine isIrreduciblyQuantified_of_cert interactionF_def
    interactionF_isSeparable interactionF_isExchangeable
    [(1, 1, 1, 1, 1), (2, 1, 3, 0, 0), (1, 2, 0, 3, 0), (0, 0, 0, 0, 1)]
    (2, 0, 1, 3, 4)
    [((0, 1, 1, 0, 0), (2, 0, 0, 0, 0), [(2, 0, 0, 0, 0)]),
     ((0, 0, 1, 1, 0), (1, 1, 0, 0, 0), [(1, 1, 0, 0, 0)]),
     ((1, 0, 0, 1, 0), (0, 2, 0, 0, 0), [(0, 2, 0, 0, 0)])]
    (by rw [interactionFArcs_def]; decide) (by decide) fun e f he hf hw ↦ by
      simp only [AllIrred, NotDiv5, cLT_zero, cLT_one, false_or, or_false,
        and_true, AllDotEq, dot5] at he hf hw
      exact fun5_eq (by omega)

private lemma g_cases {e : Fin 5 → ℕ}
    (h03 : e 0 ≤ 0 ∨ e 3 ≤ 0) (h23 : e 2 ≤ 0 ∨ e 3 ≤ 0)
    (h34 : e 3 ≤ 0 ∨ e 4 ≤ 0) (h14 : e 1 ≤ 0 ∨ e 4 ≤ 0) :
    (e 3 = 0 ∧ e 4 = 0) ∨ (e 3 = 0 ∧ e 1 = 0) ∨ (e 0 = 0 ∧ e 2 = 0 ∧ e 4 = 0) := by
  rcases h34 with h3 | h4
  · rcases h14 with h1 | h4
    · exact Or.inr (Or.inl ⟨Nat.le_zero.mp h3, Nat.le_zero.mp h1⟩)
    · exact Or.inl ⟨Nat.le_zero.mp h3, Nat.le_zero.mp h4⟩
  · rcases h03 with h0 | h3
    · rcases h23 with h2 | h3
      · exact Or.inr (Or.inr ⟨Nat.le_zero.mp h0, Nat.le_zero.mp h2, Nat.le_zero.mp h4⟩)
      · rcases h14 with h1 | h4'
        · exact Or.inr (Or.inl ⟨Nat.le_zero.mp h3, Nat.le_zero.mp h1⟩)
        · exact Or.inl ⟨Nat.le_zero.mp h3, Nat.le_zero.mp h4'⟩
    · rcases h14 with h1 | h4'
      · exact Or.inr (Or.inl ⟨Nat.le_zero.mp h3, Nat.le_zero.mp h1⟩)
      · exact Or.inl ⟨Nat.le_zero.mp h3, Nat.le_zero.mp h4'⟩

private lemma g_irred_inj (e f : Fin 5 → ℕ)
    (he : AllIrred e [((1, 0, 0, 1, 0), (0, 2, 0, 0, 0), [(0, 2, 0, 0, 0)]),
      ((0, 0, 1, 1, 0), (1, 1, 0, 0, 0), [(1, 1, 0, 0, 0)]),
      ((0, 0, 0, 1, 1), (1, 0, 1, 0, 0), [(1, 0, 1, 0, 0)]),
      ((2, 0, 0, 0, 0), (0, 1, 1, 0, 0), [(0, 1, 1, 0, 0)]),
      ((0, 1, 0, 0, 1), (0, 0, 2, 0, 0), [(0, 0, 2, 0, 0)])])
    (hf : AllIrred f [((1, 0, 0, 1, 0), (0, 2, 0, 0, 0), [(0, 2, 0, 0, 0)]),
      ((0, 0, 1, 1, 0), (1, 1, 0, 0, 0), [(1, 1, 0, 0, 0)]),
      ((0, 0, 0, 1, 1), (1, 0, 1, 0, 0), [(1, 0, 1, 0, 0)]),
      ((2, 0, 0, 0, 0), (0, 1, 1, 0, 0), [(0, 1, 1, 0, 0)]),
      ((0, 1, 0, 0, 1), (0, 0, 2, 0, 0), [(0, 0, 2, 0, 0)])])
    (hw : AllDotEq e f [(1, 1, 1, 1, 1), (3, 4, 2, 5, 0), (2, 1, 3, 0, 5)]) : e = f := by
  simp only [AllIrred, NotDiv5, cLT_zero, cLT_one, cLT_two, false_or, or_false,
    and_true, AllDotEq, dot5] at he hf hw
  rcases he with ⟨h03, h23, h34, h0, h14⟩
  rcases hf with ⟨g03, g23, g34, g0, g14⟩
  have hec := g_cases h03 h23 h34 h14
  have hfc := g_cases g03 g23 g34 g14
  clear h03 h23 h34 h14 g03 g23 g34 g14
  rcases hec with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;>
    rcases hfc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;>
    exact fun5_eq (by omega)

/-- `interactionG` is irreducibly quantified (`irrq.tex:320-373`). -/
theorem interactionG_isIrreduciblyQuantified : interactionG.IsIrreduciblyQuantified :=
  isIrreduciblyQuantified_of_cert interactionG_def
    interactionG_isSeparable interactionG_isExchangeable
    [(1, 1, 1, 1, 1), (3, 4, 2, 5, 0), (2, 1, 3, 0, 5)]
    (3, 0, 1, 2, 4)
    [((1, 0, 0, 1, 0), (0, 2, 0, 0, 0), [(0, 2, 0, 0, 0)]),
     ((0, 0, 1, 1, 0), (1, 1, 0, 0, 0), [(1, 1, 0, 0, 0)]),
     ((0, 0, 0, 1, 1), (1, 0, 1, 0, 0), [(1, 0, 1, 0, 0)]),
     ((2, 0, 0, 0, 0), (0, 1, 1, 0, 0), [(0, 1, 1, 0, 0)]),
     ((0, 1, 0, 0, 1), (0, 0, 2, 0, 0), [(0, 0, 2, 0, 0)])]
    (by rw [interactionGArcs_def]; decide) (by decide) g_irred_inj

/-- `interactionH` is irreducibly quantified (`irrq.tex:375-427`). -/
theorem interactionH_isIrreduciblyQuantified : interactionH.IsIrreduciblyQuantified := by
  refine isIrreduciblyQuantified_of_cert interactionH_def
    interactionH_isSeparable interactionH_isExchangeable
    [(1, 1, 1, 1, 1), (1, 3, -1, 5, 0), (4, 2, 6, 0, 5)]
    (3, 1, 4, 0, 2)
    [((1, 0, 0, 1, 0), (0, 2, 0, 0, 0), [(0, 2, 0, 0, 0)]),
     ((0, 0, 1, 1, 0), (1, 1, 0, 0, 0), [(1, 1, 0, 0, 0)]),
     ((0, 1, 1, 0, 0), (2, 0, 0, 0, 0), [(2, 0, 0, 0, 0)]),
     ((0, 0, 0, 0, 2), (1, 0, 1, 0, 0), [(1, 0, 1, 0, 0)])]
    (by rw [interactionHArcs_def]; decide) (by decide) fun e f he hf hw ↦ by
      simp only [AllIrred, NotDiv5, cLT_zero, cLT_one, cLT_two, false_or, or_false,
        and_true, AllDotEq, dot5] at he hf hw
      exact fun5_eq (by omega)

/-- `interactionI` is irreducibly quantified (`irrq.tex:429-481`). -/
theorem interactionI_isIrreduciblyQuantified : interactionI.IsIrreduciblyQuantified := by
  refine isIrreduciblyQuantified_of_cert interactionI_def
    interactionI_isSeparable interactionI_isExchangeable
    [(1, 1, 1, 1, 1), (4, 5, 3, 6, 0), (2, 1, 3, 0, 6)]
    (0, 1, 2, 3, 4)
    [((2, 0, 0, 0, 0), (0, 1, 1, 0, 0), [(0, 1, 1, 0, 0)]),
     ((1, 1, 0, 0, 0), (0, 0, 1, 1, 0), [(0, 0, 1, 1, 0)]),
     ((1, 0, 0, 1, 0), (0, 2, 0, 0, 0), [(0, 2, 0, 0, 0)]),
     ((0, 3, 0, 0, 0), (0, 0, 1, 2, 0), [(1, 1, 0, 1, 0), (0, 0, 1, 2, 0)]),
     ((0, 0, 2, 0, 0), (0, 0, 0, 1, 1), [(0, 0, 0, 1, 1)])]
    (by rw [interactionIArcs_def]; decide) (by decide) fun e f he hf hw ↦ by
      simp only [AllIrred, NotDiv5, cLT_zero, cLT_one, cLT_two, cLT_three,
        false_or, or_false, and_true, AllDotEq, dot5] at he hf hw
      by_cases he0 : e 0 = 0 <;> by_cases hf0 : f 0 = 0 <;> exact fun5_eq (by omega)

/-- `interactionJ` is irreducibly quantified (`irrq.tex:483-533`). -/
theorem interactionJ_isIrreduciblyQuantified : interactionJ.IsIrreduciblyQuantified := by
  refine isIrreduciblyQuantified_of_cert interactionJ_def
    interactionJ_isSeparable interactionJ_isExchangeable
    [(1, 1, 1, 1, 1), (1, -1, 3, 0, 0), (2, 4, 0, 3, 0), (0, 0, 0, 0, 1)]
    (2, 3, 0, 1, 4)
    [((0, 1, 1, 0, 0), (2, 0, 0, 0, 0), [(2, 0, 0, 0, 0)]),
     ((0, 0, 0, 2, 0), (1, 1, 0, 0, 0), [(1, 1, 0, 0, 0)])]
    (by rw [interactionJArcs_def]; decide) (by decide) fun e f he hf hw ↦ by
      simp only [AllIrred, NotDiv5, cLT_zero, cLT_one, cLT_two, false_or, or_false,
        and_true, AllDotEq, dot5] at he hf hw
      exact fun5_eq (by omega)

/-- `interactionK` is irreducibly quantified (`irrq.tex:535-586`). -/
theorem interactionK_isIrreduciblyQuantified : interactionK.IsIrreduciblyQuantified := by
  refine isIrreduciblyQuantified_of_cert interactionK_def
    interactionK_isSeparable interactionK_isExchangeable
    [(1, 1, 1, 1, 1), (-1, 3, -5, 1, 0), (2, -2, 6, 0, 1)]
    (2, 4, 3, 0, 1)
    [((0, 1, 1, 0, 0), (2, 0, 0, 0, 0), [(2, 0, 0, 0, 0)]),
     ((0, 0, 0, 0, 2), (1, 0, 0, 1, 0), [(1, 0, 0, 1, 0)]),
     ((0, 0, 0, 2, 0), (1, 1, 0, 0, 0), [(1, 1, 0, 0, 0)])]
    (by rw [interactionKArcs_def]; decide) (by decide) fun e f he hf hw ↦ by
      simp only [AllIrred, NotDiv5, cLT_zero, cLT_one, cLT_two, false_or, or_false,
        and_true, AllDotEq, dot5] at he hf hw
      exact fun5_eq (by omega)

/-- `interactionL` is irreducibly quantified (`irrq.tex:588-639`). -/
theorem interactionL_isIrreduciblyQuantified : interactionL.IsIrreduciblyQuantified := by
  refine isIrreduciblyQuantified_of_cert interactionL_def
    interactionL_isSeparable interactionL_isExchangeable
    [(1, 1, 1, 1, 1), (3, -1, 7, 1, 0), (-2, 2, -6, 0, 1)]
    (2, 4, 3, 0, 1)
    [((0, 1, 1, 0, 0), (2, 0, 0, 0, 0), [(2, 0, 0, 0, 0)]),
     ((0, 0, 0, 0, 2), (0, 1, 0, 1, 0), [(0, 1, 0, 1, 0)]),
     ((0, 0, 0, 2, 0), (1, 1, 0, 0, 0), [(1, 1, 0, 0, 0)])]
    (by rw [interactionLArcs_def]; decide) (by decide) fun e f he hf hw ↦ by
      simp only [AllIrred, NotDiv5, cLT_zero, cLT_one, cLT_two, false_or, or_false,
        and_true, AllDotEq, dot5] at he hf hw
      exact fun5_eq (by omega)

/-- `interactionM` is irreducibly quantified (`irrq.tex:641-692`). -/
theorem interactionM_isIrreduciblyQuantified : interactionM.IsIrreduciblyQuantified := by
  refine isIrreduciblyQuantified_of_cert interactionM_def
    interactionM_isSeparable interactionM_isExchangeable
    [(1, 1, 1, 1, 1), (1, 5, -3, 3, 0), (2, -2, 6, 0, 3)]
    (4, 2, 3, 0, 1)
    [((0, 0, 0, 0, 2), (0, 0, 1, 1, 0), [(0, 0, 1, 1, 0)]),
     ((0, 1, 1, 0, 0), (2, 0, 0, 0, 0), [(2, 0, 0, 0, 0)]),
     ((0, 0, 0, 2, 0), (1, 1, 0, 0, 0), [(1, 1, 0, 0, 0)])]
    (by rw [interactionMArcs_def]; decide) (by decide) fun e f he hf hw ↦ by
      simp only [AllIrred, NotDiv5, cLT_zero, cLT_one, cLT_two, false_or, or_false,
        and_true, AllDotEq, dot5] at he hf hw
      exact fun5_eq (by omega)

/-- `interactionN` is irreducibly quantified (`irrq.tex:694-744`). -/
theorem interactionN_isIrreduciblyQuantified : interactionN.IsIrreduciblyQuantified := by
  refine isIrreduciblyQuantified_of_cert interactionN_def
    interactionN_isSeparable interactionN_isExchangeable
    [(1, 1, 1, 1, 1), (1, -1, 3, 0, 0), (1, 2, 0, 3, 0), (1, 2, 0, 0, 3)]
    (2, 3, 0, 1, 4)
    [((0, 1, 1, 0, 0), (2, 0, 0, 0, 0), [(2, 0, 0, 0, 0)]),
     ((0, 0, 0, 1, 1), (1, 1, 0, 0, 0), [(1, 1, 0, 0, 0)])]
    (by rw [interactionNArcs_def]; decide) (by decide) fun e f he hf hw ↦ by
      simp only [AllIrred, NotDiv5, cLT_zero, cLT_one, false_or, or_false,
        and_true, AllDotEq, dot5] at he hf hw
      exact fun5_eq (by omega)

/-- `interactionO` is irreducibly quantified (`irrq.tex:746-797`). -/
theorem interactionO_isIrreduciblyQuantified : interactionO.IsIrreduciblyQuantified := by
  refine isIrreduciblyQuantified_of_cert interactionO_def
    interactionO_isSeparable interactionO_isExchangeable
    [(1, 1, 1, 1, 1), (1, 1, 1, 0, 0), (1, 2, 0, 1, 0), (-1, -2, 0, 0, 1)]
    (1, 0, 2, 3, 4)
    [((0, 1, 1, 0, 0), (2, 0, 0, 0, 0), [(2, 0, 0, 0, 0)]),
     ((0, 1, 0, 0, 1), (1, 0, 0, 1, 0), [(1, 0, 0, 1, 0)]),
     ((1, 0, 0, 0, 1), (0, 0, 1, 1, 0), [(0, 0, 1, 1, 0)])]
    (by rw [interactionOArcs_def]; decide) (by decide) fun e f he hf hw ↦ by
      simp only [AllIrred, NotDiv5, cLT_zero, cLT_one, false_or, or_false,
        and_true, AllDotEq, dot5] at he hf hw
      exact fun5_eq (by omega)

/-- `interactionP` is irreducibly quantified (`irrq.tex:799-849`). -/
theorem interactionP_isIrreduciblyQuantified : interactionP.IsIrreduciblyQuantified := by
  refine isIrreduciblyQuantified_of_cert interactionP_def
    interactionP_isSeparable interactionP_isExchangeable
    [(1, 1, 1, 1, 1), (0, -1, 1, 0, 0), (-1, -2, 0, 1, 0), (2, 4, 0, 0, 1)]
    (1, 0, 2, 3, 4)
    [((0, 1, 1, 0, 0), (2, 0, 0, 0, 0), [(2, 0, 0, 0, 0)]),
     ((1, 0, 0, 1, 0), (0, 0, 0, 0, 2), [(0, 0, 0, 0, 2)])]
    (by rw [interactionPArcs_def]; decide) (by decide) fun e f he hf hw ↦ by
      simp only [AllIrred, NotDiv5, cLT_zero, cLT_one, false_or, or_false,
        and_true, AllDotEq, dot5] at he hf hw
      exact fun5_eq (by omega)

/-- `interactionQ` is irreducibly quantified (`irrq.tex:851-901`). -/
theorem interactionQ_isIrreduciblyQuantified : interactionQ.IsIrreduciblyQuantified := by
  refine isIrreduciblyQuantified_of_cert interactionQ_def
    interactionQ_isSeparable interactionQ_isExchangeable
    [(1, 1, 1, 1, 1), (1, 1, 1, 0, 0), (-1, -2, 0, 2, 0), (1, 2, 0, 0, 2)]
    (0, 1, 2, 3, 4)
    [((2, 0, 0, 0, 0), (0, 1, 1, 0, 0), [(0, 1, 1, 0, 0)]),
     ((0, 1, 0, 1, 0), (0, 0, 1, 0, 1), [(0, 0, 1, 0, 1)])]
    (by rw [interactionQArcs_def]; decide) (by decide) fun e f he hf hw ↦ by
      simp only [AllIrred, NotDiv5, cLT_zero, cLT_one, cLT_two, false_or, or_false,
        and_true, AllDotEq, dot5] at he hf hw
      exact fun5_eq (by omega)

/-- `interactionR` is irreducibly quantified (`irrq.tex:903-953`). -/
theorem interactionR_isIrreduciblyQuantified : interactionR.IsIrreduciblyQuantified := by
  refine isIrreduciblyQuantified_of_cert interactionR_def
    interactionR_isSeparable interactionR_isExchangeable
    [(1, 1, 1, 1, 1), (1, 0, 2, 0, 0), (-1, -2, 0, 2, 0), (1, 2, 0, 0, 1)]
    (0, 1, 2, 3, 4)
    [((2, 0, 0, 0, 0), (0, 1, 1, 0, 0), [(0, 1, 1, 0, 0)]),
     ((0, 1, 0, 1, 0), (0, 0, 0, 0, 2), [(0, 0, 0, 0, 2)])]
    (by rw [interactionRArcs_def]; decide) (by decide) fun e f he hf hw ↦ by
      simp only [AllIrred, NotDiv5, cLT_zero, cLT_one, cLT_two, false_or, or_false,
        and_true, AllDotEq, dot5] at he hf hw
      exact fun5_eq (by omega)

/-- `interactionS` is irreducibly quantified (`irrq.tex:955-1004`). -/
theorem interactionS_isIrreduciblyQuantified : interactionS.IsIrreduciblyQuantified := by
  refine isIrreduciblyQuantified_of_cert interactionS_def
    interactionS_isSeparable interactionS_isExchangeable
    [(1, 1, 1, 1, 1), (-1, 1, 0, 0, 0), (1, 0, 1, 0, 0), (1, 0, 0, 1, 0), (0, 0, 0, 0, 1)]
    (0, 1, 2, 3, 4) [((1, 1, 0, 0, 0), (0, 0, 1, 1, 0), [(0, 0, 1, 1, 0)])]
    (by rw [interactionSArcs_def]; decide) (by decide) fun e f he hf hw ↦ by
      simp only [AllIrred, NotDiv5, cLT_zero, cLT_one, or_false, and_true,
        AllDotEq, dot5] at he hf hw
      exact fun5_eq (by omega)

/-! ### 3. Catalog-Wide Theorem for `figIrreqList` (`main.tex:682-685, 729-734`) -/

/-- Every interaction in `figIrreqList` is irreducibly quantified
(`fig:irreq`, `irrq.tex:1-1006`, `main.tex:682-685, 729-734`). -/
theorem forall_mem_figIrreqList_isIrreduciblyQuantified :
    ∀ J ∈ figIrreqList, J.IsIrreduciblyQuantified := by
  intro J hJ
  simp only [figIrreqList_def, List.mem_cons, List.not_mem_nil, or_false] at hJ
  rcases hJ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [interactionA_isIrreduciblyQuantified, interactionB_isIrreduciblyQuantified,
    interactionC_isIrreduciblyQuantified, interactionD_isIrreduciblyQuantified,
    interactionE_isIrreduciblyQuantified, interactionF_isIrreduciblyQuantified,
    interactionG_isIrreduciblyQuantified, interactionH_isIrreduciblyQuantified,
    interactionI_isIrreduciblyQuantified, interactionJ_isIrreduciblyQuantified,
    interactionK_isIrreduciblyQuantified, interactionL_isIrreduciblyQuantified,
    interactionM_isIrreduciblyQuantified, interactionN_isIrreduciblyQuantified,
    interactionO_isIrreduciblyQuantified, interactionP_isIrreduciblyQuantified,
    interactionQ_isIrreduciblyQuantified, interactionR_isIrreduciblyQuantified,
    interactionS_isIrreduciblyQuantified]

end Papers.arxiv_2410_11292
