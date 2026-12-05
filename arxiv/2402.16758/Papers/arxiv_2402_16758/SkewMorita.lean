module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley G. Lautenschlaeger, Thaísa
   Tamusiunas, "Globalization of Partial Actions of Ordered Groupoids on Rings",
   arXiv:2402.16758, https://arxiv.org/abs/2402.16758. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16758.SkewEmbedding
public import Papers.arxiv_2402_16758.MinimalGlobalization
public import Papers.arxiv_2402_16758.MoritaEquivalence

/-!
# Counterexample to Skew Ordered Groupoid Ring Injectivity and Morita Equivalence

Establishes standard-Lean-axioms disproofs of the corner isomorphism identity ($1_R T 1_R = R$,
Proposition 5.1(iii)) and Morita equivalence ($A \ltimes_\alpha^o \mathcal{G} \sim_M
B \ltimes_\beta^o \mathcal{G}$, Theorem 5.2) in Subsection 5.1 of Lautenschlaeger and Tamusiunas
(`arXiv:2402.16758`), paired with a public standing-hypothesis non-vacuity witness:
- `nonvacuous_skewMorita_hypotheses`
- `not_forall_embSkewOrdered_injective`
- `not_forall_moritaEquiv_partialSkewOrderedGroupoidRing`

## Main declarations
- `Papers.arxiv_2402_16758.nonvacuous_skewMorita_hypotheses`
- `Papers.arxiv_2402_16758.not_forall_embSkewOrdered_injective`
- `Papers.arxiv_2402_16758.not_forall_moritaEquiv_partialSkewOrderedGroupoidRing`

## Source correspondence
- `main.tex` (`arXiv:2402.16758`):
  - Subsection 5.1, Proposition 5.1(iii) (`\label{propmorita}`, line 691): refuted by
    `not_forall_embSkewOrdered_injective`.
  - Subsection 5.1, Theorem 5.2 (`\label{contextodemorita}`, lines 716–723): refuted by
    `not_forall_moritaEquiv_partialSkewOrderedGroupoidRing`.

## Formalization Notes
- Proposition 5.1(iii) (`main.tex:691`) claims $1_R T 1_R = R$ by citing the unordered groupoid
  result of Bagio–Paques (Proposition 3.1), and Theorem 5.2 (`main.tex:716–718`) concludes that
  $R = A \ltimes_\alpha^o \mathcal{G}$ and $T = B \ltimes_\beta^o \mathcal{G}$ are Morita
  equivalent. In the ordered quotient, however, relations $b \delta_u - b \delta_e \in N_B$ for
  $u < e$ can annihilate $T$ even when $N_A = 0$: on the 6-element inductive groupoid
  $\mathcal{G} = \{0, d, u, e, k, k^{-1}\}$ ($u < e$, $k : d \to u$) over $A = B = \mathbb{Z}
  \times \mathbb{Z}$ with literal subset inclusions $\varphi_x = \iota_x$, $R$ has $1_R \neq 0$
  whereas $T = 0$, refuting both `Function.Injective embSkewOrdered` and Morita equivalence
  (both `IdempotentMoritaEquiv R T` and `UnitalTorsionFreeMod R ≌ UnitalTorsionFreeMod T`).
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2402_16758

open CategoryTheory CategoryTheory.PartialGroupoid

section CounterexampleSkewMorita

/-- Six-element inductive groupoid $\mathcal{G} = \{0, d, u, e, k, k^{-1}\}$ with $0 \le x$ for all
$x$ and $u < e$, where $k : d \to u$. -/
private inductive SkewCounterG : Type
  | zero | idD | idU | idE | morK | morKInv
  deriving DecidableEq

private instance instFintypeSkewCounterG : Fintype SkewCounterG :=
  ⟨{.zero, .idD, .idU, .idE, .morK, .morKInv}, fun x ↦ by cases x <;> simp⟩

private def skewCounterLE : SkewCounterG → SkewCounterG → Prop
  | .zero, _ => True
  | .idD, .idD => True
  | .idU, .idU => True
  | .idU, .idE => True
  | .idE, .idE => True
  | .morK, .morK => True
  | .morKInv, .morKInv => True
  | _, _ => False

private instance instPartialOrderSkewCounterG : PartialOrder SkewCounterG where
  le := skewCounterLE
  le_refl x := by cases x <;> trivial
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> trivial
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> first | rfl | exact False.elim hab | exact False.elim hba

private lemma skewCounter_le_iff (a b : SkewCounterG) : a ≤ b ↔ skewCounterLE a b := Iff.rfl

private def skewCounterMul? : SkewCounterG → SkewCounterG → Option SkewCounterG
  | .zero, .zero => some .zero
  | .idD, .idD => some .idD
  | .idD, .morKInv => some .morKInv
  | .idU, .idU => some .idU
  | .idU, .morK => some .morK
  | .idE, .idE => some .idE
  | .morK, .idD => some .morK
  | .morK, .morKInv => some .idU
  | .morKInv, .idU => some .morKInv
  | .morKInv, .morK => some .idD
  | _, _ => none

private def skewCounterInvFun : SkewCounterG → SkewCounterG
  | .zero => .zero
  | .idD => .idD
  | .idU => .idU
  | .idE => .idE
  | .morK => .morKInv
  | .morKInv => .morK

private def skewCounterDomFun : SkewCounterG → SkewCounterG
  | .zero => .zero
  | .idD => .idD
  | .idU => .idU
  | .idE => .idE
  | .morK => .idD
  | .morKInv => .idU

private def skewCounterRanFun : SkewCounterG → SkewCounterG
  | .zero => .zero
  | .idD => .idD
  | .idU => .idU
  | .idE => .idE
  | .morK => .idU
  | .morKInv => .idD

private lemma isPartialIdentity_skewCounter :
    ∀ x ∈ ({.zero, .idD, .idU, .idE} : Set SkewCounterG),
      IsPartialIdentity skewCounterMul? x := by
  intro x hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    exact ⟨fun g hg ↦ by cases g <;> first | rfl | simp [skewCounterMul?] at hg,
           fun g hg ↦ by cases g <;> first | rfl | simp [skewCounterMul?] at hg⟩

private def skewCounterPG : PartialGroupoid SkewCounterG where
  mul? := skewCounterMul?
  mul?_assoc g h l := by cases g <;> cases h <;> cases l <;> rfl
  comp_assoc_iff g h l := by cases g <;> cases h <;> cases l <;> decide
  exists_left_right_id g := by
    refine ⟨⟨skewCounterRanFun g, ?_, ?_⟩, ⟨skewCounterDomFun g, ?_, ?_⟩⟩
    · cases g <;> exact isPartialIdentity_skewCounter _ (by simp [skewCounterRanFun])
    · cases g <;> rfl
    · cases g <;> exact isPartialIdentity_skewCounter _ (by simp [skewCounterDomFun])
    · cases g <;> rfl
  exists_inv g := by
    refine ⟨skewCounterInvFun g, ⟨skewCounterDomFun g, ?_, ?_⟩, ⟨skewCounterRanFun g, ?_, ?_⟩⟩
    · cases g <;> exact isPartialIdentity_skewCounter _ (by simp [skewCounterDomFun])
    · cases g <;> rfl
    · cases g <;> exact isPartialIdentity_skewCounter _ (by simp [skewCounterRanFun])
    · cases g <;> rfl

private lemma skewCounterPG_isIdentity_iff (g : SkewCounterG) :
    skewCounterPG.IsIdentity g ↔ g = .zero ∨ g = .idD ∨ g = .idU ∨ g = .idE := by
  constructor
  · intro hg
    cases g with
    | zero => exact Or.inl rfl
    | idD => exact Or.inr (Or.inl rfl)
    | idU => exact Or.inr (Or.inr (Or.inl rfl))
    | idE => exact Or.inr (Or.inr (Or.inr rfl))
    | morK =>
      have h := hg.1 .morKInv (by simp [skewCounterPG, skewCounterMul?])
      simp [skewCounterPG, skewCounterMul?] at h
    | morKInv =>
      have h := hg.1 .morK (by simp [skewCounterPG, skewCounterMul?])
      simp [skewCounterPG, skewCounterMul?] at h
  · exact isPartialIdentity_skewCounter g

private instance instFintypeSkewCounterIdentities : Fintype skewCounterPG.identities :=
  have hdec : DecidablePred skewCounterPG.IsIdentity := fun g ↦
    decidable_of_iff' _ (skewCounterPG_isIdentity_iff g)
  @Subtype.fintype _ _ hdec instFintypeSkewCounterG

private lemma skewCounterPG_dom (g : SkewCounterG) :
    skewCounterPG.dom g = skewCounterDomFun g := by
  symm
  refine skewCounterPG.dom_unique
    (by cases g <;> exact isPartialIdentity_skewCounter _ (by simp [skewCounterDomFun])) ?_
  rw [PartialGroupoid.comp_iff_isSome]; cases g <;> rfl

private lemma skewCounterPG_ran (g : SkewCounterG) :
    skewCounterPG.ran g = skewCounterRanFun g := by
  symm
  refine skewCounterPG.ran_unique
    (by cases g <;> exact isPartialIdentity_skewCounter _ (by simp [skewCounterRanFun])) ?_
  rw [PartialGroupoid.comp_iff_isSome]; cases g <;> rfl

private lemma skewCounterPG_inv (g : SkewCounterG) :
    skewCounterPG.inv g = skewCounterInvFun g := by
  symm
  refine skewCounterPG.inv_eq_of_mul?_eq_some_dom ?_
  rw [skewCounterPG_dom]; cases g <;> rfl

private lemma skewCounterPG_isInductive : skewCounterPG.IsInductiveGroupoid := by
  refine ⟨⟨fun x y hxy ↦ ?_, fun x y u v hxy huv hxu hyv ↦ ?_, fun x e he hle ↦ ?_⟩,
    fun e f he hf ↦ ?_⟩
  · rw [skewCounterPG_inv, skewCounterPG_inv]
    cases x <;> cases y <;> simp_all [skewCounterInvFun, skewCounter_le_iff, skewCounterLE]
  · have hmul_val : ∀ (a b : SkewCounterG) (hab : skewCounterPG.Comp a b),
        skewCounterPG.mul a b hab = (skewCounterMul? a b).get hab := fun _ _ _ ↦ rfl
    have hle_c : ∀ {a b : SkewCounterG}, a ≤ b →
        a = .zero ∨ a = b ∨ (a = .idU ∧ b = .idE) := by
      intro a b hab
      cases a <;> cases b <;>
        first | exact False.elim hab | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
          exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    rcases hle_c hxu with rfl | rfl | ⟨rfl, rfl⟩
    · have hy : y = .zero := by
        cases y <;>
          first | rfl |
            simp [PartialGroupoid.comp_iff_isSome, skewCounterPG, skewCounterMul?] at hxy
      subst hy; rw [hmul_val]; trivial
    · rcases hle_c hyv with rfl | rfl | ⟨rfl, rfl⟩
      · have hx : x = .zero := by
          cases x <;>
            first | rfl |
              simp [PartialGroupoid.comp_iff_isSome, skewCounterPG, skewCounterMul?] at hxy
        subst hx; rw [hmul_val]; trivial
      · exact le_rfl
      · cases x <;>
          first
          | (simp [PartialGroupoid.comp_iff_isSome, skewCounterPG, skewCounterMul?] at hxy; done)
          | simp [PartialGroupoid.comp_iff_isSome, skewCounterPG, skewCounterMul?] at huv
    · rcases hle_c hyv with rfl | rfl | ⟨rfl, rfl⟩
      · simp [PartialGroupoid.comp_iff_isSome, skewCounterPG, skewCounterMul?] at hxy
      · cases y <;>
          first
          | (simp [PartialGroupoid.comp_iff_isSome, skewCounterPG, skewCounterMul?] at hxy; done)
          | simp [PartialGroupoid.comp_iff_isSome, skewCounterPG, skewCounterMul?] at huv
      · rw [hmul_val, hmul_val]; trivial
  · rw [skewCounterPG_dom] at hle
    rcases (skewCounterPG_isIdentity_iff e).mp he with rfl | rfl | rfl | rfl
    · refine ⟨.zero, ⟨trivial, skewCounterPG_dom .zero⟩, fun y ⟨_, hdy⟩ ↦ ?_⟩
      rw [skewCounterPG_dom] at hdy; cases y <;> simp_all [skewCounterDomFun]
    · cases x with
      | idD =>
        refine ⟨.idD, ⟨le_rfl, skewCounterPG_dom .idD⟩, fun y ⟨hyx, hdy⟩ ↦ ?_⟩
        rw [skewCounterPG_dom] at hdy
        cases y <;> simp_all [skewCounterDomFun, skewCounter_le_iff, skewCounterLE]
      | morK =>
        refine ⟨.morK, ⟨le_rfl, skewCounterPG_dom .morK⟩, fun y ⟨hyx, hdy⟩ ↦ ?_⟩
        rw [skewCounterPG_dom] at hdy
        cases y <;> simp_all [skewCounterDomFun, skewCounter_le_iff, skewCounterLE]
      | zero | idU | idE | morKInv => exact False.elim hle
    · cases x with
      | idU =>
        refine ⟨.idU, ⟨le_rfl, skewCounterPG_dom .idU⟩, fun y ⟨hyx, hdy⟩ ↦ ?_⟩
        rw [skewCounterPG_dom] at hdy
        cases y <;> simp_all [skewCounterDomFun, skewCounter_le_iff, skewCounterLE]
      | idE =>
        refine ⟨.idU, ⟨trivial, skewCounterPG_dom .idU⟩, fun y ⟨hyx, hdy⟩ ↦ ?_⟩
        rw [skewCounterPG_dom] at hdy
        cases y <;> simp_all [skewCounterDomFun, skewCounter_le_iff, skewCounterLE]
      | morKInv =>
        refine ⟨.morKInv, ⟨le_rfl, skewCounterPG_dom .morKInv⟩, fun y ⟨hyx, hdy⟩ ↦ ?_⟩
        rw [skewCounterPG_dom] at hdy
        cases y <;> simp_all [skewCounterDomFun, skewCounter_le_iff, skewCounterLE]
      | zero | idD | morK => exact False.elim hle
    · cases x with
      | idE =>
        refine ⟨.idE, ⟨le_rfl, skewCounterPG_dom .idE⟩, fun y ⟨hyx, hdy⟩ ↦ ?_⟩
        rw [skewCounterPG_dom] at hdy
        cases y <;> simp_all [skewCounterDomFun, skewCounter_le_iff, skewCounterLE]
      | zero | idD | idU | morK | morKInv => exact False.elim hle
  · by_cases hef : e = f
    · subst hef; exact ⟨e, he, le_rfl, le_rfl, fun _ _ h1 _ ↦ h1⟩
    · rcases (skewCounterPG_isIdentity_iff e).mp he with rfl | rfl | rfl | rfl <;>
      rcases (skewCounterPG_isIdentity_iff f).mp hf with rfl | rfl | rfl | rfl
      all_goals
        first
        | exact False.elim (hef rfl)
        | (refine ⟨.idU, (skewCounterPG_isIdentity_iff .idU).mpr (Or.inr (Or.inr (Or.inl rfl))),
              trivial, trivial, fun z _ h1 h2 ↦ ?_⟩
           cases z <;> simp_all [skewCounter_le_iff, skewCounterLE])
        | (refine ⟨.zero, (skewCounterPG_isIdentity_iff .zero).mpr (Or.inl rfl),
              trivial, trivial, fun z _ h1 h2 ↦ ?_⟩
           cases z <;> simp_all [skewCounter_le_iff, skewCounterLE])

private def fstSubringZ : NonUnitalSubring (ℤ × ℤ) where
  carrier := {x | x.2 = 0}
  zero_mem' := rfl
  add_mem' := fun h1 h2 ↦ by change _ + _ = 0; rw [h1, h2, add_zero]
  neg_mem' := fun h1 ↦ by change -_ = 0; rw [h1, neg_zero]
  mul_mem' := fun h1 _ ↦ by change _ * _ = 0; rw [h1, zero_mul]

private def sndSubringZ : NonUnitalSubring (ℤ × ℤ) where
  carrier := {x | x.1 = 0}
  zero_mem' := rfl
  add_mem' := fun h1 h2 ↦ by change _ + _ = 0; rw [h1, h2, add_zero]
  neg_mem' := fun h1 ↦ by change -_ = 0; rw [h1, neg_zero]
  mul_mem' := fun h1 _ ↦ by change _ * _ = 0; rw [h1, zero_mul]

@[simp] private lemma mem_fstSubringZ_iff {p : ℤ × ℤ} : p ∈ fstSubringZ ↔ p.2 = 0 := Iff.rfl
@[simp] private lemma mem_sndSubringZ_iff {p : ℤ × ℤ} : p ∈ sndSubringZ ↔ p.1 = 0 := Iff.rfl

private def skewCounterCarrierA : SkewCounterG → NonUnitalSubring (ℤ × ℤ)
  | .idD => fstSubringZ
  | .idE => sndSubringZ
  | _ => ⊥

private noncomputable def skewCounterActionA : PartialOrderedAction skewCounterPG (ℤ × ℤ) where
  carrier := skewCounterCarrierA
  act g :=
    { toFun := fun x ↦ ⟨x.1, by
        let xv : ℤ × ℤ := x.1
        have hx : xv ∈ skewCounterCarrierA (skewCounterPG.inv g) := x.2
        rw [skewCounterPG_inv] at hx
        cases g <;> exact hx⟩
      invFun := fun x ↦ ⟨x.1, by
        let xv : ℤ × ℤ := x.1
        have hx : xv ∈ skewCounterCarrierA g := x.2
        rw [skewCounterPG_inv]
        cases g <;> exact hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  ran_ideal g := fun ⦃x a⦄ ha ↦ by
    rw [skewCounterPG_ran] at ha ⊢
    rcases x with ⟨x₁, x₂⟩; rcases a with ⟨a₁, a₂⟩
    cases g with
    | idD | morKInv =>
      simp_all [skewCounterRanFun, skewCounterCarrierA]
    | idE =>
      simp_all [skewCounterRanFun, skewCounterCarrierA]
    | zero | idU | morK =>
      have ha0 : (a₁, a₂) = 0 := NonUnitalSubring.mem_bot.mp ha
      rw [ha0, mul_zero, zero_mul]
      exact ⟨(⊥ : NonUnitalSubring (ℤ × ℤ)).zero_mem,
        (⊥ : NonUnitalSubring (ℤ × ℤ)).zero_mem⟩
  le_ran g := fun ⦃a⦄ ha ↦ by
    rw [skewCounterPG_ran]
    cases g <;> first | exact ha |
      (exact (NonUnitalSubring.mem_bot.mp ha) ▸ NonUnitalSubring.zero_mem _)
  ideal_ran g := fun ⦃x a⦄ _ ha ↦ by
    rcases x with ⟨x₁, x₂⟩; rcases a with ⟨a₁, a₂⟩
    cases g with
    | idD | idE =>
      simp_all [skewCounterCarrierA]
    | zero | idU | morK | morKInv =>
      have ha0 : (a₁, a₂) = 0 := NonUnitalSubring.mem_bot.mp ha
      rw [ha0, mul_zero, zero_mul]
      exact ⟨(⊥ : NonUnitalSubring (ℤ × ℤ)).zero_mem,
        (⊥ : NonUnitalSubring (ℤ × ℤ)).zero_mem⟩
  act_id := fun ⦃_⦄ _ _ ↦ rfl
  iSup_identities := eq_top_iff.mpr fun ⟨a, b⟩ _ ↦ by
    have hdecomp : (a, b) = (a, 0) + (0, b) := by ext <;> simp
    have h1 : fstSubringZ.toAddSubgroup ≤
        ⨆ (u : SkewCounterG) (_ : skewCounterPG.IsIdentity u),
          (skewCounterCarrierA u).toAddSubgroup :=
      le_iSup₂_of_le SkewCounterG.idD
        ((skewCounterPG_isIdentity_iff .idD).mpr (Or.inr (Or.inl rfl))) le_rfl
    have h2 : sndSubringZ.toAddSubgroup ≤
        ⨆ (u : SkewCounterG) (_ : skewCounterPG.IsIdentity u),
          (skewCounterCarrierA u).toAddSubgroup :=
      le_iSup₂_of_le SkewCounterG.idE
        ((skewCounterPG_isIdentity_iff .idE).mpr (Or.inr (Or.inr (Or.inr rfl)))) le_rfl
    rw [hdecomp]
    exact AddSubgroup.add_mem _ (h1 (rfl : (a, (0 : ℤ)).2 = 0))
      (h2 (rfl : ((0 : ℤ), b).1 = 0))
  preimage_subset := fun ⦃g h⦄ hgh ⦃a⦄ ha hact ↦ by
    have hmul_val : skewCounterPG.mul g h hgh = (skewCounterMul? g h).get hgh := rfl
    change a ∈ skewCounterCarrierA (skewCounterPG.inv g) at hact
    rw [hmul_val]; rw [skewCounterPG_inv] at ha hact ⊢
    cases g <;> cases h <;>
      first
      | (simp [PartialGroupoid.comp_iff_isSome, skewCounterPG, skewCounterMul?] at hgh; done)
      | (dsimp only [skewCounterMul?, Option.get_some, skewCounterInvFun] at ha hact ⊢
         dsimp only [skewCounterCarrierA] at ha hact ⊢
         first
         | exact ha
         | exact (NonUnitalSubring.mem_bot.mp hact) ▸ NonUnitalSubring.zero_mem _)
  act_comp := fun ⦃_ _⦄ _ ⦃_⦄ _ _ _ ↦ rfl
  carrier_mono := fun ⦃g h⦄ hgh ⦃a⦄ ha ↦ by
    cases g <;> cases h <;>
      first | exact ha | exact False.elim hgh |
        (exact (NonUnitalSubring.mem_bot.mp ha) ▸ NonUnitalSubring.zero_mem _)
  act_mono := fun ⦃_ _⦄ _ ⦃_⦄ _ _ ↦ rfl

private lemma skewCounterActionA_isUnital : skewCounterActionA.IsUnital := fun g ↦ by
  cases g with
  | idD =>
    refine ⟨(1, 0), rfl, fun ⟨a, b⟩ hb ↦ ?_⟩
    change b = 0 at hb; subst hb
    exact ⟨by ext <;> simp, by ext <;> simp⟩
  | idE =>
    refine ⟨(0, 1), rfl, fun ⟨a, b⟩ ha ↦ ?_⟩
    change a = 0 at ha; subst ha
    exact ⟨by ext <;> simp, by ext <;> simp⟩
  | zero | idU | morK | morKInv =>
    refine ⟨0, (⊥ : NonUnitalSubring (ℤ × ℤ)).zero_mem, fun a ha ↦ ?_⟩
    have ha0 : a = 0 := NonUnitalSubring.mem_bot.mp ha
    subst ha0; exact ⟨zero_mul 0, mul_zero 0⟩

private def skewCounterCarrierB : SkewCounterG → NonUnitalSubring (ℤ × ℤ)
  | .zero => ⊥
  | .idD | .morKInv => fstSubringZ
  | .idU | .idE | .morK => sndSubringZ

private def skewCounterActMapB : SkewCounterG → (ℤ × ℤ) → (ℤ × ℤ)
  | .morK | .morKInv => Prod.swap
  | _ => id

private noncomputable def skewCounterActionB : PartialOrderedAction skewCounterPG (ℤ × ℤ) where
  carrier := skewCounterCarrierB
  act g :=
    { toFun := fun ⟨⟨a, b⟩, hx⟩ ↦ ⟨skewCounterActMapB g (a, b), by
        change (a, b) ∈ skewCounterCarrierB (skewCounterPG.inv g) at hx
        rw [skewCounterPG_inv] at hx
        cases g with
        | zero => exact hx
        | idD | idU | idE | morK | morKInv =>
          simp_all [skewCounterInvFun, skewCounterCarrierB, skewCounterActMapB]⟩
      invFun := fun ⟨⟨a, b⟩, hx⟩ ↦ ⟨skewCounterActMapB g (a, b), by
        change (a, b) ∈ skewCounterCarrierB g at hx
        change skewCounterActMapB g (a, b) ∈ skewCounterCarrierB (skewCounterPG.inv g)
        rw [skewCounterPG_inv]
        cases g with
        | zero => exact hx
        | idD | idU | idE | morK | morKInv =>
          simp_all [skewCounterInvFun, skewCounterCarrierB, skewCounterActMapB]⟩
      left_inv := fun ⟨⟨a, b⟩, _⟩ ↦ by apply Subtype.ext; cases g <;> rfl
      right_inv := fun ⟨⟨a, b⟩, _⟩ ↦ by apply Subtype.ext; cases g <;> rfl
      map_mul' := fun ⟨⟨a₁, b₁⟩, _⟩ ⟨⟨a₂, b₂⟩, _⟩ ↦ by
        apply Subtype.ext; cases g <;> simp [skewCounterActMapB]
      map_add' := fun ⟨⟨a₁, b₁⟩, _⟩ ⟨⟨a₂, b₂⟩, _⟩ ↦ by
        apply Subtype.ext; cases g <;> simp [skewCounterActMapB] }
  ran_ideal g := fun ⦃x a⦄ ha ↦ by
    rw [skewCounterPG_ran] at ha ⊢
    rcases x with ⟨x₁, x₂⟩; rcases a with ⟨a₁, a₂⟩
    cases g with
    | zero =>
      have ha0 : (a₁, a₂) = 0 := NonUnitalSubring.mem_bot.mp ha
      rw [ha0, mul_zero, zero_mul]
      exact ⟨(⊥ : NonUnitalSubring (ℤ × ℤ)).zero_mem,
        (⊥ : NonUnitalSubring (ℤ × ℤ)).zero_mem⟩
    | idD | idU | idE | morK | morKInv =>
      simp_all [skewCounterRanFun, skewCounterCarrierB]
  le_ran g := fun ⦃a⦄ ha ↦ by
    rw [skewCounterPG_ran]; cases g <;> exact ha
  ideal_ran g := fun ⦃x a⦄ _ ha ↦ by
    rcases x with ⟨x₁, x₂⟩; rcases a with ⟨a₁, a₂⟩
    cases g with
    | zero =>
      have ha0 : (a₁, a₂) = 0 := NonUnitalSubring.mem_bot.mp ha
      rw [ha0, mul_zero, zero_mul]
      exact ⟨(⊥ : NonUnitalSubring (ℤ × ℤ)).zero_mem,
        (⊥ : NonUnitalSubring (ℤ × ℤ)).zero_mem⟩
    | idD | idU | idE | morK | morKInv =>
      simp_all [skewCounterCarrierB]
  act_id := fun ⦃e⦄ he _ ↦ by
    rcases (skewCounterPG_isIdentity_iff e).mp he with rfl | rfl | rfl | rfl <;> rfl
  iSup_identities := eq_top_iff.mpr fun ⟨a, b⟩ _ ↦ by
    have hdecomp : (a, b) = (a, 0) + (0, b) := by ext <;> simp
    have h1 : fstSubringZ.toAddSubgroup ≤
        ⨆ (u : SkewCounterG) (_ : skewCounterPG.IsIdentity u),
          (skewCounterCarrierB u).toAddSubgroup :=
      le_iSup₂_of_le SkewCounterG.idD
        ((skewCounterPG_isIdentity_iff .idD).mpr (Or.inr (Or.inl rfl))) le_rfl
    have h2 : sndSubringZ.toAddSubgroup ≤
        ⨆ (u : SkewCounterG) (_ : skewCounterPG.IsIdentity u),
          (skewCounterCarrierB u).toAddSubgroup :=
      le_iSup₂_of_le SkewCounterG.idE
        ((skewCounterPG_isIdentity_iff .idE).mpr (Or.inr (Or.inr (Or.inr rfl)))) le_rfl
    rw [hdecomp]
    exact AddSubgroup.add_mem _ (h1 (rfl : (a, (0 : ℤ)).2 = 0))
      (h2 (rfl : ((0 : ℤ), b).1 = 0))
  preimage_subset := fun ⦃g h⦄ hgh ⦃a⦄ ha hact ↦ by
    have hmul_val : skewCounterPG.mul g h hgh = (skewCounterMul? g h).get hgh := rfl
    change skewCounterActMapB h a ∈ skewCounterCarrierB (skewCounterPG.inv g) at hact
    rw [hmul_val]; rw [skewCounterPG_inv] at ha hact ⊢
    rcases a with ⟨a₁, a₂⟩
    cases g <;> cases h <;>
      first
      | (simp [PartialGroupoid.comp_iff_isSome, skewCounterPG, skewCounterMul?] at hgh; done)
      | (dsimp only [skewCounterMul?, Option.get_some, skewCounterInvFun] at ha hact ⊢
         dsimp only [skewCounterCarrierB, skewCounterActMapB] at ha hact ⊢
         exact ha)
  act_comp := fun ⦃g h⦄ hgh ⦃a⦄ _ _ _ ↦ by
    have hmul_val : skewCounterPG.mul g h hgh = (skewCounterMul? g h).get hgh := rfl
    change skewCounterActMapB g (skewCounterActMapB h a) =
      skewCounterActMapB (skewCounterPG.mul g h hgh) a
    rw [hmul_val]; rcases a with ⟨a₁, a₂⟩
    cases g <;> cases h <;>
      first
      | (simp [PartialGroupoid.comp_iff_isSome, skewCounterPG, skewCounterMul?] at hgh; done)
      | rfl
  carrier_mono := fun ⦃g h⦄ hgh ⦃a⦄ ha ↦ by
    cases g <;> cases h <;>
      first | exact ha | exact False.elim hgh |
        (exact (NonUnitalSubring.mem_bot.mp ha) ▸ NonUnitalSubring.zero_mem _)
  act_mono := fun ⦃g h⦄ hgh ⦃a⦄ hag _ ↦ by
    change skewCounterActMapB g a = skewCounterActMapB h a
    rw [skewCounterPG_inv] at hag
    cases g <;> cases h <;>
      first | rfl | exact False.elim hgh |
        (have ha0 : a = 0 := NonUnitalSubring.mem_bot.mp hag
         subst ha0; rfl)

private lemma skewCounter_le_carrier (g : SkewCounterG) :
    skewCounterCarrierA g ≤ skewCounterCarrierB g := by
  intro a ha
  cases g with
  | idD | idE | zero => exact ha
  | idU | morK | morKInv =>
    exact (NonUnitalSubring.mem_bot.mp ha) ▸ NonUnitalSubring.zero_mem _

private def skewCounterEmb (u : skewCounterPG.identities) :
    skewCounterActionA.carrier u.1 →ₙ+* skewCounterActionB.carrier u.1 where
  toFun a := ⟨a.1, skewCounter_le_carrier u.1 a.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private noncomputable def skewCounterMinGlob :
    IsMinimalGlobalization skewCounterPG_isInductive.toIsOrderedGroupoid skewCounterActionA
      (ℤ × ℤ) skewCounterActionB where
  isGlobal g := by
    change skewCounterCarrierB g = skewCounterCarrierB (skewCounterPG.ran g)
    rw [skewCounterPG_ran]; cases g <;> rfl
  emb := skewCounterEmb
  emb_injective u _ _ h :=
    Subtype.ext (congrArg (Subtype.val : skewCounterActionB.carrier u.1 → ℤ × ℤ) h)
  emb_ideal := fun ⟨u, hu⟩ b a ↦ by
    rcases (skewCounterPG_isIdentity_iff u).mp hu with rfl | rfl | rfl | rfl
    · have ha0 : a.1 = 0 := NonUnitalSubring.mem_bot.mp a.2
      exact ⟨⟨0, Subtype.ext (by change (0 : ℤ × ℤ) = b.1 * a.1; rw [ha0, mul_zero])⟩,
             ⟨0, Subtype.ext (by change (0 : ℤ × ℤ) = a.1 * b.1; rw [ha0, zero_mul])⟩⟩
    · exact ⟨⟨⟨b.1 * a.1, fstSubringZ.mul_mem b.2 a.2⟩, rfl⟩,
             ⟨⟨a.1 * b.1, fstSubringZ.mul_mem a.2 b.2⟩, rfl⟩⟩
    · have ha0 : a.1 = 0 := NonUnitalSubring.mem_bot.mp a.2
      exact ⟨⟨0, Subtype.ext (by change (0 : ℤ × ℤ) = b.1 * a.1; rw [ha0, mul_zero])⟩,
             ⟨0, Subtype.ext (by change (0 : ℤ × ℤ) = a.1 * b.1; rw [ha0, zero_mul])⟩⟩
    · exact ⟨⟨⟨b.1 * a.1, sndSubringZ.mul_mem b.2 a.2⟩, rfl⟩,
             ⟨⟨a.1 * b.1, sndSubringZ.mul_mem a.2 b.2⟩, rfl⟩⟩
  emb_carrier g := by
    ext ⟨z, hz⟩
    constructor
    · rintro ⟨a, ha_g, hza⟩
      have hza_val : a.1 = z := congrArg Subtype.val hza
      subst hza_val
      refine ⟨⟨a, rfl⟩, ?_⟩
      cases g with
      | zero | idD | idE => exact ⟨⟨a.1, by rw [skewCounterPG_dom]; exact ha_g⟩, rfl⟩
      | idU | morK | morKInv =>
        have ha0 : a.1 = 0 := NonUnitalSubring.mem_bot.mp ha_g
        have ha_sub : a = 0 := Subtype.ext ha0
        subst ha_sub
        exact ⟨0, rfl⟩
    · rintro ⟨⟨⟨a, ha_ran⟩, hza⟩, ⟨⟨d, hd_dom⟩, hd_eq⟩⟩
      have hza_val : a = z := congrArg Subtype.val hza
      subst hza_val
      cases g with
      | zero =>
        exact ⟨⟨a, ha_ran⟩, Set.mem_ofPred.mpr (by
          have h : a ∈ skewCounterCarrierA (skewCounterPG.ran .zero) := ha_ran
          rwa [skewCounterPG_ran] at h), rfl⟩
      | idD =>
        exact ⟨⟨a, ha_ran⟩, Set.mem_ofPred.mpr (by
          have h : a ∈ skewCounterCarrierA (skewCounterPG.ran .idD) := ha_ran
          rwa [skewCounterPG_ran] at h), rfl⟩
      | idE =>
        exact ⟨⟨a, ha_ran⟩, Set.mem_ofPred.mpr (by
          have h : a ∈ skewCounterCarrierA (skewCounterPG.ran .idE) := ha_ran
          rwa [skewCounterPG_ran] at h), rfl⟩
      | idU | morK =>
        change a ∈ skewCounterCarrierA (skewCounterPG.ran _) at ha_ran
        rw [skewCounterPG_ran] at ha_ran
        have ha0 : a = 0 := NonUnitalSubring.mem_bot.mp ha_ran
        subst ha0
        exact ⟨0, (⊥ : NonUnitalSubring (ℤ × ℤ)).zero_mem, rfl⟩
      | morKInv =>
        change d ∈ skewCounterCarrierA (skewCounterPG.dom .morKInv) at hd_dom
        rw [skewCounterPG_dom] at hd_dom
        have hd0 : d = 0 := NonUnitalSubring.mem_bot.mp hd_dom
        subst hd0
        change Prod.swap (0 : ℤ × ℤ) = a at hd_eq
        subst hd_eq
        exact ⟨0, (⊥ : NonUnitalSubring (ℤ × ℤ)).zero_mem, rfl⟩
  emb_equivariant g a ha := by
    have ha' : a ∈ skewCounterCarrierA (skewCounterPG.inv g) := ha
    rw [skewCounterPG_inv] at ha'
    change skewCounterActMapB g a = a
    cases g with
    | zero | idD | idU | idE => rfl
    | morK | morKInv =>
      have ha0 : a = 0 := NonUnitalSubring.mem_bot.mp ha'
      subst ha0; rfl
  span_eq g := by
    apply le_antisymm
    · rintro ⟨x, y⟩ hxy
      cases g with
      | zero =>
        have h0 : (x, y) = 0 := NonUnitalSubring.mem_bot.mp hxy
        rw [h0]; exact AddSubgroup.zero_mem _
      | idD | morKInv =>
        change y = 0 at hxy; subst hxy
        refine AddSubgroup.subset_closure
          ⟨.idD, ?_, ⟨(x, 0), by rw [skewCounterPG_dom]; rfl⟩, rfl⟩
        simp only [skewCounterPG_ran]; exact le_rfl
      | idU | morK =>
        change x = 0 at hxy; subst hxy
        refine AddSubgroup.subset_closure
          ⟨.morK, ?_, ⟨(y, 0), by rw [skewCounterPG_dom]; rfl⟩, rfl⟩
        simp only [skewCounterPG_ran]; exact le_rfl
      | idE =>
        change x = 0 at hxy; subst hxy
        exact AddSubgroup.subset_closure
          ⟨.idE, le_rfl, ⟨(0, y), by rw [skewCounterPG_dom]; rfl⟩, rfl⟩
    · intro z hz
      induction hz using AddSubgroup.closure_induction with
      | mem b hb =>
        obtain ⟨h, hrh, d, rfl⟩ := hb
        have hg_glob : ∀ k, skewCounterActionB.carrier k =
            skewCounterActionB.carrier (skewCounterPG.ran k) := fun k ↦ by
          change skewCounterCarrierB k = skewCounterCarrierB (skewCounterPG.ran k)
          rw [skewCounterPG_ran]; cases k <;> rfl
        rw [hg_glob g]
        exact skewCounterActionB.carrier_mono hrh (hg_glob h ▸ skewCounterActionB.actVal_mem h _ _)
      | zero => exact (skewCounterActionB.carrier g).zero_mem
      | add _ _ _ _ ih₁ ih₂ => exact (skewCounterActionB.carrier g).add_mem ih₁ ih₂
      | neg _ _ ih => exact (skewCounterActionB.carrier g).neg_mem ih
  min_span_eq g := by
    apply le_antisymm
    · rintro ⟨x, y⟩ hxy
      cases g with
      | zero =>
        have h0 : (x, y) = 0 := NonUnitalSubring.mem_bot.mp hxy
        rw [h0]; exact AddSubgroup.zero_mem _
      | idD | morKInv =>
        change y = 0 at hxy; subst hxy
        refine AddSubgroup.subset_closure
          ⟨.idD, ?_, ⟨(x, 0), by rw [skewCounterPG_dom]; rfl⟩, rfl⟩
        simp only [skewCounterPG_ran, skewCounterRanFun]
      | idU | morK =>
        change x = 0 at hxy; subst hxy
        refine AddSubgroup.subset_closure
          ⟨.morK, ?_, ⟨(y, 0), by rw [skewCounterPG_dom]; rfl⟩, rfl⟩
        simp only [skewCounterPG_ran, skewCounterRanFun]
      | idE =>
        change x = 0 at hxy; subst hxy
        exact AddSubgroup.subset_closure
          ⟨.idE, rfl, ⟨(0, y), by rw [skewCounterPG_dom]; rfl⟩, rfl⟩
    · intro z hz
      induction hz using AddSubgroup.closure_induction with
      | mem b hb =>
        obtain ⟨h, hrh, d, rfl⟩ := hb
        have hg_glob : ∀ k, skewCounterActionB.carrier k =
            skewCounterActionB.carrier (skewCounterPG.ran k) := fun k ↦ by
          change skewCounterCarrierB k = skewCounterCarrierB (skewCounterPG.ran k)
          rw [skewCounterPG_ran]; cases k <;> rfl
        rw [hg_glob g, ← hrh, ← hg_glob h]
        exact skewCounterActionB.actVal_mem h _ _
      | zero => exact (skewCounterActionB.carrier g).zero_mem
      | add _ _ _ _ ih₁ ih₂ => exact (skewCounterActionB.carrier g).add_mem ih₁ ih₂
      | neg _ _ ih => exact (skewCounterActionB.carrier g).neg_mem ih

/-- Projection homomorphism $A \ltimes_\alpha^o \mathcal{G} \to \mathbb{Z}$ sending
$f \mapsto (f(d))_1$, witnessing $(1 : R) \neq 0$. -/
private noncomputable def skewCounterProjR :
    PartialSkewOrderedGroupoidRing skewCounterPG skewCounterActionA skewCounterActionA_isUnital →ₙ+*
      ℤ := by
  let instA := PartialSkewGroupoidRing.nonUnitalRingOfIsUnital
    (α := skewCounterActionA.toPartialGroupoidAction) skewCounterActionA_isUnital
  let projRaw : @NonUnitalRingHom
      (PartialSkewGroupoidRing skewCounterPG skewCounterActionA.toPartialGroupoidAction) ℤ
      instA.toNonUnitalNonAssocSemiring inferInstance :=
    { toFun := fun f ↦ (f .idD).1.1
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun x y ↦ by
        classical
        induction x using DFinsupp.induction generalizing y with
        | h0 =>
          rw [PartialSkewGroupoidRing.zero_mul_left]
          exact (zero_mul _).symm
        | ha g a x' hx' ha_ne ihx =>
          let sg : PartialSkewGroupoidRing skewCounterPG
              skewCounterActionA.toPartialGroupoidAction := DFinsupp.single g a
          rw [PartialSkewGroupoidRing.add_mul_left]
          change (sg * y) .idD |>.1.1 + _ =
            ((sg .idD).1.1 + (x' .idD).1.1) * (y .idD).1.1
          rw [add_mul, ← ihx]
          congr 1
          induction y using DFinsupp.induction with
          | h0 =>
            rw [PartialSkewGroupoidRing.mul_zero_right]
            exact (mul_zero _).symm
          | ha h b y' hy' hb_ne ihy =>
            let sh : PartialSkewGroupoidRing skewCounterPG
                skewCounterActionA.toPartialGroupoidAction := DFinsupp.single h b
            rw [PartialSkewGroupoidRing.mul_add_right]
            change ((sg * sh) .idD).1.1 + _ =
              (sg .idD).1.1 * ((sh .idD).1.1 + (y' .idD).1.1)
            rw [mul_add, ← ihy]
            congr 1
            have hsg : sg = PartialSkewGroupoidRing.single g a.1 a.2 :=
              DFinsupp.ext fun i ↦ by
                rw [PartialSkewGroupoidRing.single_eq_dfinsupp]
                by_cases hi : g = i <;> simp [sg, DFinsupp.single_apply, hi]
            have hsh : sh = PartialSkewGroupoidRing.single h b.1 b.2 :=
              DFinsupp.ext fun i ↦ by
                rw [PartialSkewGroupoidRing.single_eq_dfinsupp]
                by_cases hi : h = i <;> simp [sh, DFinsupp.single_apply, hi]
            rw [hsg, hsh]
            clear sg sh hsg hsh ihx ihy hx' ha_ne hy' hb_ne x' y'
            rcases a with ⟨av, ha⟩
            rcases b with ⟨bv, hb⟩
            cases g with
            | zero | idU | morK | morKInv =>
              have ha0 : av = 0 := NonUnitalSubring.mem_bot.mp ha
              have hs0 : PartialSkewGroupoidRing.single
                  (α := skewCounterActionA.toPartialGroupoidAction) _ av ha = 0 :=
                (PartialSkewGroupoidRing.single_heq rfl ha0 ha _).trans
                  (PartialSkewGroupoidRing.single_zero _)
              rw [hs0, PartialSkewGroupoidRing.zero_mul_left]
              exact (zero_mul _).symm
            | idE =>
              have hneD : (SkewCounterG.idD : SkewCounterG) ≠ .idE := by decide
              have hrhs : ((PartialSkewGroupoidRing.single
                  (α := skewCounterActionA.toPartialGroupoidAction) .idE av ha) .idD).1.1 = 0 := by
                simp [PartialSkewGroupoidRing.single_eq_dfinsupp, DFinsupp.single_apply,
                  hneD.symm]
              rw [hrhs, zero_mul]
              cases h with
              | zero | idU | morK | morKInv =>
                have hb0 : bv = 0 := NonUnitalSubring.mem_bot.mp hb
                have hs0 : PartialSkewGroupoidRing.single
                    (α := skewCounterActionA.toPartialGroupoidAction) _ bv hb = 0 :=
                  (PartialSkewGroupoidRing.single_heq rfl hb0 hb _).trans
                    (PartialSkewGroupoidRing.single_zero _)
                rw [hs0, PartialSkewGroupoidRing.mul_zero_right]
                rfl
              | idD =>
                have hnc : ¬ skewCounterPG.Comp .idE .idD := by
                  simp [PartialGroupoid.comp_iff_isSome, skewCounterPG, skewCounterMul?]
                rw [PartialSkewGroupoidRing.single_mul_single_of_not_comp hnc]
                rfl
              | idE =>
                have hc : skewCounterPG.Comp .idE .idE := by
                  simp [PartialGroupoid.comp_iff_isSome, skewCounterPG, skewCounterMul?]
                rw [PartialSkewGroupoidRing.single_mul_single_of_comp hc]
                have hm : skewCounterPG.mul .idE .idE hc = .idE := rfl
                have hne_mul : skewCounterPG.mul .idE .idE hc ≠ .idD := by
                  rw [hm]; exact hneD.symm
                simp [PartialSkewGroupoidRing.single_eq_dfinsupp, DFinsupp.single_apply, hne_mul]
            | idD =>
              cases h with
              | zero | idU | morK | morKInv =>
                have hb0 : bv = 0 := NonUnitalSubring.mem_bot.mp hb
                have hs0 : PartialSkewGroupoidRing.single
                    (α := skewCounterActionA.toPartialGroupoidAction) _ bv hb = 0 :=
                  (PartialSkewGroupoidRing.single_heq rfl hb0 hb _).trans
                    (PartialSkewGroupoidRing.single_zero _)
                rw [hs0, PartialSkewGroupoidRing.mul_zero_right]
                exact (mul_zero _).symm
              | idE =>
                have hnc : ¬ skewCounterPG.Comp .idD .idE := by
                  simp [PartialGroupoid.comp_iff_isSome, skewCounterPG, skewCounterMul?]
                have hneE : (SkewCounterG.idE : SkewCounterG) ≠ .idD := by decide
                rw [PartialSkewGroupoidRing.single_mul_single_of_not_comp hnc]
                have hr0 : ((PartialSkewGroupoidRing.single
                    (α := skewCounterActionA.toPartialGroupoidAction) .idE bv hb) .idD).1.1 =
                    0 := by
                  simp [PartialSkewGroupoidRing.single_eq_dfinsupp, DFinsupp.single_apply, hneE]
                rw [hr0, mul_zero]
                rfl
              | idD =>
                have hc : skewCounterPG.Comp .idD .idD := by
                  simp [PartialGroupoid.comp_iff_isSome, skewCounterPG, skewCounterMul?]
                rw [PartialSkewGroupoidRing.single_mul_single_of_comp hc]
                have hm : skewCounterPG.mul .idD .idD hc = .idD := rfl
                have hid : skewCounterPG.IsIdentity .idD :=
                  (skewCounterPG_isIdentity_iff .idD).mpr (Or.inr (Or.inl rfl))
                have hinv_id : skewCounterPG.inv .idD = .idD := skewCounterPG_inv .idD
                have ha_act : skewCounterActionA.actVal (skewCounterPG.inv .idD) av
                    (skewCounterActionA.mem_inv_inv ha) = av :=
                  skewCounterActionA.actVal_id (by rw [hinv_id]; exact hid) av _
                have hprod_mem : skewCounterActionA.actVal (skewCounterPG.inv .idD) av
                    (skewCounterActionA.mem_inv_inv ha) * bv ∈
                    skewCounterActionA.carrier (skewCounterPG.inv .idD) := by
                  rw [ha_act, hinv_id]
                  exact (skewCounterActionA.carrier .idD).mul_mem ha hb
                have hv : (PartialSkewGroupoidRing.mulCoeff
                    (α := skewCounterActionA.toPartialGroupoidAction) hc ⟨av, ha⟩ ⟨bv, hb⟩).1 =
                    av * bv := by
                  rw [PartialSkewGroupoidRing.mulCoeff_val hc ⟨av, ha⟩ ⟨bv, hb⟩ hprod_mem,
                    skewCounterActionA.actVal_id hid, ha_act]
                rw [PartialSkewGroupoidRing.single_heq hm hv _
                  ((skewCounterActionA.carrier .idD).mul_mem ha hb)]
                simp [PartialSkewGroupoidRing.single_eq_dfinsupp] }
  refine PartialSkewOrderedGroupoidRing.lift skewCounterPG skewCounterActionA
    skewCounterActionA_isUnital projRaw fun x hx ↦ ?_
  induction hx using TwoSidedIdeal.span_induction with
  | mem y hy =>
    obtain ⟨g, h, hle, a, ha, rfl⟩ := hy
    by_cases hgh : g = h
    · subst hgh
      rw [sub_self, map_zero]
    · have ha0 : a = 0 := by
        cases g <;> cases h <;>
          first | exact False.elim (hgh rfl) | exact False.elim hle |
            exact NonUnitalSubring.mem_bot.mp ha
      subst ha0
      rw [PartialSkewGroupoidRing.single_zero, PartialSkewGroupoidRing.single_zero,
        sub_self, map_zero]
  | zero => exact map_zero projRaw
  | add _ _ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
  | neg u _ ih => rw [map_neg, ih, neg_zero]
  | left_absorb u v _ ih => rw [map_mul, ih, mul_zero]
  | right_absorb u v _ ih => rw [map_mul, ih, zero_mul]

private lemma skewCounterR_one_ne_zero :
    (1 : PartialSkewOrderedGroupoidRing skewCounterPG skewCounterActionA
      skewCounterActionA_isUnital) ≠ 0 := by
  intro h0
  have h1 : skewCounterProjR 1 = 1 := by
    unfold skewCounterProjR
    rw [PartialSkewOrderedGroupoidRing.one_eq_mk, PartialSkewOrderedGroupoidRing.lift_mk,
      PartialSkewGroupoidRing.oneOfFinite_eq]
    let ev : PartialSkewGroupoidRing skewCounterPG skewCounterActionA.toPartialGroupoidAction →+
        skewCounterActionA.carrier .idD :=
      { toFun := fun f ↦ f .idD
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    change (ev (∑ e : skewCounterPG.identities,
      PartialSkewGroupoidRing.single e.1
        (skewCounterActionA.unit skewCounterActionA_isUnital e.1)
        (skewCounterActionA.unit_mem skewCounterActionA_isUnital e.1))).1.1 = 1
    rw [map_sum]
    let eD : skewCounterPG.identities :=
      ⟨.idD, (skewCounterPG_isIdentity_iff .idD).mpr (Or.inr (Or.inl rfl))⟩
    rw [Finset.sum_eq_single eD]
    · change ((PartialSkewGroupoidRing.single SkewCounterG.idD
        (skewCounterActionA.unit skewCounterActionA_isUnital SkewCounterG.idD)
        (skewCounterActionA.unit_mem skewCounterActionA_isUnital SkewCounterG.idD)) .idD).1.1 = 1
      simp only [PartialSkewGroupoidRing.single_eq_dfinsupp, DFinsupp.single_eq_same]
      have hu_act := skewCounterActionA.mul_unit_of_mem skewCounterActionA_isUnital
        (show ((1 : ℤ), (0 : ℤ)) ∈ skewCounterActionA.carrier .idD from rfl)
      have hfst := congrArg Prod.fst hu_act
      simpa using hfst
    · intro e _ hne
      have hne_val : e.1 ≠ SkewCounterG.idD := fun heq ↦ hne (Subtype.ext heq)
      change (PartialSkewGroupoidRing.single e.1
        (skewCounterActionA.unit skewCounterActionA_isUnital e.1)
        (skewCounterActionA.unit_mem skewCounterActionA_isUnital e.1)) .idD = 0
      simp [PartialSkewGroupoidRing.single_eq_dfinsupp, DFinsupp.single_apply, hne_val]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

private lemma skewCounterT_eq_zero :
    ∀ t : PartialSkewOrderedGroupoidRingOfIsGlobal skewCounterPG skewCounterActionB
      skewCounterMinGlob.isGlobal, t = 0 := by
  let I := skewOrderIdealOfIsGlobal skewCounterPG skewCounterActionB skewCounterMinGlob.isGlobal
  have hmE : ∀ n : ℤ, ((0 : ℤ), n) ∈ skewCounterActionB.carrier .idE := fun _ ↦ rfl
  have hmU : ∀ n : ℤ, ((0 : ℤ), n) ∈ skewCounterActionB.carrier .idU := fun _ ↦ rfl
  have hmK : ∀ n : ℤ, ((0 : ℤ), n) ∈ skewCounterActionB.carrier .morK := fun _ ↦ rfl
  have hmKI : ∀ n : ℤ, (n, (0 : ℤ)) ∈ skewCounterActionB.carrier .morKInv := fun _ ↦ rfl
  have hmD : ∀ n : ℤ, (n, (0 : ℤ)) ∈ skewCounterActionB.carrier .idD := fun _ ↦ rfl
  have hsingle_mem : ∀ (g : SkewCounterG) (b : ℤ × ℤ) (hb : b ∈ skewCounterActionB.carrier g),
      PartialSkewGroupoidRing.single (α := skewCounterActionB.toPartialGroupoidAction) g b hb ∈
        I := by
    have h_idE : ∀ n : ℤ,
        PartialSkewGroupoidRing.single (α := skewCounterActionB.toPartialGroupoidAction)
          .idE (0, n) (hmE n) ∈ I := fun n ↦ by
      have hgen :
          PartialSkewGroupoidRing.single (α := skewCounterActionB.toPartialGroupoidAction)
            .idU (0, 1) (hmU 1) -
          PartialSkewGroupoidRing.single (α := skewCounterActionB.toPartialGroupoidAction)
            .idE (0, 1) (hmE 1) ∈ I :=
        TwoSidedIdeal.subset_span ⟨.idU, .idE, trivial, (0, 1), hmU 1, rfl⟩
      have hmul := I.mul_mem_right _
        (PartialSkewGroupoidRing.single (α := skewCounterActionB.toPartialGroupoidAction)
          .idE (0, n) (hmE n)) hgen
      rw [sub_mul] at hmul
      have hnc : ¬ skewCounterPG.Comp .idU .idE := by
        simp [PartialGroupoid.comp_iff_isSome, skewCounterPG, skewCounterMul?]
      have h1 : PartialSkewGroupoidRing.single (α := skewCounterActionB.toPartialGroupoidAction)
          .idU (0, 1) (hmU 1) *
        PartialSkewGroupoidRing.single .idE (0, n) (hmE n) = 0 :=
        PartialSkewGroupoidRing.single_mul_single_of_not_comp hnc _ _ _ _
      have hc : skewCounterPG.Comp .idE .idE := by
        simp [PartialGroupoid.comp_iff_isSome, skewCounterPG, skewCounterMul?]
      have h2 : PartialSkewGroupoidRing.single (α := skewCounterActionB.toPartialGroupoidAction)
          .idE (0, 1) (hmE 1) *
        PartialSkewGroupoidRing.single .idE (0, n) (hmE n) =
        PartialSkewGroupoidRing.single .idE (0, n) (hmE n) := by
        rw [PartialSkewGroupoidRing.single_mul_single_of_comp hc]
        have hm : skewCounterPG.mul .idE .idE hc = .idE := rfl
        have hv :
            (PartialSkewGroupoidRing.mulCoeff (α := skewCounterActionB.toPartialGroupoidAction)
              hc ⟨(0, 1), hmE 1⟩ ⟨(0, n), hmE n⟩).1 = (0, n) := by
          rw [PartialSkewGroupoidRing.mulCoeff_of_isGlobal skewCounterMinGlob.isGlobal]
          rw [skewCounterActionB.actVal_id
            ((skewCounterPG_isIdentity_iff .idE).mpr (Or.inr (Or.inr (Or.inr rfl))))]
          ext <;> simp
        exact PartialSkewGroupoidRing.single_heq hm hv _ (hmE n)
      rw [h1, h2, zero_sub] at hmul
      have hneg := I.neg_mem hmul
      rwa [neg_neg] at hneg
    have h_idU : ∀ n : ℤ,
        PartialSkewGroupoidRing.single (α := skewCounterActionB.toPartialGroupoidAction)
          .idU (0, n) (hmU n) ∈ I := fun n ↦ by
      have hgen :
          PartialSkewGroupoidRing.single (α := skewCounterActionB.toPartialGroupoidAction)
            .idU (0, n) (hmU n) -
          PartialSkewGroupoidRing.single .idE (0, n) (hmE n) ∈ I :=
        TwoSidedIdeal.subset_span ⟨.idU, .idE, trivial, (0, n), hmU n, rfl⟩
      have hadd := I.add_mem hgen (h_idE n)
      rwa [sub_add_cancel] at hadd
    have h_morK : ∀ n : ℤ,
        PartialSkewGroupoidRing.single (α := skewCounterActionB.toPartialGroupoidAction)
          .morK (0, n) (hmK n) ∈ I := fun n ↦ by
      have hm := I.mul_mem_right _
        (PartialSkewGroupoidRing.single (α := skewCounterActionB.toPartialGroupoidAction)
          .morK (0, 1) (hmK 1)) (h_idU n)
      have hc : skewCounterPG.Comp .idU .morK := by
        simp [PartialGroupoid.comp_iff_isSome, skewCounterPG, skewCounterMul?]
      have hprod : PartialSkewGroupoidRing.single (α := skewCounterActionB.toPartialGroupoidAction)
          .idU (0, n) (hmU n) *
        PartialSkewGroupoidRing.single .morK (0, 1) (hmK 1) =
        PartialSkewGroupoidRing.single .morK (0, n) (hmK n) := by
        rw [PartialSkewGroupoidRing.single_mul_single_of_comp hc]
        have hmul_eq : skewCounterPG.mul .idU .morK hc = .morK := rfl
        have hv :
            (PartialSkewGroupoidRing.mulCoeff (α := skewCounterActionB.toPartialGroupoidAction)
              hc ⟨(0, n), hmU n⟩ ⟨(0, 1), hmK 1⟩).1 = (0, n) := by
          rw [PartialSkewGroupoidRing.mulCoeff_of_isGlobal skewCounterMinGlob.isGlobal]
          rw [skewCounterActionB.actVal_id
            ((skewCounterPG_isIdentity_iff .idU).mpr (Or.inr (Or.inr (Or.inl rfl))))]
          ext <;> simp
        exact PartialSkewGroupoidRing.single_heq hmul_eq hv _ (hmK n)
      rwa [hprod] at hm
    have h_morKInv : ∀ n : ℤ,
        PartialSkewGroupoidRing.single (α := skewCounterActionB.toPartialGroupoidAction)
          .morKInv (n, 0) (hmKI n) ∈ I := fun n ↦ by
      have hm := I.mul_mem_left
        (PartialSkewGroupoidRing.single (α := skewCounterActionB.toPartialGroupoidAction)
          .morKInv (1, 0) (hmKI 1)) _ (h_idU n)
      have hc : skewCounterPG.Comp .morKInv .idU := by
        simp [PartialGroupoid.comp_iff_isSome, skewCounterPG, skewCounterMul?]
      have hprod : PartialSkewGroupoidRing.single (α := skewCounterActionB.toPartialGroupoidAction)
          .morKInv (1, 0) (hmKI 1) *
        PartialSkewGroupoidRing.single .idU (0, n) (hmU n) =
        PartialSkewGroupoidRing.single .morKInv (n, 0) (hmKI n) := by
        rw [PartialSkewGroupoidRing.single_mul_single_of_comp hc]
        have hmul_eq : skewCounterPG.mul .morKInv .idU hc = .morKInv := rfl
        have hv :
            (PartialSkewGroupoidRing.mulCoeff (α := skewCounterActionB.toPartialGroupoidAction)
              hc ⟨(1, 0), hmKI 1⟩ ⟨(0, n), hmU n⟩).1 = (n, 0) := by
          rw [PartialSkewGroupoidRing.mulCoeff_of_isGlobal skewCounterMinGlob.isGlobal]
          change ((1 : ℤ), (0 : ℤ)) * Prod.swap ((0 : ℤ), n) = (n, 0)
          ext <;> simp
        exact PartialSkewGroupoidRing.single_heq hmul_eq hv _ (hmKI n)
      rwa [hprod] at hm
    have h_idD : ∀ n : ℤ,
        PartialSkewGroupoidRing.single (α := skewCounterActionB.toPartialGroupoidAction)
          .idD (n, 0) (hmD n) ∈ I := fun n ↦ by
      have hm := I.mul_mem_right _
        (PartialSkewGroupoidRing.single (α := skewCounterActionB.toPartialGroupoidAction)
          .morK (0, 1) (hmK 1)) (h_morKInv n)
      have hc : skewCounterPG.Comp .morKInv .morK := by
        simp [PartialGroupoid.comp_iff_isSome, skewCounterPG, skewCounterMul?]
      have hprod : PartialSkewGroupoidRing.single (α := skewCounterActionB.toPartialGroupoidAction)
          .morKInv (n, 0) (hmKI n) *
        PartialSkewGroupoidRing.single .morK (0, 1) (hmK 1) =
        PartialSkewGroupoidRing.single .idD (n, 0) (hmD n) := by
        rw [PartialSkewGroupoidRing.single_mul_single_of_comp hc]
        have hmul_eq : skewCounterPG.mul .morKInv .morK hc = .idD := rfl
        have hv :
            (PartialSkewGroupoidRing.mulCoeff (α := skewCounterActionB.toPartialGroupoidAction)
              hc ⟨(n, 0), hmKI n⟩ ⟨(0, 1), hmK 1⟩).1 = (n, 0) := by
          rw [PartialSkewGroupoidRing.mulCoeff_of_isGlobal skewCounterMinGlob.isGlobal]
          change (n, (0 : ℤ)) * Prod.swap ((0 : ℤ), (1 : ℤ)) = (n, 0)
          ext <;> simp
        exact PartialSkewGroupoidRing.single_heq hmul_eq hv _ (hmD n)
      rwa [hprod] at hm
    rintro g ⟨x, y⟩ hb
    cases g with
    | zero =>
      have h0 : (x, y) = 0 := NonUnitalSubring.mem_bot.mp hb
      have hs0 : PartialSkewGroupoidRing.single (α := skewCounterActionB.toPartialGroupoidAction)
          .zero (x, y) hb = 0 :=
        (PartialSkewGroupoidRing.single_heq rfl h0 hb _).trans
          (PartialSkewGroupoidRing.single_zero _)
      rw [hs0]
      exact I.zero_mem
    | idD => change y = 0 at hb; subst hb; exact h_idD x
    | idU => change x = 0 at hb; subst hb; exact h_idU y
    | idE => change x = 0 at hb; subst hb; exact h_idE y
    | morK => change x = 0 at hb; subst hb; exact h_morK y
    | morKInv => change y = 0 at hb; subst hb; exact h_morKInv x
  intro t
  obtain ⟨z, rfl⟩ := PartialSkewOrderedGroupoidRingOfIsGlobal.mk_surjective
    skewCounterPG skewCounterActionB skewCounterMinGlob.isGlobal t
  rw [PartialSkewOrderedGroupoidRingOfIsGlobal.eq_zero_iff_mem]
  classical
  induction z using DFinsupp.induction with
  | h0 => exact I.zero_mem
  | ha g b z' _ _ ih =>
    have hsg : DFinsupp.single g b = PartialSkewGroupoidRing.single g b.1 b.2 :=
      DFinsupp.ext fun i ↦ by
        rw [PartialSkewGroupoidRing.single_eq_dfinsupp]
        by_cases hi : g = i <;> simp [DFinsupp.single_apply, hi]
    rw [hsg]
    exact I.add_mem (hsingle_mem g b.1 b.2) ih

/-- Non-vacuity witness for the standing and local hypotheses of Subsection 5.1: there exist a
finite nontrivial inductive groupoid $\mathcal{G}$ (hence $\mathcal{G}_0$ finite), a nontrivial
commutative ring $A = B$, a unital partial ordered action $\alpha$, and a minimal globalization
$\beta$ whose embeddings $\varphi_e : A_e \hookrightarrow B_e$ are literal subset inclusions,
such that $R = A \ltimes_\alpha^o \mathcal{G}$ is nontrivial. -/
theorem nonvacuous_skewMorita_hypotheses :
    ∃ (G : Type) (_ : Fintype G) (_ : Nontrivial G) (𝒢 : PartialGroupoid G)
      (_ : PartialOrder G) (_ : Fintype 𝒢.identities) (hI : 𝒢.IsInductiveGroupoid)
      (A : Type) (_ : CommRing A) (_ : Nontrivial A)
      (α β : PartialOrderedAction 𝒢 A) (huα : α.IsUnital)
      (hmin : IsMinimalGlobalization hI.toIsOrderedGroupoid α A β),
      (∀ (e : 𝒢.identities) (a : α.carrier e.1), (hmin.emb e a).1 = a.1) ∧
      Nontrivial
        (@PartialSkewOrderedGroupoidRing G 𝒢 _ A _ α huα) := by
  have hNontrivG : Nontrivial SkewCounterG := ⟨⟨.zero, .idD, by decide⟩⟩
  refine ⟨SkewCounterG, inferInstance, hNontrivG, skewCounterPG, inferInstance,
    instFintypeSkewCounterIdentities, skewCounterPG_isInductive,
    ℤ × ℤ, inferInstance, inferInstance,
    skewCounterActionA, skewCounterActionB, skewCounterActionA_isUnital,
    skewCounterMinGlob, fun _ _ ↦ rfl, ?_⟩
  exact ⟨⟨1, 0, skewCounterR_one_ne_zero⟩⟩

/-- Disproof of universal injectivity of $R = A \ltimes_\alpha^o \mathcal{G} \to
T = B \ltimes_\beta^o \mathcal{G}$ (refuting $1_R T 1_R = R$): even when $\mathcal{G}$ is a
finite inductive groupoid, $A = B$ is a commutative ring, $\alpha$ is unital, and $\beta$ is a
minimal globalization of $\alpha$ with literal subset inclusions $\varphi_e = \iota_e$, the
canonical homomorphism `embSkewOrdered` need not be injective. -/
theorem not_forall_embSkewOrdered_injective :
    ¬ (∀ (G : Type) (𝒢 : PartialGroupoid G) [PartialOrder G] [Fintype 𝒢.identities]
        (hOG : 𝒢.IsOrderedGroupoid) (A : Type) [NonUnitalRing A]
        (α β : PartialOrderedAction 𝒢 A) (huα : α.IsUnital)
        (hglob : IsGlobalization hOG α A β)
        (hinc : ∀ (e : 𝒢.identities) (a : α.carrier e.1), (hglob.emb e a).1 = a.1),
        Function.Injective
          (embSkewOrdered hglob
            (fun e f hef a ha ↦ (hinc e ⟨a, ha⟩).trans (hinc f ⟨a, α.carrier_mono hef ha⟩).symm)
            huα)) := by
  intro hall
  have hinj := hall SkewCounterG skewCounterPG skewCounterPG_isInductive.toIsOrderedGroupoid
    (ℤ × ℤ) skewCounterActionA skewCounterActionB skewCounterActionA_isUnital
    skewCounterMinGlob.toIsGlobalization (fun _ _ ↦ rfl)
  have himg : embSkewOrdered skewCounterMinGlob.toIsGlobalization (fun _ _ _ _ _ ↦ rfl)
        skewCounterActionA_isUnital 1 =
      embSkewOrdered skewCounterMinGlob.toIsGlobalization (fun _ _ _ _ _ ↦ rfl)
        skewCounterActionA_isUnital 0 :=
    (skewCounterT_eq_zero _).trans (map_zero _).symm
  exact skewCounterR_one_ne_zero (hinj himg)

/-- Disproof of Morita equivalence between $R = A \ltimes_\alpha^o \mathcal{G}$ and
$T = B \ltimes_\beta^o \mathcal{G}$: under all standing and local hypotheses of Subsection 5.1
(including finite $\mathcal{G}_0$, $A = B = \mathbb{Z} \times \mathbb{Z}$, literal subset
inclusions $\varphi_e = \iota_e$, unital $\alpha$, and minimal globalization $\beta$), neither
`IdempotentMoritaEquiv R T` nor an equivalence of module categories `UnitalTorsionFreeMod R ≌
UnitalTorsionFreeMod T` holds in general. -/
theorem not_forall_moritaEquiv_partialSkewOrderedGroupoidRing :
    ¬ (∀ (G : Type) (𝒢 : PartialGroupoid G) [PartialOrder G] [Fintype 𝒢.identities]
        (hOG : 𝒢.IsOrderedGroupoid) (A : Type) [NonUnitalRing A]
        (α β : PartialOrderedAction 𝒢 A) (huα : α.IsUnital)
        (hglob : IsGlobalization hOG α A β),
        (∀ (e : 𝒢.identities) (a : α.carrier e.1), (hglob.emb e a).1 = a.1) →
        (IdempotentMoritaEquiv
          (PartialSkewOrderedGroupoidRing 𝒢 α huα)
          (PartialSkewOrderedGroupoidRingOfIsGlobal 𝒢 β hglob.isGlobal) ∨
        Nonempty
          (UnitalTorsionFreeMod.{0, 0} (PartialSkewOrderedGroupoidRing 𝒢 α huα) ≌
           UnitalTorsionFreeMod.{0, 0}
            (PartialSkewOrderedGroupoidRingOfIsGlobal 𝒢 β hglob.isGlobal)))) := by
  intro hall
  let R := PartialSkewOrderedGroupoidRing skewCounterPG skewCounterActionA
    skewCounterActionA_isUnital
  let T := PartialSkewOrderedGroupoidRingOfIsGlobal skewCounterPG skewCounterActionB
    skewCounterMinGlob.isGlobal
  have hdisp := hall SkewCounterG skewCounterPG skewCounterPG_isInductive.toIsOrderedGroupoid
    (ℤ × ℤ) skewCounterActionA skewCounterActionB skewCounterActionA_isUnital
    skewCounterMinGlob.toIsGlobalization (fun _ _ ↦ rfl)
  have hno_equiv : IsEmpty (UnitalTorsionFreeMod.{0, 0} R ≌ UnitalTorsionFreeMod.{0, 0} T) := by
    refine ⟨fun E ↦ ?_⟩
    let modR : NonUnitalModule R R :=
      { smul := (· * ·)
        smul_assoc := mul_assoc
        smul_add := mul_add
        add_smul := add_mul }
    let selfModR : UnitalTorsionFreeMod.{0, 0} R :=
      { carrier := R
        module := modR
        isUnital := by
          apply le_antisymm le_top
          intro x _
          exact AddSubgroup.subset_closure ⟨1, x, (one_mul x).symm⟩
        isTorsionFree := fun x hx ↦ (one_mul x).symm.trans (hx 1) }
    let zeroHomR : selfModR ⟶ selfModR :=
      { toFun := fun _ ↦ 0
        map_zero' := rfl
        map_add' := fun _ _ ↦ (add_zero 0).symm
        map_smul' := fun r _ ↦ (mul_zero r).symm }
    have hne : (𝟙 selfModR : selfModR ⟶ selfModR) ≠ zeroHomR := fun heq ↦
      skewCounterR_one_ne_zero (congrArg (fun f : selfModR ⟶ selfModR ↦ f.toFun 1) heq)
    let Y := E.functor.obj selfModR
    have hY_zero : ∀ y : Y.carrier, y = 0 := fun y ↦
      Y.isTorsionFree y fun t ↦ by
        rw [skewCounterT_eq_zero t, NonUnitalModule.zero_smul]
    have hmap_eq : E.functor.map (𝟙 selfModR) = E.functor.map zeroHomR :=
      NonUnitalLinearMap.ext fun y ↦ (hY_zero _).trans (hY_zero _).symm
    exact hne (E.functor.map_injective hmap_eq)
  rcases hdisp with ⟨ctx, hunital, hsurj⟩ | hE
  · exact hno_equiv.false (ctx.categoryEquiv hunital hsurj)
  · exact hE.elim hno_equiv.false

end CounterexampleSkewMorita

end Papers.arxiv_2402_16758
