module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: AliReza Olfati and Eliza Wajch,
   "Characterizations of $\mathbb{N}$-compactness and realcompactness via ultrafilters in the
   absence of the axiom of choice", arXiv:2408.01461 (v1), https://arxiv.org/abs/2408.01461.
   Original paper copyright (c) 2024 AliReza Olfati and Eliza Wajch, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2408_01461.SetFamilies
public import Mathlib.Order.PrimeIdeal

import PaperLib.Order.BooleanAlgebra.Quotient

/-!
# Weak Choice Principles: $\mathbf{BPI}$, $\mathbf{CMC}$, and $\mathbf{A}(\delta\delta)$

This module formalizes Definition 1.5 and Remark 1.6 of Olfati and Wajch (`arXiv:2408.01461v1`),
expressing the weak choice principles used across Sections 3--6 and proving their choice-free
inter-implications:

1. `BooleanPrimeIdealTheorem` ($\mathbf{BPI}$, Howard--Rubin Form 14),
   `TychonoffHausdorffProductPrinciple` (Form 14 J), and `CantorCubeCompactnessPrinciple`
   (Form 14 K), together with choice-free proofs of their mutual equivalences.
2. `CountableMultipleChoice` ($\mathbf{CMC}$, Howard--Rubin Form 126) and `DeltaDeltaPrinciple`
   ($\mathbf{A}(\delta\delta)$, Keremedis--Olfati--Wajch), together with a choice-free proof of
   $\mathbf{CMC} \implies \mathbf{A}(\delta\delta)$.

## Main declarations

- `BooleanPrimeIdealTheorem`, `CountableMultipleChoice`, `DeltaDeltaPrinciple`,
  `TychonoffHausdorffProductPrinciple`, `CantorCubeCompactnessPrinciple`
- `CountableMultipleChoice.deltaDeltaPrinciple`
- `booleanPrimeIdealTheorem_iff_tychonoffHausdorffProductPrinciple`
- `booleanPrimeIdealTheorem_iff_cantorCubeCompactnessPrinciple`

## Source correspondence

- `main.tex` (`\label{s1:d5}` & `\label{s1:r6}`):
  `BooleanPrimeIdealTheorem`, `not_exists_isPrime_ideal_punit`, `CountableMultipleChoice`,
  `DeltaDeltaPrinciple`, `CountableMultipleChoice.deltaDeltaPrinciple`,
  `TychonoffHausdorffProductPrinciple`, `CantorCubeCompactnessPrinciple`,
  `booleanPrimeIdealTheorem_iff_tychonoffHausdorffProductPrinciple`,
  `booleanPrimeIdealTheorem_iff_cantorCubeCompactnessPrinciple`.
-/

@[expose] public section

namespace Papers.arxiv_2408_01461

open Filter Function Set Topology

universe u

/-! ### 1. Boolean Prime Ideal Theorem ($\mathbf{BPI}$) and Tychonoff / Cantor equivalences -/

section BooleanPrimeIdeal

/-- **Boolean Prime Ideal Theorem ($\mathbf{BPI}$)** in universe `u` (Howard--Rubin Form 14):
every nontrivial Boolean algebra in `Type u` has a prime ideal. -/
abbrev BooleanPrimeIdealTheorem.{u'} :=
  ∀ (B : Type u') [BooleanAlgebra B] [Nontrivial B], ∃ J : Order.Ideal B, J.IsPrime
theorem booleanPrimeIdealTheorem_def :
    BooleanPrimeIdealTheorem.{u} =
      ∀ (B : Type u) [BooleanAlgebra B] [Nontrivial B], ∃ J : Order.Ideal B, J.IsPrime := rfl
theorem booleanPrimeIdealTheorem_iff :
    BooleanPrimeIdealTheorem.{u} ↔
      ∀ (B : Type u) [BooleanAlgebra B] [Nontrivial B], ∃ J : Order.Ideal B, J.IsPrime := Iff.rfl

/-- Non-vacuity witness: the one-element Boolean algebra `PUnit` has no prime ideal. -/
theorem not_exists_isPrime_ideal_punit : ¬ ∃ J : Order.Ideal PUnit, J.IsPrime := fun ⟨J, hJ⟩ ↦
  Order.Ideal.isProper_iff_top_notMem.mp hJ.toIsProper
    (Subsingleton.elim (⊤ : PUnit) ⊥ ▸ J.bot_mem)

/-- Under standard Lean axioms, `BooleanPrimeIdealTheorem` holds in every universe `u`. -/
theorem booleanPrimeIdealTheorem : BooleanPrimeIdealTheorem.{u} := fun B _ _ ↦ by
  have hprop : (⊥ : Order.Ideal B).IsProper := by
    rw [← Order.Ideal.principal_bot, Order.Ideal.isProper_principal_iff]; exact bot_ne_top
  obtain ⟨M, _, hM⟩ := hprop.exists_le_maximal
  exact ⟨M, @Order.Ideal.IsMaximal.isPrime B _ M hM⟩

/-- Under `BooleanPrimeIdealTheorem.{u}`, every proper ideal `J₀` of a Boolean algebra `B : Type u`
is contained in a prime ideal `J ≥ J₀` (via the quotient `J₀.BooleanQuotient`). -/
theorem BooleanPrimeIdealTheorem.exists_isPrime_ge (hBPI : BooleanPrimeIdealTheorem.{u})
    {B : Type u} [BooleanAlgebra B] (J₀ : Order.Ideal B) [hprop : J₀.IsProper] :
    ∃ J : Order.Ideal B, J₀ ≤ J ∧ J.IsPrime := by
  have : Nontrivial J₀.BooleanQuotient :=
    Order.Ideal.nontrivial_booleanQuotient_iff_isProper.mpr hprop
  obtain ⟨K, hK⟩ := hBPI J₀.BooleanQuotient
  let J := Order.Ideal.quotientIdealOrderIso J₀ K
  have hproperJ : J.1.IsProper := by
    rw [Order.Ideal.isProper_iff_top_notMem]; change ¬ J₀.mkBooleanQuotient ⊤ ∈ K
    rw [TopHomClass.map_top J₀.mkBooleanQuotient]
    exact Order.Ideal.isProper_iff_top_notMem.mp hK.toIsProper
  refine ⟨J.1, J.2, @Order.Ideal.isPrime_of_mem_or_compl_mem B _ J.1 hproperJ fun {x} ↦ ?_⟩
  change J₀.mkBooleanQuotient x ∈ K ∨ J₀.mkBooleanQuotient xᶜ ∈ K
  have hcompl : J₀.mkBooleanQuotient xᶜ = (J₀.mkBooleanQuotient x)ᶜ := rfl
  rw [hcompl]; exact hK.mem_or_compl_mem

/-- **Tychonoff Product Principle for Compact Hausdorff Spaces** in universe `u` (Howard--Rubin
Form 14 J): every product of compact Hausdorff spaces indexed by `Type u` is compact. -/
def TychonoffHausdorffProductPrinciple.{u'} : Prop :=
  ∀ (J : Type u') (X : J → Type u') [∀ j, TopologicalSpace (X j)]
    [∀ j, CompactSpace (X j)] [∀ j, T2Space (X j)], CompactSpace (∀ j, X j)
theorem tychonoffHausdorffProductPrinciple_def :
    TychonoffHausdorffProductPrinciple.{u} =
      ∀ (J : Type u) (X : J → Type u) [∀ j, TopologicalSpace (X j)]
        [∀ j, CompactSpace (X j)] [∀ j, T2Space (X j)], CompactSpace (∀ j, X j) := rfl
@[simp, grind =] theorem tychonoffHausdorffProductPrinciple_iff :
    TychonoffHausdorffProductPrinciple.{u} ↔
      ∀ (J : Type u) (X : J → Type u) [∀ j, TopologicalSpace (X j)]
        [∀ j, CompactSpace (X j)] [∀ j, T2Space (X j)], CompactSpace (∀ j, X j) := Iff.rfl

/-- **Cantor Cube Compactness Principle** in universe `u` (Howard--Rubin Form 14 K): every Cantor
cube `J → Bool` (`J : Type u`) is compact. -/
def CantorCubeCompactnessPrinciple.{u'} : Prop := ∀ (J : Type u'), CompactSpace (J → Bool)
theorem cantorCubeCompactnessPrinciple_def :
    CantorCubeCompactnessPrinciple.{u} = ∀ (J : Type u), CompactSpace (J → Bool) := rfl
@[simp, grind =] theorem cantorCubeCompactnessPrinciple_iff :
    CantorCubeCompactnessPrinciple.{u} ↔ ∀ (J : Type u), CompactSpace (J → Bool) := Iff.rfl

/-- Compactness of all products of compact Hausdorff spaces in universe `u` implies compactness of
all Cantor cubes `J → Bool`. -/
theorem TychonoffHausdorffProductPrinciple.cantorCubeCompactnessPrinciple
    (hTych : TychonoffHausdorffProductPrinciple.{u}) : CantorCubeCompactnessPrinciple.{u} := by
  intro J
  have : CompactSpace (ULift.{u} Bool) := Homeomorph.ulift.symm.compactSpace
  have : T2Space (ULift.{u} Bool) := Homeomorph.ulift.isEmbedding.t2Space
  have : CompactSpace (J → ULift.{u} Bool) := hTych J (fun _ ↦ ULift.{u} Bool)
  exact (Homeomorph.piCongrRight fun _ : J ↦ Homeomorph.ulift).compactSpace

private lemma exists_minterm_of_finset {B : Type u} [BooleanAlgebra B] [Nontrivial B]
    (T : Finset B) : ∃ m : B, m ≠ ⊥ ∧ ∀ t ∈ T, m ≤ t ∨ m ≤ tᶜ := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨⊤, top_ne_bot, by simp⟩
  | insert a s _ ih =>
    obtain ⟨m, hm, hs⟩ := ih
    have hsplit : (m ⊓ a) ⊔ (m ⊓ aᶜ) = m := by rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
    by_cases hma : m ⊓ a = ⊥
    · refine ⟨m ⊓ aᶜ, fun h0 ↦ hm (by rw [← hsplit, hma, h0, bot_sup_eq]), fun t ht ↦ ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | hts
      · exact Or.inr inf_le_right
      · exact (hs t hts).imp (inf_le_left.trans ·) (inf_le_left.trans ·)
    · refine ⟨m ⊓ a, hma, fun t ht ↦ ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | hts
      · exact Or.inl inf_le_right
      · exact (hs t hts).imp (inf_le_left.trans ·) (inf_le_left.trans ·)

private inductive BoolHomConstraint (B : Type u) : Type u
  | top | bot | inf (a b : B) | sup (a b : B)

private def boolHomConstraintSet {B : Type u} [BooleanAlgebra B] :
    BoolHomConstraint B → Set (B → Bool)
  | .top => {g | g ⊤ = true}
  | .bot => {g | g ⊥ = false}
  | .inf a b => {g | g (a ⊓ b) = (g a && g b)}
  | .sup a b => {g | g (a ⊔ b) = (g a || g b)}

private lemma isClosed_boolHomConstraintSet {B : Type u} [BooleanAlgebra B]
    (c : BoolHomConstraint B) : IsClosed (boolHomConstraintSet c) := by
  cases c with
  | top => exact isClosed_eq (continuous_apply ⊤) continuous_const
  | bot => exact isClosed_eq (continuous_apply ⊥) continuous_const
  | inf a b =>
    have hc : Continuous (fun p : Bool × Bool ↦ p.1 && p.2) := continuous_of_discreteTopology
    have hpair : Continuous (fun g : B → Bool ↦ (g a, g b)) :=
      (continuous_apply a).prodMk (continuous_apply b)
    exact isClosed_eq (continuous_apply (a ⊓ b)) (hc.comp hpair)
  | sup a b =>
    have hc : Continuous (fun p : Bool × Bool ↦ p.1 || p.2) := continuous_of_discreteTopology
    have hpair : Continuous (fun g : B → Bool ↦ (g a, g b)) :=
      (continuous_apply a).prodMk (continuous_apply b)
    exact isClosed_eq (continuous_apply (a ⊔ b)) (hc.comp hpair)

/-- Compactness of all Cantor cubes `J → Bool` implies `BooleanPrimeIdealTheorem.{u}`. -/
theorem CantorCubeCompactnessPrinciple.booleanPrimeIdealTheorem
    (hCantor : CantorCubeCompactnessPrinciple.{u}) : BooleanPrimeIdealTheorem.{u} := by
  intro B _ _; have : CompactSpace (B → Bool) := hCantor B
  have hex : ∃ g : B → Bool, ∀ c : BoolHomConstraint B, g ∈ boolHomConstraintSet c := by
    by_contra hno
    have hdisj : Disjoint (univ : Set (B → Bool))
        (⋂ c : BoolHomConstraint B, boolHomConstraintSet c) := by
      rw [disjoint_iff_inter_eq_empty, univ_inter, eq_empty_iff_forall_notMem]
      exact fun g hg ↦ hno ⟨g, fun c ↦ mem_iInter.mp hg c⟩
    obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subfamily_closed
      boolHomConstraintSet isClosed_boolHomConstraintSet hdisj
    classical
    let elemOf : BoolHomConstraint B → Finset B
      | .top | .bot => ∅
      | .inf a _ | .sup a _ => {a}
    obtain ⟨m, hm, hT⟩ := exists_minterm_of_finset (S.biUnion elemOf)
    let g : B → Bool := fun x ↦ @decide (m ≤ x) (Classical.propDecidable (m ≤ x))
    refine Set.disjoint_left.mp hS (mem_univ g) (mem_iInter₂.mpr fun c hcS ↦ ?_)
    cases c with
    | top => change @decide (m ≤ ⊤) _ = true; simp
    | bot => change @decide (m ≤ ⊥) _ = false; simp [hm]
    | inf a b =>
      change @decide (m ≤ a ⊓ b) _ = (@decide (m ≤ a) _ && @decide (m ≤ b) _); simp [le_inf_iff]
    | sup a b =>
      change @decide (m ≤ a ⊔ b) _ = (@decide (m ≤ a) _ || @decide (m ≤ b) _)
      have haT : a ∈ S.biUnion elemOf :=
        Finset.mem_biUnion.mpr ⟨.sup a b, hcS, Finset.mem_singleton_self a⟩
      have hiff : m ≤ a ⊔ b ↔ m ≤ a ∨ m ≤ b := by
        refine ⟨fun hab ↦ ?_, fun h ↦ h.elim (·.trans le_sup_left) (·.trans le_sup_right)⟩
        rcases hT a haT with hma | hmac
        · exact Or.inl hma
        · exact Or.inr <| (le_inf hmac hab).trans <| by
            rw [inf_sup_left, compl_inf_eq_bot, bot_sup_eq]; exact inf_le_right
      simp [hiff]
  obtain ⟨g, hg⟩ := hex
  have hg_mono : Monotone g := fun a b hab ↦ by
    have h : g (a ⊓ b) = (g a && g b) := hg (.inf a b); rw [inf_eq_left.mpr hab] at h
    cases hga : g a <;> cases hgb : g b
    · exact le_rfl
    · exact Bool.false_le _
    · rw [hga, hgb] at h; cases h
    · exact le_rfl
  let J : Order.Ideal B :=
    { carrier := {x : B | g x = false}
      lower' := fun {x y} (hyx : y ≤ x) (hx : g x = false) ↦ show g y = false by
        have hle := hg_mono hyx
        cases hgy : g y
        · rfl
        · rw [hgy, hx] at hle; exact absurd hle (by decide)
      nonempty' := ⟨⊥, hg .bot⟩
      directed' := fun x (hx : g x = false) y (hy : g y = false) ↦
        ⟨x ⊔ y, show g (x ⊔ y) = false by
          have hs : g (x ⊔ y) = (g x || g y) := hg (.sup x y)
          rw [hs, hx, hy]; rfl, le_sup_left, le_sup_right⟩ }
  have hJprop : J.IsProper := by
    rw [Order.Ideal.isProper_iff_top_notMem]; change ¬ g ⊤ = false
    have htop : g ⊤ = true := hg .top; rw [htop]; decide
  refine ⟨J, @Order.Ideal.isPrime_of_mem_or_compl_mem B _ J hJprop fun {x} ↦ ?_⟩
  rcases Bool.eq_false_or_eq_true (g x) with hx | hx
  · refine Or.inr (show g xᶜ = false by
      have hbot : g (x ⊓ xᶜ) = false := by rw [inf_compl_eq_bot]; exact hg .bot
      have hinf : g (x ⊓ xᶜ) = (g x && g xᶜ) := hg (.inf x xᶜ)
      rw [hinf, hx] at hbot
      cases hxc : g xᶜ
      · rfl
      · rw [hxc] at hbot; cases hbot)
  · exact Or.inl hx

/-- `BooleanPrimeIdealTheorem.{u}` implies `TychonoffHausdorffProductPrinciple.{u}`. -/
theorem BooleanPrimeIdealTheorem.tychonoffHausdorffProductPrinciple
    (hBPI : BooleanPrimeIdealTheorem.{u}) : TychonoffHausdorffProductPrinciple.{u} := by
  intro J X _ _ _; refine ⟨fun ℱ hℱ _ ↦ ?_⟩
  let Y : Type u := ∀ j, X j
  let J₀ : Order.Ideal (Set Y) :=
    { carrier := {A : Set Y | Aᶜ ∈ ℱ}
      lower' := fun {A B} hAB hB ↦ Filter.mem_of_superset hB (compl_subset_compl.mpr hAB)
      nonempty' := ⟨∅, by simp⟩
      directed' := fun A hA B hB ↦
        ⟨A ∪ B, show (A ∪ B)ᶜ ∈ ℱ by rw [compl_union]; exact Filter.inter_mem hA hB,
          subset_union_left, subset_union_right⟩ }
  have : J₀.IsProper := by
    rw [Order.Ideal.isProper_iff_top_notMem]; intro htop
    exact hℱ.ne (empty_mem_iff_bot.mp (compl_univ ▸ (htop : (univ : Set Y)ᶜ ∈ ℱ)))
  obtain ⟨K, hJ₀K, hKprime⟩ := hBPI.exists_isPrime_ge J₀
  let F : Filter Y :=
    { sets := {A : Set Y | A ∉ K}
      univ_sets := Order.Ideal.isProper_iff_top_notMem.mp hKprime.toIsProper
      sets_of_superset := fun {A B} hA hAB hBK ↦ hA (K.lower hAB hBK)
      inter_sets := fun {A B} hA hB hABK ↦ (hKprime.mem_or_mem hABK).elim hA hB }
  have hF_neBot : F.NeBot := ⟨fun hbot ↦ (empty_mem_iff_bot.mpr hbot) K.bot_mem⟩
  have hF_le : F ≤ ℱ := fun A hA hAK ↦
    Order.Ideal.isProper_iff_top_notMem.mp hKprime.toIsProper
      (by simpa [union_compl_self] using K.sup_mem hAK (hJ₀K (show Aᶜᶜ ∈ ℱ by simpa using hA)))
  have hF_ultra : ∀ A : Set Y, A ∈ F ∨ Aᶜ ∈ F := fun A ↦ by
    by_cases hAK : A ∈ K
    · exact Or.inr fun hAcK ↦ Order.Ideal.isProper_iff_top_notMem.mp hKprime.toIsProper
        (by simpa [union_compl_self] using K.sup_mem hAK hAcK)
    · exact Or.inl hAK
  have hcoord : ∀ j : J, ∃! x : X j, Filter.map (fun y : Y ↦ y j) F ≤ 𝓝 x := fun j ↦ by
    have : (Filter.map (fun y : Y ↦ y j) F).NeBot := hF_neBot.map _
    obtain ⟨x, _, hx⟩ := (isCompact_univ : IsCompact (univ : Set (X j)))
      (f := Filter.map (fun y : Y ↦ y j) F) (by simp)
    have hle : Filter.map (fun y : Y ↦ y j) F ≤ 𝓝 x := fun U hU ↦ by
      by_contra hnot
      have hUc : Uᶜ ∈ Filter.map (fun y : Y ↦ y j) F :=
        (hF_ultra ((fun y : Y ↦ y j) ⁻¹' U)).resolve_left hnot
      exact hx.ne <| empty_mem_iff_bot.mp <| by
        rw [← inter_compl_self U]; exact inter_mem_inf hU hUc
    exact ⟨x, hle, fun _ hx' ↦ tendsto_nhds_unique hx' hle⟩
  choose x hx _ using hcoord
  have hF_nhds : F ≤ 𝓝 x := by rw [nhds_pi]; exact le_pi.mpr hx
  exact ⟨x, mem_univ x, hF_neBot.mono (le_inf hF_nhds hF_le)⟩

/-- Equivalence of `BooleanPrimeIdealTheorem` ($\mathbf{BPI}$) with the Tychonoff product theorem
for compact Hausdorff spaces in universe `u`. -/
theorem booleanPrimeIdealTheorem_iff_tychonoffHausdorffProductPrinciple :
    BooleanPrimeIdealTheorem.{u} ↔ TychonoffHausdorffProductPrinciple.{u} :=
  ⟨BooleanPrimeIdealTheorem.tychonoffHausdorffProductPrinciple,
    fun h ↦ h.cantorCubeCompactnessPrinciple.booleanPrimeIdealTheorem⟩

/-- Equivalence of `BooleanPrimeIdealTheorem` ($\mathbf{BPI}$) with compactness of all Cantor cubes
in universe `u`. -/
theorem booleanPrimeIdealTheorem_iff_cantorCubeCompactnessPrinciple :
    BooleanPrimeIdealTheorem.{u} ↔ CantorCubeCompactnessPrinciple.{u} :=
  ⟨fun h ↦ h.tychonoffHausdorffProductPrinciple.cantorCubeCompactnessPrinciple,
    CantorCubeCompactnessPrinciple.booleanPrimeIdealTheorem⟩

end BooleanPrimeIdeal

/-! ### 2. Countable Axiom of Multiple Choice ($\mathbf{CMC}$) and $\mathbf{A}(\delta\delta)$ -/

section CountableMultipleChoice

/-- **Countable Axiom of Multiple Choice ($\mathbf{CMC}$)** in universe `u` (Howard--Rubin
Form 126): every countable family $A : \mathbb{N} \to \mathcal{P}(\alpha)$ of nonempty subsets of
$\alpha : \mathrm{Type}\ u$ admits a sequence of nonempty finite subsets $F_n \subseteq A_n$. -/
def CountableMultipleChoice.{u'} : Prop :=
  ∀ {α : Type u'} (A : ℕ → Set α), (∀ n, (A n).Nonempty) →
    ∃ F : ℕ → Set α, ∀ n, (F n).Finite ∧ (F n).Nonempty ∧ F n ⊆ A n
theorem countableMultipleChoice_def :
    CountableMultipleChoice.{u} =
      ∀ {α : Type u} (A : ℕ → Set α), (∀ n, (A n).Nonempty) →
        ∃ F : ℕ → Set α, ∀ n, (F n).Finite ∧ (F n).Nonempty ∧ F n ⊆ A n := rfl
@[simp, grind =] theorem countableMultipleChoice_iff :
    CountableMultipleChoice.{u} ↔
      ∀ {α : Type u} (A : ℕ → Set α), (∀ n, (A n).Nonempty) →
        ∃ F : ℕ → Set α, ∀ n, (F n).Finite ∧ (F n).Nonempty ∧ F n ⊆ A n := Iff.rfl

/-- Equivalence of `CountableMultipleChoice` with `Finset`-valued multiple choice functions. -/
theorem countableMultipleChoice_iff_finset :
    CountableMultipleChoice.{u} ↔
      ∀ {α : Type u} (A : ℕ → Set α), (∀ n, (A n).Nonempty) →
        ∃ F : ℕ → Finset α, ∀ n, (F n).Nonempty ∧ (↑(F n) : Set α) ⊆ A n := by
  rw [countableMultipleChoice_iff]; refine ⟨fun hCMC _ A hA ↦ ?_, fun h _ A hA ↦ ?_⟩
  · obtain ⟨F, hF⟩ := hCMC A hA
    exact ⟨fun n ↦ (hF n).1.toFinset, fun n ↦
      ⟨(hF n).1.toFinset_nonempty.mpr (hF n).2.1, by simpa using (hF n).2.2⟩⟩
  · obtain ⟨F, hF⟩ := h A hA
    exact ⟨fun n ↦ ↑(F n), fun n ↦
      ⟨(F n).finite_toSet, Finset.coe_nonempty.mpr (hF n).1, (hF n).2⟩⟩

/-- Equivalence of `CountableMultipleChoice` with dependent `ℕ`-indexed families of nonempty
types. -/
theorem countableMultipleChoice_iff_forall_type :
    CountableMultipleChoice.{u} ↔
      ∀ (X : ℕ → Type u), (∀ n, Nonempty (X n)) →
        ∃ F : ∀ n, Set (X n), ∀ n, (F n).Finite ∧ (F n).Nonempty := by
  rw [countableMultipleChoice_iff]; refine ⟨fun hCMC X hX ↦ ?_, fun h _ A hA ↦ ?_⟩
  · obtain ⟨G, hG⟩ := hCMC (fun n ↦ Sigma.mk n '' (univ : Set (X n)))
      fun n ↦ let ⟨x⟩ := hX n; ⟨⟨n, x⟩, ⟨x, mem_univ x, rfl⟩⟩
    refine ⟨fun n ↦ Sigma.mk n ⁻¹' G n, fun n ↦ ⟨(hG n).1.preimage sigma_mk_injective.injOn, ?_⟩⟩
    obtain ⟨z, hzG⟩ := (hG n).2.1; obtain ⟨y, _, hyz⟩ := (hG n).2.2 hzG
    exact ⟨y, by change Sigma.mk n y ∈ G n; rwa [hyz]⟩
  · obtain ⟨F, hF⟩ := h (fun n ↦ ↥(A n)) fun n ↦ (hA n).to_subtype
    exact ⟨fun n ↦ Subtype.val '' F n, fun n ↦ ⟨(hF n).1.image _, (hF n).2.image _,
      by rintro _ ⟨x, _, rfl⟩; exact x.2⟩⟩

/-- Under standard Lean axioms, `CountableMultipleChoice` holds in every universe `u`. -/
theorem countableMultipleChoice : CountableMultipleChoice.{u} := fun A hA ↦ by
  choose x hx using hA
  exact ⟨fun n ↦ {x n}, fun n ↦
    ⟨finite_singleton _, singleton_nonempty _, singleton_subset_iff.mpr (hx n)⟩⟩

/-- **Principle $\mathbf{A}(\delta\delta)$** in universe `u` (Keremedis--Olfati--Wajch): for every
type $X : \mathrm{Type}\ u$, every family $\mathcal{A} \subseteq \mathcal{P}(X)$ closed under binary
unions and intersections, and every sequence $\mathcal{U}$ of nonempty countable subfamilies of
$\mathcal{A}$, there exists $V : \mathbb{N} \to \mathbb{N} \to \mathcal{P}(X)$ in $\mathcal{A}$ with
$\bigcap \mathcal{U}_n = \bigcap_m V_{m, n}$ for every $n$. -/
def DeltaDeltaPrinciple.{u'} : Prop :=
  ∀ (X : Type u') (𝒜 : Set (Set X)),
    (∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ∪ B ∈ 𝒜) → (∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ∩ B ∈ 𝒜) →
    ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ⊆ 𝒜 ∧ (𝒰 n).Countable ∧ (𝒰 n).Nonempty) →
      ∃ V : ℕ → ℕ → Set X, (∀ m n, V m n ∈ 𝒜) ∧ ∀ n, ⋂₀ (𝒰 n) = ⋂ m, V m n
theorem deltaDeltaPrinciple_def :
    DeltaDeltaPrinciple.{u} =
      ∀ (X : Type u) (𝒜 : Set (Set X)),
        (∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ∪ B ∈ 𝒜) → (∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ∩ B ∈ 𝒜) →
        ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ⊆ 𝒜 ∧ (𝒰 n).Countable ∧ (𝒰 n).Nonempty) →
          ∃ V : ℕ → ℕ → Set X, (∀ m n, V m n ∈ 𝒜) ∧ ∀ n, ⋂₀ (𝒰 n) = ⋂ m, V m n := rfl
@[simp, grind =] theorem deltaDeltaPrinciple_iff :
    DeltaDeltaPrinciple.{u} ↔
      ∀ (X : Type u) (𝒜 : Set (Set X)),
        (∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ∪ B ∈ 𝒜) → (∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ∩ B ∈ 𝒜) →
        ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ⊆ 𝒜 ∧ (𝒰 n).Countable ∧ (𝒰 n).Nonempty) →
          ∃ V : ℕ → ℕ → Set X, (∀ m n, V m n ∈ 𝒜) ∧ ∀ n, ⋂₀ (𝒰 n) = ⋂ m, V m n := Iff.rfl

private def cumulInter {X : Type u} (f : ℕ → Set X) : ℕ → Set X
  | 0 => f 0
  | m + 1 => cumulInter f m ∩ f (m + 1)

private lemma cumulInter_mem {X : Type u} {𝒜 : Set (Set X)}
    (hinter : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ∩ B ∈ 𝒜) {f : ℕ → Set X} (hf : ∀ m, f m ∈ 𝒜) :
    ∀ m, cumulInter f m ∈ 𝒜
  | 0 => hf 0
  | m + 1 => hinter _ (cumulInter_mem hinter hf m) _ (hf (m + 1))

private lemma antitone_cumulInter {X : Type u} (f : ℕ → Set X) : Antitone (cumulInter f) :=
  antitone_nat_of_succ_le fun _ ↦ inter_subset_left

private lemma cumulInter_subset_self {X : Type u} (f : ℕ → Set X) :
    ∀ m, cumulInter f m ⊆ f m
  | 0 => Subset.rfl
  | _ + 1 => inter_subset_right

private lemma iInter_cumulInter {X : Type u} (f : ℕ → Set X) :
    (⋂ m, cumulInter f m) = ⋂ m, f m := by
  refine Subset.antisymm (iInter_mono (cumulInter_subset_self f)) (subset_iInter fun m x hx ↦ ?_)
  induction m with
  | zero => exact mem_iInter.mp hx 0
  | succ k ih => exact ⟨ih, mem_iInter.mp hx (k + 1)⟩

/-- **$\mathbf{CMC}$ implies $\mathbf{A}(\delta\delta)$**: proved genuinely from `hCMC` via finite
families of antitone cumulative-intersection enumerations without invoking global choice. -/
theorem CountableMultipleChoice.deltaDeltaPrinciple (hCMC : CountableMultipleChoice.{u}) :
    DeltaDeltaPrinciple.{u} := by
  intro X 𝒜 hunion hinter 𝒰 h𝒰
  let G : ℕ → Set (ℕ → Set X) := fun n ↦
    {g : ℕ → Set X | Antitone g ∧ (∀ m, g m ∈ 𝒜) ∧ (⋂ m, g m) = ⋂₀ (𝒰 n)}
  have hG_ne : ∀ n, (G n).Nonempty := fun n ↦ by
    obtain ⟨f, hf⟩ := (h𝒰 n).2.1.exists_eq_range (h𝒰 n).2.2
    refine ⟨cumulInter f, antitone_cumulInter f,
      cumulInter_mem hinter fun m ↦ (h𝒰 n).1 (hf ▸ mem_range_self m), ?_⟩
    rw [iInter_cumulInter, ← sInter_range, ← hf]
  obtain ⟨F, hF⟩ := countableMultipleChoice_iff_finset.mp hCMC G hG_ne
  refine ⟨fun m n ↦ ⋃ g ∈ F n, g m,
    fun m n ↦ biUnion_mem_of_nonempty (hF n).1 hunion fun g hg ↦ ((hF n).2 hg).2.1 m, fun n ↦ ?_⟩
  refine Subset.antisymm ?_ fun x hx ↦ ?_
  · obtain ⟨g₀, hg₀⟩ := (hF n).1
    refine subset_iInter fun m x hx ↦ mem_biUnion hg₀ ?_
    rw [← ((hF n).2 hg₀).2.2] at hx; exact mem_iInter.mp hx m
  · by_contra hx_not
    have hex_m : ∀ g ∈ F n, ∃ m, x ∉ g m := fun g hg ↦ by
      have hnot : x ∉ ⋂ m, g m := ((hF n).2 hg).2.2.symm ▸ hx_not
      rw [mem_iInter] at hnot; push Not at hnot; exact hnot
    classical
    let M : ℕ := (F n).attach.sup fun g ↦ Nat.find (hex_m g.1 g.2)
    obtain ⟨g, hg, hxgM⟩ := mem_iUnion₂.mp (mem_iInter.mp hx M)
    have hle : Nat.find (hex_m g hg) ≤ M :=
      Finset.le_sup (f := fun z : {g // g ∈ F n} ↦ Nat.find (hex_m z.1 z.2))
        (Finset.mem_attach (F n) ⟨g, hg⟩)
    exact Nat.find_spec (hex_m g hg) (((hF n).2 hg).1 hle hxgM)

/-- Under standard Lean axioms, `DeltaDeltaPrinciple` holds in every universe `u`. -/
theorem deltaDeltaPrinciple : DeltaDeltaPrinciple.{u} :=
  countableMultipleChoice.deltaDeltaPrinciple

end CountableMultipleChoice

end Papers.arxiv_2408_01461
