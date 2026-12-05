module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Konstantin Kovalyov, "Axiomatization of Büchi arithmetic", arXiv:2411.03043,
https://arxiv.org/abs/2411.03043. Original paper copyright (c) 2024 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2411.03043/README.md. -/

public import PaperLib.ModelTheory.Arithmetic.FirstOrderProof
public import PaperLib.ModelTheory.Buchi.Language
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic

import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Zapryagaev's Incompleteness Theorem for Presburger Arithmetic with Weak $V_2$ Axioms

This module formalizes Zapryagaev's negative result (quoted in Konstantin Kovalyov,
*Axiomatization of Büchi arithmetic*, `arXiv:2411.03043`) showing that combining the complete
Presburger theory of `ℕ` with the standard algebraic axioms for $V_2$—namely
$V_2(x) = 0 \leftrightarrow x = 0$, $x\text{ odd} \to V_2(x) = 1$, and
$x = t + t \to V_2(x) = V_2(t) + V_2(t)$—yields an incomplete theory in `Language.buchi`.

Specifically, the true base-$2$ Büchi sentence
$$V_2(x) = x \to \neg \exists y\, (x < y < x + x \wedge V_2(y) = y)$$
holds in the standard model `(ℕ, buchiStructureNat 2)`, yet fails in a nonstandard ultrapower
model `ZapryagaevModel` whose valuation `zapryagaevVp` coincides with the identity on the
$2^{\mathbb{Z}}$-orbits of two nonstandard elements $a = [(2^n)]_U$ and $b = [(3 \cdot 2^n)]_U$
and agrees with the ultraproduct valuation $V_2^*$ elsewhere.

## Main declarations

- **Zapryagaev's theory and separator sentence**:
  `Papers.arxiv_2411_03043.zapryagaevPresburgerAxioms`,
  `Papers.arxiv_2411_03043.zapryagaevV2Zero`,
  `Papers.arxiv_2411_03043.zapryagaevV2Odd`,
  `Papers.arxiv_2411_03043.zapryagaevV2Double`,
  `Papers.arxiv_2411_03043.zapryagaevTheory`,
  `Papers.arxiv_2411_03043.zapryagaevSeparator`.
- **Standard-model verification**:
  `Papers.arxiv_2411_03043.models_zapryagaevTheory_nat`,
  `Papers.arxiv_2411_03043.models_zapryagaevSeparator_nat`.
- **Nonstandard ultrapower countermodel**:
  `Papers.arxiv_2411_03043.ZapryagaevModel`,
  `Papers.arxiv_2411_03043.zapryagaevA`,
  `Papers.arxiv_2411_03043.zapryagaevB`,
  `Papers.arxiv_2411_03043.inTwoOrbit`,
  `Papers.arxiv_2411_03043.zapryagaevVp`,
  `Papers.arxiv_2411_03043.zapryagaevBuchiStructure`,
  `Papers.arxiv_2411_03043.models_zapryagaevTheory_zapryagaevModel`,
  `Papers.arxiv_2411_03043.not_realize_zapryagaevSeparator_zapryagaevModel`.
- **Incompleteness and unprovability results**:
  `Papers.arxiv_2411_03043.not_entails_zapryagaevSeparator`,
  `Papers.arxiv_2411_03043.not_entails_not_zapryagaevSeparator`,
  `Papers.arxiv_2411_03043.not_hilbertProves_zapryagaevSeparator`,
  `Papers.arxiv_2411_03043.zapryagaevTheory_isSatisfiable`,
  `Papers.arxiv_2411_03043.zapryagaevTheory_not_isComplete`,
  `Papers.arxiv_2411_03043.exists_independent_zapryagaevTheory`.

## Source correspondence

- `main.tex`, Section 0 (Theorem 0.3, lines 98–112; reading
  the display's $V_p(y) = y$ as $V_2(y) = y$ per the base-$2$ statement and parenthetical
  explanation): all declarations in this module.
-/

@[expose] public section

namespace Papers.arxiv_2411_03043

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula FirstOrder.Buchi Filter
open PaperLib.FirstOrder.Language.Theory (HilbertProves)

/-! ### 1. Zapryagaev's Theory and Separating Sentence -/

/-- Every first-order Presburger sentence true in `ℕ`, translated into `Language.buchi`. -/
def zapryagaevPresburgerAxioms : Language.buchi.Theory :=
  presburgerToBuchiFormula '' (Language.presburger.completeTheory ℕ)

/-- Definitional equation unfolding `zapryagaevPresburgerAxioms`. -/
theorem zapryagaevPresburgerAxioms_def :
    zapryagaevPresburgerAxioms =
      presburgerToBuchiFormula '' (Language.presburger.completeTheory ℕ) := rfl

@[simp, grind =]
theorem mem_zapryagaevPresburgerAxioms_iff {ψ : Language.buchi.Sentence} :
    ψ ∈ zapryagaevPresburgerAxioms ↔
      ∃ φ ∈ Language.presburger.completeTheory ℕ, presburgerToBuchiFormula φ = ψ := Iff.rfl

/-- Axiom `(ii)`: $V_2(x) = 0 \leftrightarrow x = 0$. -/
def zapryagaevV2Zero : Language.buchi.Sentence :=
  ∀' ((vpTerm &0 =' 0) ⇔ (&0 =' 0))

/-- Definitional equation unfolding `zapryagaevV2Zero`. -/
theorem zapryagaevV2Zero_def :
    zapryagaevV2Zero = ∀' ((vpTerm &0 =' 0) ⇔ (&0 =' 0)) := rfl

/-- Axiom `(iii)`: $\neg \exists y\, (x = y + y) \to V_2(x) = 1$. -/
def zapryagaevV2Odd : Language.buchi.Sentence :=
  ∀' ((∼(∃' (&0 =' (&1 + &1)))) ⟹ (vpTerm &0 =' 1))

/-- Definitional equation unfolding `zapryagaevV2Odd`. -/
theorem zapryagaevV2Odd_def :
    zapryagaevV2Odd = ∀' ((∼(∃' (&0 =' (&1 + &1)))) ⟹ (vpTerm &0 =' 1)) := rfl

/-- Axiom `(iv)`: $x = t + t \to V_2(x) = V_2(t) + V_2(t)$. -/
def zapryagaevV2Double : Language.buchi.Sentence :=
  ∀' ∀' ((&0 =' (&1 + &1)) ⟹ (vpTerm &0 =' (vpTerm &1 + vpTerm &1)))

/-- Definitional equation unfolding `zapryagaevV2Double`. -/
theorem zapryagaevV2Double_def :
    zapryagaevV2Double =
      ∀' ∀' ((&0 =' (&1 + &1)) ⟹ (vpTerm &0 =' (vpTerm &1 + vpTerm &1))) := rfl

/-- Zapryagaev's theory in `Language.buchi`, consisting of all Presburger sentences true in `ℕ`
together with `zapryagaevV2Zero`, `zapryagaevV2Odd`, and `zapryagaevV2Double`. -/
def zapryagaevTheory : Language.buchi.Theory :=
  zapryagaevPresburgerAxioms ∪ {zapryagaevV2Zero, zapryagaevV2Odd, zapryagaevV2Double}

/-- Definitional equation unfolding `zapryagaevTheory`. -/
theorem zapryagaevTheory_def :
    zapryagaevTheory =
      zapryagaevPresburgerAxioms ∪ {zapryagaevV2Zero, zapryagaevV2Odd, zapryagaevV2Double} := rfl

/-- Separating base-$2$ Büchi sentence
$V_2(x) = x \to \neg \exists y\, (x < y < x + x \wedge V_2(y) = y)$, asserting that no fixed
point of $V_2$ lies strictly between $x$ and $x + x$ when $V_2(x) = x$. -/
def zapryagaevSeparator : Language.buchi.Sentence :=
  ∀' ((vpTerm &0 =' &0) ⟹
    ∼(∃' (leFormula (succTerm &0) &1 ⊓ leFormula (succTerm &1) (&0 + &0) ⊓
      (vpTerm &1 =' &1))))

/-- Definitional equation unfolding `zapryagaevSeparator`. -/
theorem zapryagaevSeparator_def :
    zapryagaevSeparator =
      ∀' ((vpTerm &0 =' &0) ⟹
        ∼(∃' (leFormula (succTerm &0) &1 ⊓ leFormula (succTerm &1) (&0 + &0) ⊓
          (vpTerm &1 =' &1)))) := rfl

private lemma snoc_zero_eval {M : Type*} (x : M) :
    (Fin.snoc (default : Fin 0 → M) x : Fin 1 → M) 0 = x := rfl

private lemma snoc₂_zero_eval {M : Type*} (x y : M) :
    (Fin.snoc (Fin.snoc (default : Fin 0 → M) x : Fin 1 → M) y : Fin 2 → M) 0 = x := by
  rw [Fin.snoc_apply_zero]; rfl

private lemma snoc₂_one_eval {M : Type*} (x y : M) :
    (Fin.snoc (Fin.snoc (default : Fin 0 → M) x : Fin 1 → M) y : Fin 2 → M) 1 = y := by
  rw [show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]

section RealizationAPI

variable (M : Type*) [Language.buchi.Structure M]

/-- Semantic characterization of `M ⊨ zapryagaevV2Zero`. -/
theorem realize_zapryagaevV2Zero_iff :
    M ⊨ zapryagaevV2Zero ↔ ∀ x : M, buchiVp M x = buchiZero M ↔ x = buchiZero M := by
  rw [zapryagaevV2Zero_def, Sentence.Realize, Formula.Realize]
  simp only [realize_all, realize_iff, realize_bdEqual, realize_vpTerm, realize_zero,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, snoc_zero_eval]

/-- Semantic characterization of `M ⊨ zapryagaevV2Odd`. -/
theorem realize_zapryagaevV2Odd_iff :
    M ⊨ zapryagaevV2Odd ↔
      ∀ x : M, (¬ ∃ y : M, x = buchiAdd M y y) → buchiVp M x = buchiSucc M (buchiZero M) := by
  rw [zapryagaevV2Odd_def, Sentence.Realize, Formula.Realize]
  simp only [realize_all, realize_imp, realize_not, realize_ex, realize_bdEqual, realize_add,
    realize_vpTerm, realize_one, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    snoc_zero_eval, snoc₂_zero_eval, snoc₂_one_eval]

/-- Semantic characterization of `M ⊨ zapryagaevV2Double`. -/
theorem realize_zapryagaevV2Double_iff :
    M ⊨ zapryagaevV2Double ↔
      ∀ x t : M, x = buchiAdd M t t → buchiVp M x = buchiAdd M (buchiVp M t) (buchiVp M t) := by
  rw [zapryagaevV2Double_def, Sentence.Realize, Formula.Realize]
  simp only [realize_all, realize_imp, realize_bdEqual, realize_add, realize_vpTerm,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, snoc₂_zero_eval, snoc₂_one_eval]

/-- Semantic characterization of `M ⊨ zapryagaevTheory`. -/
theorem models_zapryagaevTheory_iff :
    M ⊨ zapryagaevTheory ↔
      M ⊨ zapryagaevPresburgerAxioms ∧
        M ⊨ zapryagaevV2Zero ∧ M ⊨ zapryagaevV2Odd ∧ M ⊨ zapryagaevV2Double := by
  rw [zapryagaevTheory_def, Theory.model_union_iff, Theory.model_insert_iff,
    Theory.model_insert_iff, Theory.model_singleton_iff]

/-- Semantic characterization of `M ⊨ zapryagaevSeparator`. -/
theorem realize_zapryagaevSeparator_iff :
    M ⊨ zapryagaevSeparator ↔
      ∀ x : M, buchiVp M x = x →
        ¬ ∃ y : M,
          (∃ z : M, buchiAdd M (buchiSucc M x) z = y) ∧
          (∃ z : M, buchiAdd M (buchiSucc M y) z = buchiAdd M x x) ∧
          buchiVp M y = y := by
  rw [zapryagaevSeparator_def, Sentence.Realize, Formula.Realize]
  simp only [realize_all, realize_imp, realize_not, realize_ex, realize_inf, realize_bdEqual,
    realize_leFormula, realize_vpTerm, realize_succTerm, realize_add, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, snoc_zero_eval, snoc₂_zero_eval, snoc₂_one_eval, and_assoc]

end RealizationAPI

/-! ### 2. Satisfaction in the Standard Model `(ℕ, buchiStructureNat 2)` -/

section StandardNatModel

private lemma models_zapryagaevPresburgerAxioms_nat :
    @Theory.Model Language.buchi ℕ (buchiStructureNat 2) zapryagaevPresburgerAxioms := by
  let _ := buchiStructureNat 2
  rw [Theory.model_iff]
  rintro ψ ⟨φ, hφ, rfl⟩
  rw [Language.mem_completeTheory, Sentence.Realize, Formula.Realize] at hφ
  rw [Sentence.Realize, Formula.Realize, realize_presburgerToBuchiFormula_nat 2]
  simpa only [Subsingleton.elim (Empty.elim : Empty → ℕ) default] using hφ

private lemma models_zapryagaevV2Zero_nat :
    @Sentence.Realize Language.buchi ℕ (buchiStructureNat 2) zapryagaevV2Zero := by
  let _ := buchiStructureNat 2
  rw [realize_zapryagaevV2Zero_iff]
  intro x
  simp only [buchiVp_buchiStructureNat, buchiZero_buchiStructureNat]
  refine ⟨fun hx ↦ ?_, fun hx ↦ by subst hx; exact Nat.powVal_zero 2⟩
  by_contra hx0
  have hpos := Nat.powVal_pos 2 (Nat.pos_of_ne_zero hx0)
  omega

private lemma models_zapryagaevV2Odd_nat :
    @Sentence.Realize Language.buchi ℕ (buchiStructureNat 2) zapryagaevV2Odd := by
  let _ := buchiStructureNat 2
  rw [realize_zapryagaevV2Odd_iff]
  intro x hnot
  simp only [buchiVp_buchiStructureNat, buchiSucc_buchiStructureNat, buchiZero_buchiStructureNat,
    buchiAdd_buchiStructureNat] at hnot ⊢
  refine Nat.powVal_eq_one_of_not_dvd fun ⟨y, hy⟩ ↦ hnot ⟨y, ?_⟩
  omega

private lemma models_zapryagaevV2Double_nat :
    @Sentence.Realize Language.buchi ℕ (buchiStructureNat 2) zapryagaevV2Double := by
  let _ := buchiStructureNat 2
  rw [realize_zapryagaevV2Double_iff]
  intro x t hxt
  simp only [buchiVp_buchiStructureNat, buchiAdd_buchiStructureNat] at hxt ⊢
  rw [hxt, ← two_mul, Nat.powVal_mul_left (by decide), two_mul]

/-- The standard base-$2$ Büchi model `(ℕ, buchiStructureNat 2)` models `zapryagaevTheory`. -/
theorem models_zapryagaevTheory_nat :
    @Theory.Model Language.buchi ℕ (buchiStructureNat 2) zapryagaevTheory := by
  let _ := buchiStructureNat 2
  exact (models_zapryagaevTheory_iff ℕ).mpr
    ⟨models_zapryagaevPresburgerAxioms_nat, models_zapryagaevV2Zero_nat,
      models_zapryagaevV2Odd_nat, models_zapryagaevV2Double_nat⟩

/-- The separating sentence `zapryagaevSeparator` holds in the standard base-$2$ Büchi model
`(ℕ, buchiStructureNat 2)`. -/
theorem models_zapryagaevSeparator_nat :
    @Sentence.Realize Language.buchi ℕ (buchiStructureNat 2) zapryagaevSeparator := by
  let _ := buchiStructureNat 2
  rw [realize_zapryagaevSeparator_iff]
  rintro x hvx ⟨y, ⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩, hvy⟩
  simp only [buchiVp_buchiStructureNat, buchiAdd_buchiStructureNat,
    buchiSucc_buchiStructureNat] at hvx hz₁ hz₂ hvy
  have hx0 : 0 < x := by omega
  have hy0 : 0 < y := by omega
  obtain ⟨k, hk⟩ := (Nat.powVal_eq_self_iff (by decide : 2 ≤ 2) hx0).mp hvx
  obtain ⟨m, hm⟩ := (Nat.powVal_eq_self_iff (by decide : 2 ≤ 2) hy0).mp hvy
  have hlt₁ : 2 ^ k < 2 ^ m := by omega
  have hlt₂ : 2 ^ m < 2 ^ (k + 1) := by rw [pow_succ']; omega
  have hkm : k < m := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt₁
  have hmk : m < k + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt₂
  omega

end StandardNatModel

/-! ### 3. Nonstandard Ultrapower Model `ZapryagaevModel` -/

/-- Nonstandard ultrapower carrier $\prod_U \mathbb{N}$ over `Filter.hyperfilter ℕ`. -/
def ZapryagaevModel : Type :=
  (Filter.hyperfilter ℕ : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)

/-- Definitional equation unfolding `ZapryagaevModel`. -/
theorem zapryagaevModel_def :
    ZapryagaevModel = (Filter.hyperfilter ℕ : Filter ℕ).Product (fun _ : ℕ ↦ ℕ) := rfl

/-- Canonical quotient map `(ℕ → ℕ) → ZapryagaevModel`. -/
noncomputable def zapryagaevMk (f : ℕ → ℕ) : ZapryagaevModel :=
  (f : (Filter.hyperfilter ℕ : Filter ℕ).Product (fun _ : ℕ ↦ ℕ))

/-- Equivalence criterion in `ZapryagaevModel` along `Filter.hyperfilter ℕ`. -/
theorem zapryagaevMk_eq_iff {f g : ℕ → ℕ} :
    zapryagaevMk f = zapryagaevMk g ↔ ∀ᶠ n in Filter.hyperfilter ℕ, f n = g n :=
  Quotient.eq''

/-- Induction principle for elements of `ZapryagaevModel`. -/
@[elab_as_elim]
theorem zapryagaevModel_ind {P : ZapryagaevModel → Prop}
    (h : ∀ f : ℕ → ℕ, P (zapryagaevMk f)) (x : ZapryagaevModel) : P x :=
  Quotient.inductionOn' x h

/-- `ZapryagaevModel` is nonempty (inhabited by `[0]_U`). -/
noncomputable instance instNonemptyZapryagaevModel : Nonempty ZapryagaevModel :=
  ⟨zapryagaevMk (fun _ ↦ 0)⟩

/-- Pointwise addition on `ZapryagaevModel`. -/
noncomputable def zapryagaevAdd : ZapryagaevModel → ZapryagaevModel → ZapryagaevModel :=
  Quotient.map₂ (fun f g n ↦ f n + g n) fun _ _ hf _ _ hg ↦
    (hf.and hg).mono fun _ ⟨h1, h2⟩ ↦ congrArg₂ (· + ·) h1 h2

/-- Pointwise scalar multiplication by `ℕ` on `ZapryagaevModel`. -/
noncomputable def zapryagaevNsmul (k : ℕ) : ZapryagaevModel → ZapryagaevModel :=
  Quotient.map' (fun f n ↦ k * f n) fun _ _ hf ↦ hf.mono fun _ h ↦ congrArg (k * ·) h

/-- Additive commutative monoid structure with `1` and `ℕ`-cast on `ZapryagaevModel`. -/
noncomputable instance instAddCommMonoidWithOneZapryagaevModel :
    AddCommMonoidWithOne ZapryagaevModel where
  zero := zapryagaevMk (fun _ ↦ 0)
  one := zapryagaevMk (fun _ ↦ 1)
  add := zapryagaevAdd
  nsmul := zapryagaevNsmul
  nsmul_zero x := by
    induction x using zapryagaevModel_ind with
    | _ f => exact congrArg zapryagaevMk (funext fun n ↦ Nat.zero_mul (f n))
  nsmul_succ k x := by
    induction x using zapryagaevModel_ind with
    | _ f => exact congrArg zapryagaevMk (funext fun n ↦ Nat.add_one_mul k (f n))
  add_assoc x y z := by
    induction x using zapryagaevModel_ind with
    | _ f => induction y using zapryagaevModel_ind with
      | _ g => induction z using zapryagaevModel_ind with
        | _ h => exact congrArg zapryagaevMk (funext fun n ↦ Nat.add_assoc (f n) (g n) (h n))
  zero_add x := by
    induction x using zapryagaevModel_ind with
    | _ f => exact congrArg zapryagaevMk (funext fun n ↦ Nat.zero_add (f n))
  add_zero x := by
    induction x using zapryagaevModel_ind with
    | _ f => exact congrArg zapryagaevMk (funext fun n ↦ Nat.add_zero (f n))
  add_comm x y := by
    induction x using zapryagaevModel_ind with
    | _ f => induction y using zapryagaevModel_ind with
      | _ g => exact congrArg zapryagaevMk (funext fun n ↦ Nat.add_comm (f n) (g n))
  natCast n := zapryagaevMk (fun _ ↦ n)
  natCast_zero := rfl
  natCast_succ _ := rfl

/-- Evaluation of `0` in `ZapryagaevModel`. -/
theorem zapryagaevZero_eq_mk : (0 : ZapryagaevModel) = zapryagaevMk (fun _ ↦ 0) := rfl

/-- Evaluation of `1` in `ZapryagaevModel`. -/
theorem zapryagaevOne_eq_mk : (1 : ZapryagaevModel) = zapryagaevMk (fun _ ↦ 1) := rfl

/-- Evaluation of `+` on `zapryagaevMk` representatives. -/
theorem zapryagaevMk_add (f g : ℕ → ℕ) :
    zapryagaevMk f + zapryagaevMk g = zapryagaevMk (fun n ↦ f n + g n) := rfl

/-- Evaluation of `•` on `zapryagaevMk` representatives. -/
theorem zapryagaevMk_nsmul (k : ℕ) (f : ℕ → ℕ) :
    k • zapryagaevMk f = zapryagaevMk (fun n ↦ k * f n) := rfl

/-- The ultrapower valuation $V_2^*$ on `ZapryagaevModel`. -/
noncomputable def zapryagaevUltrapowerVp : ZapryagaevModel → ZapryagaevModel :=
  Quotient.map' (fun f n ↦ Nat.powVal 2 (f n)) fun _ _ hf ↦
    hf.mono fun _ h ↦ congrArg (Nat.powVal 2) h

/-- Evaluation of `zapryagaevUltrapowerVp` on `zapryagaevMk` representatives. -/
theorem zapryagaevUltrapowerVp_mk (f : ℕ → ℕ) :
    zapryagaevUltrapowerVp (zapryagaevMk f) = zapryagaevMk (fun n ↦ Nat.powVal 2 (f n)) := rfl

/-- The infinitely $2$-divisible nonstandard element $a = [(n \mapsto 2^n)]_U$. -/
noncomputable def zapryagaevA : ZapryagaevModel :=
  zapryagaevMk (fun n ↦ 2 ^ n)

/-- Definitional equation unfolding `zapryagaevA`. -/
theorem zapryagaevA_def : zapryagaevA = zapryagaevMk (fun n ↦ 2 ^ n) := rfl

/-- The infinitely $2$-divisible nonstandard element $b = [(n \mapsto 3 \cdot 2^n)]_U$
(equal to $3 \cdot a$). -/
noncomputable def zapryagaevB : ZapryagaevModel :=
  zapryagaevMk (fun n ↦ 3 * 2 ^ n)

/-- Definitional equation unfolding `zapryagaevB`. -/
theorem zapryagaevB_def : zapryagaevB = zapryagaevMk (fun n ↦ 3 * 2 ^ n) := rfl

/-- `zapryagaevB` equals `3 • zapryagaevA`. -/
theorem zapryagaevB_eq_three_smul_a : zapryagaevB = 3 • zapryagaevA := rfl

/-- Membership of `x` in the $2^{\mathbb{Z}}$-orbit of `u` inside `ZapryagaevModel`:
$\exists m\, k \in \mathbb{N},\; 2^m \cdot x = 2^k \cdot u$. -/
def inTwoOrbit (u x : ZapryagaevModel) : Prop :=
  ∃ m k : ℕ, (2 ^ m) • x = (2 ^ k) • u

/-- Definitional equation unfolding `inTwoOrbit`. -/
theorem inTwoOrbit_def (u x : ZapryagaevModel) :
    inTwoOrbit u x = (∃ m k : ℕ, (2 ^ m) • x = (2 ^ k) • u) := rfl

/-- Zapryagaev's modified valuation $V_2'$ on `ZapryagaevModel`: returns `x` on the
$2^{\mathbb{Z}}$-orbits of `zapryagaevA` and `zapryagaevB`, and `zapryagaevUltrapowerVp x`
otherwise. -/
noncomputable def zapryagaevVp (x : ZapryagaevModel) : ZapryagaevModel :=
  @ite _ (inTwoOrbit zapryagaevA x ∨ inTwoOrbit zapryagaevB x) (Classical.propDecidable _)
    x (zapryagaevUltrapowerVp x)

/-- Definitional equation unfolding `zapryagaevVp`. -/
theorem zapryagaevVp_def (x : ZapryagaevModel) :
    zapryagaevVp x =
      @ite _ (inTwoOrbit zapryagaevA x ∨ inTwoOrbit zapryagaevB x) (Classical.propDecidable _)
        x (zapryagaevUltrapowerVp x) := rfl

/-- When `x` lies in the $2^{\mathbb{Z}}$-orbit of `zapryagaevA` or `zapryagaevB`,
`zapryagaevVp x = x`. -/
theorem zapryagaevVp_of_inOrbit {x : ZapryagaevModel}
    (hx : inTwoOrbit zapryagaevA x ∨ inTwoOrbit zapryagaevB x) :
    zapryagaevVp x = x := by
  rw [zapryagaevVp_def]
  split_ifs
  rfl

/-- Outside the $2^{\mathbb{Z}}$-orbits of `zapryagaevA` and `zapryagaevB`,
`zapryagaevVp x = zapryagaevUltrapowerVp x`. -/
theorem zapryagaevVp_of_not_inOrbit {x : ZapryagaevModel}
    (hx : ¬ (inTwoOrbit zapryagaevA x ∨ inTwoOrbit zapryagaevB x)) :
    zapryagaevVp x = zapryagaevUltrapowerVp x := by
  rw [zapryagaevVp_def]
  split_ifs
  rfl

/-- The `Language.buchi`-structure on `ZapryagaevModel` with standard ultraproduct `(0, S, +)`
and modified valuation `zapryagaevVp`. -/
@[instance_reducible]
noncomputable def zapryagaevBuchiStructure : Language.buchi.Structure ZapryagaevModel where
  funMap
    | .zero, _ => 0
    | .succ, x => x 0 + 1
    | .add, x => x 0 + x 1
    | .vp, x => zapryagaevVp (x 0)

@[simp]
theorem buchiZero_zapryagaevBuchiStructure :
    @buchiZero ZapryagaevModel zapryagaevBuchiStructure = 0 := rfl

@[simp]
theorem buchiSucc_zapryagaevBuchiStructure (x : ZapryagaevModel) :
    @buchiSucc ZapryagaevModel zapryagaevBuchiStructure x = x + 1 := rfl

@[simp]
theorem buchiAdd_zapryagaevBuchiStructure (x y : ZapryagaevModel) :
    @buchiAdd ZapryagaevModel zapryagaevBuchiStructure x y = x + y := rfl

@[simp]
theorem buchiVp_zapryagaevBuchiStructure (x : ZapryagaevModel) :
    @buchiVp ZapryagaevModel zapryagaevBuchiStructure x = zapryagaevVp x := rfl

/-! ### 4. Verification of `zapryagaevTheory` and Refutation of `zapryagaevSeparator` -/

private lemma exists_zapryagaevMk (x : ZapryagaevModel) : ∃ f : ℕ → ℕ, zapryagaevMk f = x := by
  induction x using zapryagaevModel_ind with
  | _ f => exact ⟨f, rfl⟩

private lemma zapryagaevPresburgerEquiv_realize (φ : Language.presburger.Sentence)
    (hφ : ℕ ⊨ φ) : ZapryagaevModel ⊨ φ := by
  let P := (Filter.hyperfilter ℕ : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)
  let toP : ZapryagaevModel ≃ P := ⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e : ZapryagaevModel ≃[Language.presburger] P :=
    { toEquiv := toP
      map_fun' := by
        intro n f x
        cases f with
        | zero =>
          rw [Language.presburger.funMap_zero]
          have hz : (toP.toFun ∘ x) = (fun _ : Fin 0 ↦ ((fun _ : ℕ ↦ (0 : ℕ)) : P)) :=
            Subsingleton.elim _ _
          rw [hz]
          exact (@Ultraproduct.funMap_cast ℕ (fun _ ↦ ℕ) (Filter.hyperfilter ℕ)
            Language.presburger _ 0 (presburgerFunc.zero : Language.presburger.Functions 0)
            (fun _ _ ↦ 0)).symm
        | one =>
          rw [Language.presburger.funMap_one]
          have ho : (toP.toFun ∘ x) = (fun _ : Fin 0 ↦ ((fun _ : ℕ ↦ (0 : ℕ)) : P)) :=
            Subsingleton.elim _ _
          rw [ho]
          exact (@Ultraproduct.funMap_cast ℕ (fun _ ↦ ℕ) (Filter.hyperfilter ℕ)
            Language.presburger _ 0 (presburgerFunc.one : Language.presburger.Functions 0)
            (fun _ _ ↦ 0)).symm
        | add =>
          rw [Language.presburger.funMap_add]
          obtain ⟨f₀, hf₀⟩ := exists_zapryagaevMk (x 0)
          obtain ⟨f₁, hf₁⟩ := exists_zapryagaevMk (x 1)
          have hvec : (toP.toFun ∘ x) = (fun i : Fin 2 ↦ ((![f₀, f₁] i : ℕ → ℕ) : P)) :=
            funext fun i ↦ by
              fin_cases i
              · exact hf₀.symm
              · exact hf₁.symm
          rw [hvec, ← hf₀, ← hf₁, zapryagaevMk_add]
          exact (@Ultraproduct.funMap_cast ℕ (fun _ ↦ ℕ) (Filter.hyperfilter ℕ)
            Language.presburger _ 2 (presburgerFunc.add : Language.presburger.Functions 2)
            ![f₀, f₁]).symm
      map_rel' := fun r _ ↦ r.elim }
  have hlos : P ⊨ φ := by
    have hcast := Ultraproduct.realize_formula_cast (u := Filter.hyperfilter ℕ)
      (M := fun _ : ℕ ↦ ℕ) φ (fun i _ ↦ i.elim)
    have heq : (fun i : Empty ↦ ((fun _ : ℕ ↦ i.elim : ℕ → ℕ) : P)) =
        @default (Empty → P) Unique.instInhabited :=
      Subsingleton.elim _ _
    rw [heq] at hcast
    refine hcast.mpr (Filter.Eventually.of_forall fun _ ↦ ?_)
    rw [Sentence.Realize] at hφ
    rw [Subsingleton.elim (fun i : Empty ↦ i.elim) _]
    exact hφ
  exact (StrongHomClass.realize_sentence e φ).mpr hlos

private lemma models_zapryagaevPresburgerAxioms_zapryagaevModel :
    @Theory.Model Language.buchi ZapryagaevModel zapryagaevBuchiStructure
      zapryagaevPresburgerAxioms := by
  let _ := zapryagaevBuchiStructure
  rw [Theory.model_iff]
  rintro ψ ⟨φ, hφ, rfl⟩
  have hP : ZapryagaevModel ⊨ φ :=
    zapryagaevPresburgerEquiv_realize φ (Language.mem_completeTheory.mp hφ)
  rw [Sentence.Realize, Formula.Realize] at hP
  rw [Sentence.Realize, Formula.Realize, realize_presburgerToBuchiFormula rfl
    (by simp [buchiSucc_zapryagaevBuchiStructure, buchiZero_zapryagaevBuchiStructure])
    (fun _ _ ↦ rfl)]
  simpa only [Subsingleton.elim (Empty.elim : Empty → ZapryagaevModel) default] using hP

private lemma models_zapryagaevV2Zero_zapryagaevModel :
    @Sentence.Realize Language.buchi ZapryagaevModel zapryagaevBuchiStructure
      zapryagaevV2Zero := by
  let _ := zapryagaevBuchiStructure
  rw [realize_zapryagaevV2Zero_iff]
  intro x
  simp only [buchiVp_zapryagaevBuchiStructure, buchiZero_zapryagaevBuchiStructure]
  by_cases hx : inTwoOrbit zapryagaevA x ∨ inTwoOrbit zapryagaevB x
  · rw [zapryagaevVp_of_inOrbit hx]
  · rw [zapryagaevVp_of_not_inOrbit hx]
    induction x using zapryagaevModel_ind with
    | _ f =>
      rw [zapryagaevUltrapowerVp_mk, zapryagaevZero_eq_mk, zapryagaevMk_eq_iff,
        zapryagaevMk_eq_iff]
      refine ⟨fun h ↦ h.mono fun n hn ↦ ?_, fun h ↦ h.mono fun n hn ↦ ?_⟩
      · by_contra hf0
        have hpos := Nat.powVal_pos 2 (Nat.pos_of_ne_zero hf0)
        omega
      · rw [hn, Nat.powVal_zero]

private lemma exists_add_self_of_inTwoOrbit_pow {c : ℕ} {x : ZapryagaevModel}
    (hx : inTwoOrbit (zapryagaevMk (fun n ↦ c * 2 ^ n)) x) :
    ∃ y : ZapryagaevModel, x = y + y := by
  obtain ⟨m, k, hmk⟩ := hx
  induction x using zapryagaevModel_ind with
  | _ f =>
    rw [zapryagaevMk_nsmul, zapryagaevMk_nsmul, zapryagaevMk_eq_iff] at hmk
    have hge : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), m + 1 ≤ n :=
      Nat.hyperfilter_le_atTop (Filter.eventually_ge_atTop (m + 1))
    refine ⟨zapryagaevMk (fun n ↦ f n / 2), ?_⟩
    rw [zapryagaevMk_add, zapryagaevMk_eq_iff]
    refine (hmk.and hge).mono fun n ⟨hn, hmn⟩ ↦ ?_
    have hpow_ne : 2 ^ m ≠ 0 := pow_ne_zero m (by decide)
    have hsplit : n = (m + 1) + (n - (m + 1)) := by omega
    have hmul : 2 ^ m * f n = 2 ^ m * (2 * (2 ^ k * c * 2 ^ (n - (m + 1)))) := by
      calc
        2 ^ m * f n = 2 ^ k * (c * 2 ^ n) := hn
        _ = 2 ^ k * (c * (2 ^ ((m + 1) + (n - (m + 1))))) := by rw [← hsplit]
        _ = 2 ^ k * (c * ((2 ^ m * 2) * 2 ^ (n - (m + 1)))) := by rw [pow_add, pow_succ]
        _ = 2 ^ m * (2 * (2 ^ k * c * 2 ^ (n - (m + 1)))) := by ring
    have heven : f n = 2 * (2 ^ k * c * 2 ^ (n - (m + 1))) :=
      Nat.mul_left_cancel (Nat.pos_of_ne_zero hpow_ne) hmul
    omega

private lemma models_zapryagaevV2Odd_zapryagaevModel :
    @Sentence.Realize Language.buchi ZapryagaevModel zapryagaevBuchiStructure
      zapryagaevV2Odd := by
  let _ := zapryagaevBuchiStructure
  rw [realize_zapryagaevV2Odd_iff]
  intro x hnot
  simp only [buchiVp_zapryagaevBuchiStructure, buchiSucc_zapryagaevBuchiStructure,
    buchiZero_zapryagaevBuchiStructure, buchiAdd_zapryagaevBuchiStructure] at hnot ⊢
  have hx_not_orb : ¬ (inTwoOrbit zapryagaevA x ∨ inTwoOrbit zapryagaevB x) := by
    rintro (ha | hb)
    · exact hnot (exists_add_self_of_inTwoOrbit_pow (c := 1) (by simpa [zapryagaevA_def] using ha))
    · exact hnot (exists_add_self_of_inTwoOrbit_pow (c := 3) hb)
  rw [zapryagaevVp_of_not_inOrbit hx_not_orb, zero_add]
  induction x using zapryagaevModel_ind with
  | _ f =>
    rw [zapryagaevUltrapowerVp_mk, zapryagaevOne_eq_mk, zapryagaevMk_eq_iff]
    have hndvd : ¬ ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), 2 ∣ f n := by
      intro hdvd
      apply hnot
      refine ⟨zapryagaevMk (fun n ↦ f n / 2), ?_⟩
      rw [zapryagaevMk_add, zapryagaevMk_eq_iff]
      exact hdvd.mono fun n hn ↦ by omega
    have hev : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), ¬ 2 ∣ f n :=
      Ultrafilter.eventually_not.mpr hndvd
    exact hev.mono fun n hn ↦ Nat.powVal_eq_one_of_not_dvd hn

private lemma inTwoOrbit_add_self_iff (u t : ZapryagaevModel) :
    inTwoOrbit u (t + t) ↔ inTwoOrbit u t := by
  rw [inTwoOrbit_def, inTwoOrbit_def]
  constructor
  · rintro ⟨m, k, h⟩
    refine ⟨m + 1, k, ?_⟩
    rwa [pow_succ, mul_nsmul', two_nsmul]
  · rintro ⟨m, k, h⟩
    refine ⟨m, k + 1, ?_⟩
    rw [← two_nsmul, ← mul_nsmul', mul_comm (2 ^ m) 2, mul_nsmul', h, ← mul_nsmul', ← pow_succ']

private lemma models_zapryagaevV2Double_zapryagaevModel :
    @Sentence.Realize Language.buchi ZapryagaevModel zapryagaevBuchiStructure
      zapryagaevV2Double := by
  let _ := zapryagaevBuchiStructure
  rw [realize_zapryagaevV2Double_iff]
  rintro x t rfl
  simp only [buchiVp_zapryagaevBuchiStructure, buchiAdd_zapryagaevBuchiStructure]
  have horb :
      (inTwoOrbit zapryagaevA (t + t) ∨ inTwoOrbit zapryagaevB (t + t)) ↔
        (inTwoOrbit zapryagaevA t ∨ inTwoOrbit zapryagaevB t) :=
    or_congr (inTwoOrbit_add_self_iff zapryagaevA t) (inTwoOrbit_add_self_iff zapryagaevB t)
  by_cases ht : inTwoOrbit zapryagaevA t ∨ inTwoOrbit zapryagaevB t
  · rw [zapryagaevVp_of_inOrbit (horb.mpr ht), zapryagaevVp_of_inOrbit ht]
  · rw [zapryagaevVp_of_not_inOrbit (mt horb.mp ht), zapryagaevVp_of_not_inOrbit ht]
    induction t using zapryagaevModel_ind with
    | _ g =>
      rw [zapryagaevMk_add, zapryagaevUltrapowerVp_mk, zapryagaevUltrapowerVp_mk,
        zapryagaevMk_add, zapryagaevMk_eq_iff]
      exact Filter.Eventually.of_forall fun n ↦ by
        rw [← two_mul, Nat.powVal_mul_left (by decide), two_mul]

/-- The nonstandard ultrapower model `(ZapryagaevModel, zapryagaevBuchiStructure)` models
`zapryagaevTheory`. -/
theorem models_zapryagaevTheory_zapryagaevModel :
    @Theory.Model Language.buchi ZapryagaevModel zapryagaevBuchiStructure zapryagaevTheory := by
  let _ := zapryagaevBuchiStructure
  exact (models_zapryagaevTheory_iff ZapryagaevModel).mpr
    ⟨models_zapryagaevPresburgerAxioms_zapryagaevModel,
      models_zapryagaevV2Zero_zapryagaevModel,
      models_zapryagaevV2Odd_zapryagaevModel,
      models_zapryagaevV2Double_zapryagaevModel⟩

/-- The separating sentence `zapryagaevSeparator` fails in
`(ZapryagaevModel, zapryagaevBuchiStructure)`, witnessed by `x = 2 • zapryagaevA` and
`y = 3 • zapryagaevA = zapryagaevB`. -/
theorem not_realize_zapryagaevSeparator_zapryagaevModel :
    ¬ @Sentence.Realize Language.buchi ZapryagaevModel zapryagaevBuchiStructure
      zapryagaevSeparator := by
  let _ := zapryagaevBuchiStructure
  rw [realize_zapryagaevSeparator_iff]
  push Not
  refine ⟨2 • zapryagaevA, ?_, 3 • zapryagaevA, ⟨zapryagaevMk (fun n ↦ 2 ^ n - 1), ?_⟩,
    ⟨zapryagaevMk (fun n ↦ 2 ^ n - 1), ?_⟩, ?_⟩
  · simp only [buchiVp_zapryagaevBuchiStructure]
    exact zapryagaevVp_of_inOrbit (Or.inl ⟨0, 1, by simp⟩)
  · simp only [buchiAdd_zapryagaevBuchiStructure, buchiSucc_zapryagaevBuchiStructure]
    rw [zapryagaevA_def, zapryagaevMk_nsmul, zapryagaevMk_nsmul, zapryagaevOne_eq_mk,
      zapryagaevMk_add, zapryagaevMk_add, zapryagaevMk_eq_iff]
    exact Filter.Eventually.of_forall fun n ↦ by
      have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
  · simp only [buchiAdd_zapryagaevBuchiStructure, buchiSucc_zapryagaevBuchiStructure]
    rw [zapryagaevA_def, zapryagaevMk_nsmul, zapryagaevMk_nsmul, zapryagaevOne_eq_mk,
      zapryagaevMk_add, zapryagaevMk_add, zapryagaevMk_add, zapryagaevMk_eq_iff]
    exact Filter.Eventually.of_forall fun n ↦ by
      have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
  · simp only [buchiVp_zapryagaevBuchiStructure]
    rw [← zapryagaevB_eq_three_smul_a]
    exact zapryagaevVp_of_inOrbit (Or.inr ⟨0, 0, by simp⟩)

/-! ### 5. Unprovability and Incompleteness of `zapryagaevTheory` -/

/-- `zapryagaevTheory` does not semantically entail `zapryagaevSeparator`. -/
theorem not_entails_zapryagaevSeparator :
    ¬ (zapryagaevTheory ⊨ᵇ zapryagaevSeparator) := by
  intro hent
  let _ := zapryagaevBuchiStructure
  have hmod : ZapryagaevModel ⊨ zapryagaevTheory := models_zapryagaevTheory_zapryagaevModel
  exact not_realize_zapryagaevSeparator_zapryagaevModel (hent.realize_sentence ZapryagaevModel)

/-- `zapryagaevTheory` does not semantically entail `∼zapryagaevSeparator`. -/
theorem not_entails_not_zapryagaevSeparator :
    ¬ (zapryagaevTheory ⊨ᵇ ∼zapryagaevSeparator) := by
  intro hent
  let _ := buchiStructureNat 2
  have hmod : ℕ ⊨ zapryagaevTheory := models_zapryagaevTheory_nat
  have hreal : @Sentence.Realize Language.buchi ℕ (buchiStructureNat 2) (∼zapryagaevSeparator) :=
    hent.realize_sentence ℕ
  rw [Sentence.realize_not] at hreal
  exact hreal models_zapryagaevSeparator_nat

/-- `zapryagaevSeparator` is not Hilbert-provable from `zapryagaevTheory`. -/
theorem not_hilbertProves_zapryagaevSeparator :
    ¬ HilbertProves zapryagaevTheory zapryagaevSeparator :=
  fun h ↦ not_entails_zapryagaevSeparator h.models

/-- `zapryagaevTheory` is satisfiable (witnessed by `(ℕ, buchiStructureNat 2)`). -/
theorem zapryagaevTheory_isSatisfiable : zapryagaevTheory.IsSatisfiable := by
  let _ := buchiStructureNat 2
  have hmod : ℕ ⊨ zapryagaevTheory := models_zapryagaevTheory_nat
  exact Theory.Model.isSatisfiable ℕ

/-- **Zapryagaev's Incompleteness Theorem**: `zapryagaevTheory` is not complete. -/
theorem zapryagaevTheory_not_isComplete : ¬ zapryagaevTheory.IsComplete := by
  rintro ⟨_, hcomp⟩
  rcases hcomp zapryagaevSeparator with h | h
  · exact not_entails_zapryagaevSeparator h
  · exact not_entails_not_zapryagaevSeparator h

/-- Explicit independence witness for `zapryagaevTheory`: there is a sentence `σ` such that
neither `σ` nor `∼σ` is entailed by `zapryagaevTheory`. -/
theorem exists_independent_zapryagaevTheory :
    ∃ σ : Language.buchi.Sentence,
      ¬ (zapryagaevTheory ⊨ᵇ σ) ∧ ¬ (zapryagaevTheory ⊨ᵇ ∼σ) :=
  ⟨zapryagaevSeparator, not_entails_zapryagaevSeparator, not_entails_not_zapryagaevSeparator⟩

end Papers.arxiv_2411_03043
