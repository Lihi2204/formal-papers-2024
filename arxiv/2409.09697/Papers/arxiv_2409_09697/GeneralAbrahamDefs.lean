module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Golshani, Rouholah Hoseini Naveh,
   "Adding Abraham clubs and $\alpha$-properness", arXiv:2409.09697 (v1),
   https://arxiv.org/abs/2409.09697v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.IteratedProperForcing.AlphaProper.AlphaProperness
public import PaperLib.SetTheory.IteratedProperForcing.AlphaProper.ForcingModel
public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Ordinal.Principal

import TauCeti.SetTheory.Cardinal.AlephOne

/-!
# General $\alpha$-Abraham Forcing $\mathbb{P}[\alpha]$ and Club Addition

This module formalizes the general forcing notion $\mathbb{P}[\alpha]$, the height-extension
property, and the generic club addition result from Mohammad Golshani and Rouholah Hoseini Naveh,
*"Adding Abraham clubs and $\alpha$-properness"* (`arXiv:2409.09697v1`),
under standard Lean axioms:

1. **Infinite additively indecomposable countable ordinals (`IsInfAddIndecomposableCountable`)**:
   ordinals $\omega \le \alpha < \omega_1$ closed under ordinal addition, with successor and
   compound addition closure (`add_one_lt`, `add_one_add_lt`) and witness $\alpha = \omega$.
2. **General Abraham forcing $\mathbb{P}[\alpha]$ (`GeneralAbrahamCond`, `generalAbrahamPoset`,
   `generalAbrahamLe`)**: conditions $p = \langle \mathcal{M}_p, f_p, \mathcal{W}_p \rangle$ of
   length $\gamma_p < \alpha$ in $\mathcal{S}$ (`ZFSet.countableElemSubmodels`) with ZFC
   restriction $p{\restriction}_N \in N$ for $N \in \mathcal{W}_p$ (using `ZFSet.zfRestrict`),
   `ZFSet.IsZFPreorder`, `OrderIso` with `ZFSet.ForcingCond`, and containment in $H(\omega_1)$.
3. **Height extension and generic club addition**: extending any $p \in \mathbb{P}[\alpha]$ above
   any $\gamma < \omega_1$, and proving that $C = \{\delta_M : M \in \mathcal{M}_p \text{ for some }
   p \in G\}$ is a club in $\omega_1$ both in `Forcing.RegularOpenAlgebra` via `ZFSet.bvOrdSetName`
   and for generic filters $G$.

## Source correspondence

* `main.tex`, Section 3 (Definition 3.1 and Lemma 3.2, lines
  205–230).

## Formalization notes

* **Infinite additively indecomposable ordinals (`main.tex:82, 96, 99, 205–207, 219`)**: Section 3
  requires $\omega \le \alpha$ (`IsInfAddIndecomposableCountable α`) in addition to additive
  indecomposability (`Ordinal.IsPrincipal (· + ·) α`), because $\alpha = 0$ yields $\mathbb{P}[0]
  = \emptyset$ and $\alpha = 1$ yields fixed bottom models refuting Lemma 3.2. See
  `Papers/arxiv_2409_09697/README.md` and `GeneralAbrahamProper.lean`.
-/

public section

universe u

open scoped Cardinal Ordinal ZFSet

namespace Papers.arxiv_2409_09697

open FirstOrder FirstOrder.Language

/-! ### 1. Infinite Additively Indecomposable Countable Ordinals -/

/-- Predicate asserting that $\alpha$ is an infinite additively indecomposable countable ordinal:
$\omega \le \alpha < \omega_1$ and $\beta + \gamma < \alpha$ whenever $\beta, \gamma < \alpha$. -/
def IsInfAddIndecomposableCountable (α : Ordinal.{u}) : Prop :=
  Ordinal.omega0 ≤ α ∧ α < (Cardinal.aleph 1).ord ∧ ∀ β < α, ∀ γ < α, β + γ < α

/-- Definitional unfolding of `IsInfAddIndecomposableCountable`. -/
theorem isInfAddIndecomposableCountable_def (α : Ordinal.{u}) :
    IsInfAddIndecomposableCountable α =
      (Ordinal.omega0 ≤ α ∧ α < (Cardinal.aleph 1).ord ∧ ∀ β < α, ∀ γ < α, β + γ < α) := by rfl

/-- Characterization of `IsInfAddIndecomposableCountable`. -/
@[simp, grind =]
theorem isInfAddIndecomposableCountable_iff {α : Ordinal.{u}} :
    IsInfAddIndecomposableCountable α ↔
      Ordinal.omega0 ≤ α ∧ α < (Cardinal.aleph 1).ord ∧ ∀ β < α, ∀ γ < α, β + γ < α := by rfl

/-- Equivalence between `IsInfAddIndecomposableCountable` and Mathlib's
`Ordinal.IsPrincipal (· + ·)` restricted to $\omega \le \alpha < \omega_1$. -/
theorem isInfAddIndecomposableCountable_iff_isPrincipal {α : Ordinal.{u}} :
    IsInfAddIndecomposableCountable α ↔
      Ordinal.omega0 ≤ α ∧ α < (Cardinal.aleph 1).ord ∧ Ordinal.IsPrincipal (· + ·) α :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun {_ _} ha hb ↦ h3 _ ha _ hb⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun _ ha _ hb ↦ h3 ha hb⟩⟩

/-- Lower bound $\omega \le \alpha$ for `IsInfAddIndecomposableCountable`. -/
theorem IsInfAddIndecomposableCountable.omega0_le {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) : Ordinal.omega0 ≤ α := by exact hα.1

/-- Countability bound $\alpha < \omega_1$ for `IsInfAddIndecomposableCountable`. -/
theorem IsInfAddIndecomposableCountable.lt_omega_one {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) : α < (Cardinal.aleph 1).ord := by exact hα.2.1

/-- Closure under ordinal addition below $\alpha$. -/
theorem IsInfAddIndecomposableCountable.add_lt {α β γ : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) (hβ : β < α) (hγ : γ < α) : β + γ < α := by
  exact hα.2.2 β hβ γ hγ

/-- Every finite ordinal $n < \omega$ is strictly below $\alpha$. -/
theorem IsInfAddIndecomposableCountable.natCast_lt {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) (n : ℕ) : (n : Ordinal.{u}) < α :=
  (Ordinal.natCast_lt_omega0 n).trans_le hα.omega0_le

/-- Positivity $0 < \alpha$ for `IsInfAddIndecomposableCountable`. -/
theorem IsInfAddIndecomposableCountable.pos {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) : 0 < α := Ordinal.omega0_pos.trans_le hα.omega0_le

/-- Strict bound $1 < \alpha$ for `IsInfAddIndecomposableCountable`. -/
theorem IsInfAddIndecomposableCountable.one_lt {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) : 1 < α := by simpa using hα.natCast_lt 1

/-- Closure under ordinal successor: $\beta < \alpha \implies \beta + 1 < \alpha$. -/
theorem IsInfAddIndecomposableCountable.add_one_lt {α β : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) (hβ : β < α) : β + 1 < α :=
  hα.add_lt hβ hα.one_lt

/-- Compound addition closure: $\beta, \gamma < \alpha \implies \beta + 1 + \gamma < \alpha$. -/
theorem IsInfAddIndecomposableCountable.add_one_add_lt {α β γ : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) (hβ : β < α) (hγ : γ < α) : β + 1 + γ < α :=
  hα.add_lt (hα.add_one_lt hβ) hγ

/-- Every infinite additively indecomposable countable ordinal is a limit ordinal. -/
theorem IsInfAddIndecomposableCountable.isSuccLimit {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) : Order.IsSuccLimit α :=
  Order.isSuccLimit_iff_of_orderBot.mpr ⟨hα.pos.ne',
    Order.isSuccPrelimit_of_succ_lt fun β hβ ↦ Order.succ_eq_add_one β ▸ hα.add_one_lt hβ⟩

/-- Positive witness: $\omega$ is an infinite additively indecomposable countable ordinal. -/
theorem isInfAddIndecomposableCountable_omega0 :
    IsInfAddIndecomposableCountable Ordinal.omega0 :=
  ⟨le_rfl, (Cardinal.ord_aleph 1).symm ▸ Ordinal.omega0_lt_omega_one,
    fun _ hβ _ hγ ↦ Ordinal.isPrincipal_add_omega0 hβ hγ⟩

/-- Negative witness: $0$ is not an infinite additively indecomposable countable ordinal. -/
theorem not_isInfAddIndecomposableCountable_zero :
    ¬ IsInfAddIndecomposableCountable (0 : Ordinal.{u}) := fun h ↦ h.pos.false

/-- Negative witness: $1$ is not an infinite additively indecomposable countable ordinal. -/
theorem not_isInfAddIndecomposableCountable_one :
    ¬ IsInfAddIndecomposableCountable (1 : Ordinal.{u}) := fun h ↦ (lt_irrefl _) h.one_lt

/-! ### 2. ZFC Triple, Function Restriction, and Elementary Submodel Closure Helpers -/

private def fMem {n : ℕ} (i j : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  setTheory.memSymb.boundedFormula₂ (Term.var (Sum.inr i)) (Term.var (Sum.inr j))

private lemma realize_fMem_H {κ : Cardinal.{u}} (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i j : Fin n) :
    (fMem i j).Realize v xs ↔ (xs i).1 ∈ (xs j).1 := by
  simp only [fMem, BoundedFormula.realize_rel₂]; rfl

private lemma elemSubmodel_union_mem {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ) {N : ZFSet.{u}}
    (hN : ZFSet.IsElemSubmodelIn κ N) {x y : ZFSet.{u}} (hx : x ∈ N) (hy : y ∈ N) :
    x ∪ y ∈ N := by
  have htr := (ZFSet.isTransitive_hereditarilyLt κ).isTransitiveClass
  let φ : Language.setTheory.BoundedFormula Empty (2 + 1) :=
    ∀' (fMem (Fin.last 3) 2 ⇔ (fMem (Fin.last 3) 0 ⊔ fMem (Fin.last 3) 1))
  refine hN.mem_of_unique_formula φ ![x, y] (Fin.cases hx (Fin.cases hy fun i ↦ i.elim0))
    (ZFSet.union_mem_hereditarilyLt hκ (hN.1 hx) (hN.1 hy)) ?_ fun z hz ↦ ?_
  · simp only [φ, BoundedFormula.realize_all, BoundedFormula.realize_iff,
      BoundedFormula.realize_sup, realize_fMem_H, Fin.snoc_last]
    exact fun _ ↦ ZFSet.mem_union
  · simp only [φ, BoundedFormula.realize_all, BoundedFormula.realize_iff,
      BoundedFormula.realize_sup, realize_fMem_H, Fin.snoc_last] at hz
    refine Subtype.ext (ZFSet.ext fun w ↦ ?_)
    rw [ZFSet.mem_union]
    exact ⟨fun hw ↦ (hz ⟨w, ZFSet.mem_toSubstructure_iff.mpr
        (htr.mem_of_mem (ZFSet.mem_toSubstructure_iff.mp z.2) hw)⟩).1 hw,
      fun hw ↦ (hz ⟨w, ZFSet.mem_toSubstructure_iff.mpr
        (hw.elim (fun h ↦ htr.mem_of_mem (hN.1 hx) h)
          (fun h ↦ htr.mem_of_mem (hN.1 hy) h))⟩).2 hw⟩

private lemma elemSubmodel_insert_mem {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ) {N : ZFSet.{u}}
    (hN : ZFSet.IsElemSubmodelIn κ N) {a x : ZFSet.{u}} (ha : a ∈ N) (hx : x ∈ N) :
    insert a x ∈ N := by
  have heq : (insert a x : ZFSet.{u}) = ({a} : ZFSet.{u}) ∪ x := ZFSet.ext fun _ ↦ by simp
  exact heq ▸ elemSubmodel_union_mem hκ hN (hN.singleton_mem hκ ha) hx

private lemma elemSubmodel_sdiff_mem {N : ZFSet.{u}}
    (hN : ZFSet.IsElemSubmodelIn (Cardinal.aleph 1) N) {x y : ZFSet.{u}}
    (hx : x ∈ N) (hy : y ∈ N) : x \ y ∈ N := by
  have htr := (ZFSet.isTransitive_hereditarilyLt (Cardinal.aleph 1)).isTransitiveClass
  let φ : Language.setTheory.BoundedFormula Empty (2 + 1) :=
    ∀' (fMem (Fin.last 3) 2 ⇔ (fMem (Fin.last 3) 0 ⊓ ∼(fMem (Fin.last 3) 1)))
  refine hN.mem_of_unique_formula φ ![x, y] (Fin.cases hx (Fin.cases hy fun i ↦ i.elim0))
    (ZFSet.sdiff_mem_hereditarilyLt (hN.1 hx)) ?_ fun z hz ↦ ?_
  · simp only [φ, BoundedFormula.realize_all, BoundedFormula.realize_iff,
      BoundedFormula.realize_inf, BoundedFormula.realize_not, realize_fMem_H, Fin.snoc_last]
    exact fun _ ↦ ZFSet.mem_sdiff
  · simp only [φ, BoundedFormula.realize_all, BoundedFormula.realize_iff,
      BoundedFormula.realize_inf, BoundedFormula.realize_not, realize_fMem_H, Fin.snoc_last] at hz
    refine Subtype.ext (ZFSet.ext fun w ↦ ?_)
    rw [ZFSet.mem_sdiff]
    exact ⟨fun hw ↦ (hz ⟨w, ZFSet.mem_toSubstructure_iff.mpr
        (htr.mem_of_mem (ZFSet.mem_toSubstructure_iff.mp z.2) hw)⟩).1 hw,
      fun hw ↦ (hz ⟨w, ZFSet.mem_toSubstructure_iff.mpr (htr.mem_of_mem (hN.1 hx) hw.1)⟩).2 hw⟩

private lemma card_le_aleph0_iff_countable {X : ZFSet.{u}} :
    X.card ≤ ℵ₀ ↔ (X : Set ZFSet.{u}).Countable := by
  have hmk : #↥(X : Set ZFSet.{u}) = Cardinal.lift.{u + 1, u} X.card := ZFSet.cardinalMk_coe_sort
  rw [← Set.countable_coe_iff, ← Cardinal.mk_le_aleph0_iff, hmk,
    ← Cardinal.lift_aleph0.{u + 1, u}, Cardinal.lift_le]

private lemma mem_hereditarilyLt_aleph_one_of_countable_subset {S : ZFSet.{u}}
    (hcnt : (S : Set ZFSet.{u}).Countable) (hsub : S ⊆ H_ (Cardinal.aleph 1)) :
    S ∈ H_ (Cardinal.aleph 1) :=
  ZFSet.mem_hereditarilyLt_of_subset_hereditarilyLt_of_card_lt Cardinal.isRegular_aleph_one hsub
    ((card_le_aleph0_iff_countable.mpr hcnt).trans_lt Cardinal.aleph0_lt_aleph_one)

private lemma mem_of_pair_mem_of_isTransitive {N x y : ZFSet.{u}} (htr : N.IsTransitive)
    (hp : ZFSet.pair x y ∈ N) : x ∈ N ∧ y ∈ N :=
  ⟨htr.mem_trans (ZFSet.mem_singleton.mpr rfl)
    (htr.mem_trans (ZFSet.mem_insert_iff.mpr (.inl rfl)) hp),
   htr.mem_trans (ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl)))
    (htr.mem_trans (ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl))) hp)⟩

private lemma zfSet_subset_antisymm {a b : ZFSet.{u}} (h₁ : a ⊆ b) (h₂ : b ⊆ a) : a = b :=
  ZFSet.ext fun _ ↦ ⟨fun h ↦ h₁ h, fun h ↦ h₂ h⟩

/-- ZFC ordered triple $\langle a, b, c \rangle = \langle a, \langle b, c \rangle \rangle$. -/
noncomputable def zfTriple (a b c : ZFSet.{u}) : ZFSet.{u} := ZFSet.pair a (ZFSet.pair b c)

/-- Definitional unfolding of `zfTriple`. -/
theorem zfTriple_def (a b c : ZFSet.{u}) : zfTriple a b c = ZFSet.pair a (ZFSet.pair b c) := by rfl

/-- Injectivity characterization of `zfTriple`. -/
@[simp, grind =]
theorem zfTriple_inj {a₁ b₁ c₁ a₂ b₂ c₂ : ZFSet.{u}} :
    zfTriple a₁ b₁ c₁ = zfTriple a₂ b₂ c₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  rw [zfTriple_def, zfTriple_def, ZFSet.pair_inj, ZFSet.pair_inj]

/-- Closure of `H_ κ` under `zfTriple` when $\aleph_0 \le \kappa$. -/
theorem zfTriple_mem_hereditarilyLt {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    {a b c : ZFSet.{u}} (ha : a ∈ H_ κ) (hb : b ∈ H_ κ) (hc : c ∈ H_ κ) :
    zfTriple a b c ∈ H_ κ :=
  ZFSet.kuratowskiPair_mem_hereditarilyLt hκ ha (ZFSet.kuratowskiPair_mem_hereditarilyLt hκ hb hc)

private noncomputable def rawModelsSet (len : Ordinal.{u}) (models : Ordinal.{u} → ZFSet.{u}) :
    ZFSet.{u} := ZFSet.range fun ξ : Set.Iic len ↦ models ξ.1

private noncomputable def rawSideGraph (len : Ordinal.{u})
    (models side : Ordinal.{u} → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun ξ : Set.Iic len ↦ ZFSet.pair (models ξ.1) (side ξ.1)

private noncomputable def rawWitnessSet (len : Ordinal.{u}) (models : Ordinal.{u} → ZFSet.{u})
    (witness : Set Ordinal.{u}) : ZFSet.{u} :=
  (rawModelsSet len models).sep fun z ↦ ∃ ξ ∈ witness, ξ ≤ len ∧ models ξ = z

/-- Raw ZFC restriction $\langle \mathcal{M} \cap N, f{\restriction}_{\mathcal{M} \cap N},
\mathcal{W} \cap N \rangle$ used in the structure definition of `GeneralAbrahamCond`. -/
noncomputable def rawRestrictZF (len : Ordinal.{u}) (models side : Ordinal.{u} → ZFSet.{u})
    (witness : Set Ordinal.{u}) (N : ZFSet.{u}) : ZFSet.{u} :=
  zfTriple (rawModelsSet len models ∩ N)
    (ZFSet.zfRestrict (rawSideGraph len models side) (rawModelsSet len models ∩ N))
    (rawWitnessSet len models witness ∩ N)

/-- Explicit ZFC triple formula for `rawRestrictZF`. -/
theorem rawRestrictZF_def (len : Ordinal.{u}) (models side : Ordinal.{u} → ZFSet.{u})
    (witness : Set Ordinal.{u}) (N : ZFSet.{u}) :
    rawRestrictZF len models side witness N =
      zfTriple ((ZFSet.range fun ξ : Set.Iic len ↦ models ξ.1) ∩ N)
        (ZFSet.zfRestrict
          (ZFSet.range fun ξ : Set.Iic len ↦ ZFSet.pair (models ξ.1) (side ξ.1))
          ((ZFSet.range fun ξ : Set.Iic len ↦ models ξ.1) ∩ N))
        (((ZFSet.range fun ξ : Set.Iic len ↦ models ξ.1).sep
          fun z ↦ ∃ ξ ∈ witness, ξ ≤ len ∧ models ξ = z) ∩ N) := by rfl

/-! ### 3. General Abraham Forcing $\mathbb{P}[\alpha]$ and ZFC Encoding -/

/-- A condition $p = \langle \mathcal{M}_p, f_p, \mathcal{W}_p \rangle$ in the general Abraham
forcing notion $\mathbb{P}[\alpha]$ for an ordinal $\alpha$. -/
@[ext]
structure GeneralAbrahamCond (α : Ordinal.{u}) : Type (u + 1) where
  /-- Top index $\gamma_p < \alpha$ of the model sequence $\mathcal{M}_p$. -/
  len : Ordinal.{u}
  /-- Continuous $\in$-increasing sequence of countable elementary submodels of $H(\omega_1)$,
  canonically $\emptyset$ above `len`. -/
  models : Ordinal.{u} → ZFSet.{u}
  /-- Finite side-condition map $f_p$, canonically $\emptyset$ above `len`. -/
  side : Ordinal.{u} → ZFSet.{u}
  /-- Set of indices $\xi \le \gamma_p$ witnessing $M^p_\xi \in \mathcal{W}_p$. -/
  witness : Set Ordinal.{u}
  /-- Length bound $\gamma_p < \alpha$. -/
  len_lt : len < α
  /-- Each model $M^p_\xi$ ($\xi \le \gamma_p$) belongs to $\mathcal{S}$. -/
  models_mem : ∀ ξ ≤ len, models ξ ∈ ZFSet.countableElemSubmodels
  /-- Strict $\in$-monotonicity $M^p_\xi \in M^p_\zeta$ for $\xi < \zeta \le \gamma_p$. -/
  models_strictMem : ∀ ⦃ξ ζ : Ordinal.{u}⦄, ξ < ζ → ζ ≤ len → models ξ ∈ models ζ
  /-- Limit continuity $M^p_\delta = \bigcup_{\xi < \delta} M^p_\xi$ for limit $\delta \le
  \gamma_p$. -/
  models_continuous : ∀ δ ≤ len, Order.IsSuccLimit δ →
    models δ = ⋃ ξ : Set.Iio δ, models ξ.1
  /-- Canonical normalization $M^p_\xi = \emptyset$ for $\xi > \gamma_p$. -/
  models_gt : ∀ ξ, len < ξ → models ξ = ∅
  /-- Finiteness of each side condition $f_p(M^p_\xi)$ for $\xi \le \gamma_p$. -/
  side_finite : ∀ ξ ≤ len, (side ξ : Set ZFSet.{u}).Finite
  /-- Successor inclusion $f_p(M^p_\xi) \subseteq M^p_{\xi + 1}$ for $\xi < \gamma_p$. -/
  side_subset_succ : ∀ ξ < len, side ξ ⊆ models (ξ + 1)
  /-- Top inclusion $f_p(M^p_{\gamma_p}) \subseteq H(\omega_1)$. -/
  side_len_subset : side len ⊆ H_ (Cardinal.aleph 1)
  /-- Canonical normalization $f_p(\xi) = \emptyset$ for $\xi > \gamma_p$. -/
  side_gt : ∀ ξ, len < ξ → side ξ = ∅
  /-- Witness indices lie in $[0, \gamma_p]$. -/
  witness_subset : witness ⊆ Set.Iic len
  /-- Witness restriction property $p{\restriction}_N \in N$ for every $\xi \in \text{witness}$
  with $N = M^p_\xi$. -/
  witness_restrict_mem : ∀ ξ ∈ witness,
    rawRestrictZF len models side witness (models ξ) ∈ models ξ

namespace GeneralAbrahamCond

variable {α : Ordinal.{u}}

/-- Extensionality of `GeneralAbrahamCond` restricted to indices $\xi \le \text{len}$. -/
theorem ext_of_le {p q : GeneralAbrahamCond α} (hlen : p.len = q.len)
    (hmod : ∀ ξ ≤ p.len, p.models ξ = q.models ξ) (hside : ∀ ξ ≤ p.len, p.side ξ = q.side ξ)
    (hwit : p.witness = q.witness) : p = q :=
  GeneralAbrahamCond.ext hlen
    (funext fun ξ ↦ if hξ : ξ ≤ p.len then hmod ξ hξ
      else (p.models_gt ξ (lt_of_not_ge hξ)).trans (q.models_gt ξ (hlen ▸ lt_of_not_ge hξ)).symm)
    (funext fun ξ ↦ if hξ : ξ ≤ p.len then hside ξ hξ
      else (p.side_gt ξ (lt_of_not_ge hξ)).trans (q.side_gt ξ (hlen ▸ lt_of_not_ge hξ)).symm) hwit

/-- The ZFC set $\mathcal{M}_p = \{M^p_\xi \mid \xi \le \gamma_p\}$ of models of $p$. -/
noncomputable def modelsSet (p : GeneralAbrahamCond α) : ZFSet.{u} := rawModelsSet p.len p.models

/-- Definitional unfolding of `GeneralAbrahamCond.modelsSet`. -/
theorem modelsSet_def (p : GeneralAbrahamCond α) :
    p.modelsSet = ZFSet.range fun ξ : Set.Iic p.len ↦ p.models ξ.1 := by rfl

/-- Membership characterization for `p.modelsSet`. -/
@[simp, grind =]
theorem mem_modelsSet_iff {p : GeneralAbrahamCond α} {z : ZFSet.{u}} :
    z ∈ p.modelsSet ↔ ∃ ξ ≤ p.len, p.models ξ = z := by
  rw [modelsSet_def, ZFSet.mem_range]
  exact ⟨fun ⟨ξ, h⟩ ↦ ⟨ξ.1, ξ.2, h⟩, fun ⟨ξ, hξ, h⟩ ↦ ⟨⟨ξ, hξ⟩, h⟩⟩

/-- The ZFC function graph $f_p = \{\langle M^p_\xi, f_p(M^p_\xi) \rangle \mid
\xi \le \gamma_p\}$. -/
noncomputable def sideGraph (p : GeneralAbrahamCond α) : ZFSet.{u} :=
  rawSideGraph p.len p.models p.side

/-- Definitional unfolding of `GeneralAbrahamCond.sideGraph`. -/
theorem sideGraph_def (p : GeneralAbrahamCond α) :
    p.sideGraph = ZFSet.range fun ξ : Set.Iic p.len ↦ ZFSet.pair (p.models ξ.1) (p.side ξ.1) := by
  rfl

/-- Membership characterization for `p.sideGraph`. -/
@[simp, grind =]
theorem mem_sideGraph_iff {p : GeneralAbrahamCond α} {z : ZFSet.{u}} :
    z ∈ p.sideGraph ↔ ∃ ξ ≤ p.len, ZFSet.pair (p.models ξ) (p.side ξ) = z := by
  rw [sideGraph_def, ZFSet.mem_range]
  exact ⟨fun ⟨ξ, h⟩ ↦ ⟨ξ.1, ξ.2, h⟩, fun ⟨ξ, hξ, h⟩ ↦ ⟨⟨ξ, hξ⟩, h⟩⟩

/-- The witness set $\mathcal{W}_p = \{M^p_\xi \mid \xi \in p.\text{witness}\}$. -/
noncomputable def witnessSet (p : GeneralAbrahamCond α) : ZFSet.{u} :=
  rawWitnessSet p.len p.models p.witness

/-- Definitional unfolding of `GeneralAbrahamCond.witnessSet`. -/
theorem witnessSet_def (p : GeneralAbrahamCond α) :
    p.witnessSet = p.modelsSet.sep fun z ↦ ∃ ξ ∈ p.witness, ξ ≤ p.len ∧ p.models ξ = z := by rfl

/-- Membership characterization for `p.witnessSet`. -/
@[simp, grind =]
theorem mem_witnessSet_iff {p : GeneralAbrahamCond α} {z : ZFSet.{u}} :
    z ∈ p.witnessSet ↔ ∃ ξ ∈ p.witness, p.models ξ = z := by
  rw [witnessSet_def, ZFSet.mem_sep, mem_modelsSet_iff]
  exact ⟨fun ⟨_, ξ, hξw, _, h⟩ ↦ ⟨ξ, hξw, h⟩,
    fun ⟨ξ, hξw, h⟩ ↦ ⟨⟨ξ, p.witness_subset hξw, h⟩, ξ, hξw, p.witness_subset hξw, h⟩⟩

/-- Every witness model in $\mathcal{W}_p$ belongs to $\mathcal{M}_p$. -/
theorem witnessSet_subset_modelsSet (p : GeneralAbrahamCond α) : p.witnessSet ⊆ p.modelsSet := by
  rw [witnessSet_def]; exact ZFSet.sep_subset

/-- Canonical ZFC encoding $\langle \mathcal{M}_p, f_p, \mathcal{W}_p \rangle$ of $p$. -/
noncomputable def toZFSet (p : GeneralAbrahamCond α) : ZFSet.{u} :=
  zfTriple p.modelsSet p.sideGraph p.witnessSet

/-- Definitional unfolding of `GeneralAbrahamCond.toZFSet`. -/
theorem toZFSet_def (p : GeneralAbrahamCond α) :
    p.toZFSet = zfTriple p.modelsSet p.sideGraph p.witnessSet := by rfl

/-- ZFC restriction $p{\restriction}_N = \langle \mathcal{M}_p \cap N,
f_p{\restriction}_{\mathcal{M}_p \cap N}, \mathcal{W}_p \cap N \rangle$ of $p$ to $N$. -/
noncomputable def restrictZF (p : GeneralAbrahamCond α) (N : ZFSet.{u}) : ZFSet.{u} :=
  rawRestrictZF p.len p.models p.side p.witness N

/-- Explicit ZFC triple formula for `p.restrictZF N`. -/
theorem restrictZF_def (p : GeneralAbrahamCond α) (N : ZFSet.{u}) :
    p.restrictZF N = zfTriple (p.modelsSet ∩ N)
      (ZFSet.zfRestrict p.sideGraph (p.modelsSet ∩ N)) (p.witnessSet ∩ N) := by rfl

/-- Identification of `p.restrictZF N` with `rawRestrictZF`. -/
theorem restrictZF_eq_rawRestrictZF (p : GeneralAbrahamCond α) (N : ZFSet.{u}) :
    p.restrictZF N = rawRestrictZF p.len p.models p.side p.witness N := by rfl

/-- Every witness index $\xi \in p.\text{witness}$ satisfies $p{\restriction}_{M^p_\xi} \in
M^p_\xi$. -/
theorem restrictZF_mem_of_mem_witness (p : GeneralAbrahamCond α) {ξ : Ordinal.{u}}
    (hξ : ξ ∈ p.witness) : p.restrictZF (p.models ξ) ∈ p.models ξ := by
  exact p.witness_restrict_mem ξ hξ

/-- Subset monotonicity $M^p_\xi \subseteq M^p_\zeta$ for $\xi \le \zeta \le \gamma_p$. -/
theorem models_subset_of_le (p : GeneralAbrahamCond α) {ξ ζ : Ordinal.{u}}
    (hξζ : ξ ≤ ζ) (hζ : ζ ≤ p.len) : p.models ξ ⊆ p.models ζ :=
  (eq_or_lt_of_le hξζ).elim (fun h ↦ h ▸ fun _ hx ↦ hx) fun hlt ↦
    (ZFSet.isTransitive_of_mem_countableElemSubmodels (p.models_mem ζ hζ)).subset_of_mem
      (p.models_strictMem hlt hζ)

/-- Strict monotonicity of ordinal heights $\delta_{M^p_\xi} < \delta_{M^p_\zeta}$ for
$\xi < \zeta \le \gamma_p$. -/
theorem ordHeight_models_strictMono (p : GeneralAbrahamCond α) {ξ ζ : Ordinal.{u}}
    (hξζ : ξ < ζ) (hζ : ζ ≤ p.len) :
    ZFSet.ordHeight (p.models ξ) < ZFSet.ordHeight (p.models ζ) :=
  ZFSet.ordHeight_lt_of_mem_countableElemSubmodels (p.models_mem ξ (hξζ.le.trans hζ))
    (p.models_mem ζ hζ) (p.models_strictMem hξζ hζ)

/-- Weak monotonicity of ordinal heights $\delta_{M^p_\xi} \le \delta_{M^p_\zeta}$. -/
theorem ordHeight_models_mono (p : GeneralAbrahamCond α) {ξ ζ : Ordinal.{u}}
    (hξζ : ξ ≤ ζ) (hζ : ζ ≤ p.len) :
    ZFSet.ordHeight (p.models ξ) ≤ ZFSet.ordHeight (p.models ζ) :=
  ZFSet.ordHeight_mono (p.models_subset_of_le hξζ hζ)

/-- Continuity of ordinal heights at limit stages $\delta \le \gamma_p$. -/
theorem ordHeight_models_limit (p : GeneralAbrahamCond α) {δ : Ordinal.{u}} (hδ : δ ≤ p.len)
    (hlim : Order.IsSuccLimit δ) :
    ZFSet.ordHeight (p.models δ) = ⨆ ξ : Set.Iio δ, ZFSet.ordHeight (p.models ξ.1) := by
  refine le_antisymm (le_of_forall_lt fun γ hγ ↦ ?_)
    (ciSup_le' fun ξ ↦ p.ordHeight_models_mono ξ.2.le hδ)
  have hγmem := (ZFSet.lt_ordHeight_iff_of_mem_countableElemSubmodels (p.models_mem δ hδ)).mp hγ
  rw [p.models_continuous δ hδ hlim, ZFSet.mem_iUnion] at hγmem
  obtain ⟨ξ, hξmem⟩ := hγmem
  exact ((ZFSet.lt_ordHeight_iff_of_mem_countableElemSubmodels
    (p.models_mem ξ.1 (ξ.2.le.trans hδ))).mpr hξmem).trans_le
    (le_ciSup Ordinal.bddAbove_of_small ξ)

/-- Injectivity of `p.models` on $[0, \gamma_p]$. -/
theorem models_inj_of_le (p : GeneralAbrahamCond α) {ξ ζ : Ordinal.{u}}
    (hξ : ξ ≤ p.len) (hζ : ζ ≤ p.len) (heq : p.models ξ = p.models ζ) : ξ = ζ := by
  rcases lt_trichotomy ξ ζ with hlt | rfl | hgt
  · exact absurd (heq ▸ p.ordHeight_models_strictMono hlt hζ) (lt_irrefl _)
  · rfl
  · exact absurd (heq ▸ p.ordHeight_models_strictMono hgt hξ) (lt_irrefl _)

/-- Membership between models of $p$ corresponds to strict index order on $[0, \gamma_p]$. -/
theorem models_mem_models_iff (p : GeneralAbrahamCond α) {ξ ζ : Ordinal.{u}}
    (hξ : ξ ≤ p.len) (hζ : ζ ≤ p.len) : p.models ξ ∈ p.models ζ ↔ ξ < ζ := by
  refine ⟨fun hmem ↦ ?_, fun hlt ↦ p.models_strictMem hlt hζ⟩
  rcases lt_trichotomy ξ ζ with hlt | rfl | hgt
  · exact hlt
  · exact absurd hmem (ZFSet.mem_irrefl _)
  · exact absurd hmem (ZFSet.mem_asymm (p.models_strictMem hgt hξ))

/-- Every index $\xi \le \gamma_p$ satisfies $\xi \le \delta_{M^p_\xi}$. -/
theorem le_ordHeight_models (p : GeneralAbrahamCond α) {ξ : Ordinal.{u}} (hξ : ξ ≤ p.len) :
    ξ ≤ ZFSet.ordHeight (p.models ξ) := by
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    by_contra! hlt
    exact ((ih _ hlt (hlt.le.trans hξ)).trans_lt (p.ordHeight_models_strictMono hlt hξ)).false

/-- Unconditional countability bound $\gamma_p < \omega_1$ for every $p \in \mathbb{P}[\alpha]$. -/
theorem len_lt_omega_one (p : GeneralAbrahamCond α) : p.len < (Cardinal.aleph 1).ord :=
  (p.le_ordHeight_models le_rfl).trans_lt (ZFSet.ordHeight_lt_omega_one (p.models_mem p.len le_rfl))

/-- Every side condition $f_p(M^p_\xi)$ ($\xi \le \gamma_p$) belongs to $H(\omega_1)$. -/
theorem side_mem_hereditarilyLt_aleph_one (p : GeneralAbrahamCond α) {ξ : Ordinal.{u}}
    (hξ : ξ ≤ p.len) : p.side ξ ∈ H_ (Cardinal.aleph 1) :=
  mem_hereditarilyLt_aleph_one_of_countable_subset (p.side_finite ξ hξ).countable <|
    (eq_or_lt_of_le hξ).elim (fun h ↦ h ▸ p.side_len_subset) fun hlt ↦
      (p.side_subset_succ ξ hlt).trans (p.models_mem (ξ + 1) (Order.add_one_le_of_lt hlt)).2.1

private lemma exists_ge_models_eq {p q : GeneralAbrahamCond α} (hsub : p.modelsSet ⊆ q.modelsSet)
    (ξ : Ordinal.{u}) (hξ : ξ ≤ p.len) : ∃ ζ ≤ q.len, ξ ≤ ζ ∧ q.models ζ = p.models ξ := by
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    obtain ⟨ζ, hζ, hζeq⟩ := mem_modelsSet_iff.mp (hsub (mem_modelsSet_iff.mpr ⟨ξ, hξ, rfl⟩))
    refine ⟨ζ, hζ, le_of_forall_lt fun ξ' hξ' ↦ ?_, hζeq⟩
    obtain ⟨ζ', hζ', hξ'ζ', hζ'eq⟩ := ih ξ' hξ' (hξ'.le.trans hξ)
    exact hξ'ζ'.trans_lt (lt_of_not_ge fun hle ↦ ((p.ordHeight_models_strictMono hξ' hξ).trans_le
      (hζeq ▸ hζ'eq ▸ q.ordHeight_models_mono hle hζ')).false)

/-- Injectivity of `GeneralAbrahamCond.toZFSet`. -/
theorem toZFSet_injective : Function.Injective (@toZFSet α) := by
  intro p q heq
  obtain ⟨hM, hF, hW⟩ := zfTriple_inj.mp ((toZFSet_def p).symm.trans (heq.trans (toZFSet_def q)))
  have hpq : p.modelsSet ⊆ q.modelsSet := hM ▸ fun _ h ↦ h
  have hqp : q.modelsSet ⊆ p.modelsSet := hM.symm ▸ fun _ h ↦ h
  have hlen : p.len = q.len := le_antisymm
    (let ⟨ζ, hζ, hle, _⟩ := exists_ge_models_eq hpq p.len le_rfl; hle.trans hζ)
    (let ⟨ζ, hζ, hle, _⟩ := exists_ge_models_eq hqp q.len le_rfl; hle.trans hζ)
  have hmod : ∀ ξ ≤ p.len, p.models ξ = q.models ξ := fun ξ hξ ↦ by
    obtain ⟨ζ, hζ, hξζ, hζeq⟩ := exists_ge_models_eq hpq ξ hξ
    obtain ⟨ξ', hξ', hζξ', hξ'eq⟩ := exists_ge_models_eq hqp ζ hζ
    have hξ'_eq : ξ' = ξ := p.models_inj_of_le hξ' hξ (hξ'eq.trans hζeq)
    exact hζeq.symm.trans (congrArg q.models (le_antisymm (hξ'_eq ▸ hζξ') hξζ))
  refine ext_of_le hlen hmod (fun ξ hξ ↦ ?_) (Set.ext fun ξ ↦ ⟨fun hξw ↦ ?_, fun hξw ↦ ?_⟩)
  · obtain ⟨ζ, hζq, hp_eq⟩ := mem_sideGraph_iff.mp (hF ▸ mem_sideGraph_iff.mpr ⟨ξ, hξ, rfl⟩)
    obtain ⟨hm, hs⟩ := ZFSet.pair_injective hp_eq
    exact hs.symm.trans
      (congrArg q.side (q.models_inj_of_le hζq (hlen ▸ hξ) (hm.trans (hmod ξ hξ))))
  · obtain ⟨ζ, hζw, hζeq⟩ := mem_witnessSet_iff.mp (hW ▸ mem_witnessSet_iff.mpr ⟨ξ, hξw, rfl⟩)
    exact (q.models_inj_of_le (q.witness_subset hζw) (hlen ▸ p.witness_subset hξw)
      (hζeq.trans (hmod ξ (p.witness_subset hξw)))) ▸ hζw
  · obtain ⟨ζ, hζw, hζeq⟩ := mem_witnessSet_iff.mp (hW.symm ▸ mem_witnessSet_iff.mpr ⟨ξ, hξw, rfl⟩)
    have hξp : ξ ≤ p.len := hlen.symm ▸ q.witness_subset hξw
    exact (p.models_inj_of_le (p.witness_subset hζw) hξp (hζeq.trans (hmod ξ hξp).symm)) ▸ hζw

/-- Every condition $p \in \mathbb{P}[\alpha]$ has ZFC encoding
$p.\text{toZFSet} \in H(\omega_1)$. -/
theorem toZFSet_mem_hereditarilyLt_aleph_one (p : GeneralAbrahamCond α) :
    p.toZFSet ∈ H_ (Cardinal.aleph 1) := by
  have hlen1 : p.len + 1 < Ordinal.omega 1 := Cardinal.ord_aleph 1 ▸
    (Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_aleph_one.le).add_one_lt p.len_lt_omega_one
  have : Countable (Set.Iic p.len) := ((Cardinal.countable_Iio_of_lt_omega_one hlen1).mono
    fun _ h ↦ Set.mem_Iio.mpr (Order.lt_add_one_iff.mpr h)).to_subtype
  have hM : p.modelsSet ∈ H_ (Cardinal.aleph 1) :=
    mem_hereditarilyLt_aleph_one_of_countable_subset
      (by rw [modelsSet_def, ZFSet.coe_range]; exact Set.countable_range _) fun z hz ↦ by
        obtain ⟨ξ, hξ, rfl⟩ := mem_modelsSet_iff.mp hz
        exact ZFSet.mem_hereditarilyLt_aleph_one_of_mem_countableElemSubmodels (p.models_mem ξ hξ)
  have hF : p.sideGraph ∈ H_ (Cardinal.aleph 1) :=
    mem_hereditarilyLt_aleph_one_of_countable_subset
      (by rw [sideGraph_def, ZFSet.coe_range]; exact Set.countable_range _) fun z hz ↦ by
        obtain ⟨ξ, hξ, rfl⟩ := mem_sideGraph_iff.mp hz
        exact ZFSet.kuratowskiPair_mem_hereditarilyLt Cardinal.aleph0_lt_aleph_one.le
          (ZFSet.mem_hereditarilyLt_aleph_one_of_mem_countableElemSubmodels (p.models_mem ξ hξ))
          (p.side_mem_hereditarilyLt_aleph_one hξ)
  exact zfTriple_mem_hereditarilyLt Cardinal.aleph0_lt_aleph_one.le hM hF
    (ZFSet.mem_hereditarilyLt_of_subset p.witnessSet_subset_modelsSet hM)

/-- Partial order on `GeneralAbrahamCond α`, where $q \le p$ means $\mathcal{M}_p \subseteq
\mathcal{M}_q$, $f_p(M) \subseteq f_q(M)$ for all $M \in \mathcal{M}_p$, and $\mathcal{W}_p
\subseteq \mathcal{W}_q$. -/
instance instPartialOrder (α : Ordinal.{u}) : PartialOrder (GeneralAbrahamCond α) where
  le q p := p.modelsSet ⊆ q.modelsSet ∧
    (∀ ξ ≤ p.len, ∀ ζ ≤ q.len, q.models ζ = p.models ξ → p.side ξ ⊆ q.side ζ) ∧
    p.witnessSet ⊆ q.witnessSet
  le_refl p := ⟨fun _ h ↦ h, fun ξ hξ ζ hζ heq ↦ by rw [p.models_inj_of_le hζ hξ heq], fun _ h ↦ h⟩
  le_trans r q p hrq hqp := ⟨hqp.1.trans hrq.1, fun ξ hξ ν hν heq ↦ by
    obtain ⟨ζ, hζ, hζeq⟩ := mem_modelsSet_iff.mp (hqp.1 (mem_modelsSet_iff.mpr ⟨ξ, hξ, rfl⟩))
    exact (hqp.2.1 ξ hξ ζ hζ hζeq).trans (hrq.2.1 ζ hζ ν hν (heq.trans hζeq.symm)),
    hqp.2.2.trans hrq.2.2⟩
  le_antisymm q p hqp hpq := by
    have hs : ∀ {a b : GeneralAbrahamCond α},
        a.modelsSet ⊆ b.modelsSet →
        (∀ ξ ≤ a.len, ∀ ζ ≤ b.len, b.models ζ = a.models ξ → a.side ξ ⊆ b.side ζ) →
        (∀ ξ ≤ b.len, ∀ ζ ≤ a.len, a.models ζ = b.models ξ → b.side ξ ⊆ a.side ζ) →
        a.sideGraph ⊆ b.sideGraph := fun {a b} hab h1 h2 z hz ↦ by
      obtain ⟨ξ, hξ, rfl⟩ := mem_sideGraph_iff.mp hz
      obtain ⟨ζ, hζ, hζeq⟩ := mem_modelsSet_iff.mp (hab (mem_modelsSet_iff.mpr ⟨ξ, hξ, rfl⟩))
      exact mem_sideGraph_iff.mpr ⟨ζ, hζ, by
        rw [hζeq, zfSet_subset_antisymm (h1 ξ hξ ζ hζ hζeq) (h2 ζ hζ ξ hξ hζeq.symm)]⟩
    exact toZFSet_injective (zfTriple_inj.mpr ⟨zfSet_subset_antisymm hpq.1 hqp.1,
      zfSet_subset_antisymm (hs hpq.1 hpq.2.1 hqp.2.1) (hs hqp.1 hqp.2.1 hpq.2.1),
      zfSet_subset_antisymm hpq.2.2 hqp.2.2⟩)

/-- Characterization of the extension relation $q \le p$ on `GeneralAbrahamCond α`. -/
@[simp, grind =]
theorem le_iff {q p : GeneralAbrahamCond α} :
    q ≤ p ↔ p.modelsSet ⊆ q.modelsSet ∧
      (∀ ξ ≤ p.len, ∀ ζ ≤ q.len, q.models ζ = p.models ξ → p.side ξ ⊆ q.side ζ) ∧
      p.witnessSet ⊆ q.witnessSet := by rfl

/-- Sufficient condition for $q \le p$ when $q$ end-extends $p$. -/
theorem le_of_initial {q p : GeneralAbrahamCond α} (hlen : p.len ≤ q.len)
    (hmod : ∀ ξ ≤ p.len, q.models ξ = p.models ξ) (hside : ∀ ξ ≤ p.len, p.side ξ ⊆ q.side ξ)
    (hwit : p.witness ⊆ q.witness) : q ≤ p :=
  ⟨fun _ hz ↦ let ⟨ξ, hξ, hx⟩ := mem_modelsSet_iff.mp hz
      mem_modelsSet_iff.mpr ⟨ξ, hξ.trans hlen, (hmod ξ hξ).trans hx⟩,
   fun ξ hξ _ hζ heq ↦
      (q.models_inj_of_le hζ (hξ.trans hlen) (heq.trans (hmod ξ hξ).symm)) ▸ hside ξ hξ,
   fun _ hz ↦ let ⟨ξ, hξw, hx⟩ := mem_witnessSet_iff.mp hz
      mem_witnessSet_iff.mpr ⟨ξ, hwit hξw, (hmod ξ (p.witness_subset hξw)).trans hx⟩⟩

/-- For any $\alpha > 0$ and $M \in \mathcal{S}$, the single-model condition
$\langle \{M\}, \{\langle M, \emptyset \rangle\}, \emptyset \rangle$ in `GeneralAbrahamCond α`. -/
noncomputable def singleModel (hα : 0 < α) (M : ZFSet.{u})
    (hM : M ∈ ZFSet.countableElemSubmodels) : GeneralAbrahamCond α where
  len := 0
  models ξ := if ξ = 0 then M else ∅
  side _ := ∅
  witness := ∅
  len_lt := hα
  models_mem ξ hξ := by rw [le_zero_iff.mp hξ]; simpa using hM
  models_strictMem _ _ hlt hζ := absurd (hlt.trans_le hζ) (not_lt_of_ge zero_le)
  models_continuous δ hδ hlim := absurd (le_zero_iff.mp hδ ▸ hlim) Ordinal.not_isSuccLimit_zero
  models_gt ξ hξ := ite_eq_right_iff.mpr fun h ↦ absurd h hξ.ne'
  side_finite _ _ := by rw [ZFSet.coe_empty]; exact Set.finite_empty
  side_subset_succ _ hξ := absurd hξ (not_lt_of_ge zero_le)
  side_len_subset _ hz := False.elim (ZFSet.notMem_empty _ hz)
  side_gt _ _ := rfl
  witness_subset _ h := False.elim h
  witness_restrict_mem _ h := False.elim h

/-- Bottom model of `singleModel hα M hM`. -/
@[simp, grind =]
theorem singleModel_models_zero (hα : 0 < α) (M : ZFSet.{u})
    (hM : M ∈ ZFSet.countableElemSubmodels) : (singleModel hα M hM).models 0 = M := by
  simp [singleModel]

/-- `GeneralAbrahamCond α` is nonempty whenever $0 < \alpha$. -/
theorem nonempty_of_pos (hα : 0 < α) : Nonempty (GeneralAbrahamCond α) :=
  let ⟨M, hM, _⟩ :=
    ZFSet.exists_mem_countableElemSubmodels_of_countable Set.countable_empty (Set.empty_subset _)
  ⟨singleModel hα M hM⟩

end GeneralAbrahamCond

/-- ZFC set encoding the domain of the general Abraham forcing $\mathbb{P}[\alpha]$. -/
noncomputable def generalAbrahamPoset (α : Ordinal.{u}) : ZFSet.{u} :=
  (H_ (Cardinal.aleph 1)).sep fun z ↦ ∃ p : GeneralAbrahamCond α, p.toZFSet = z

/-- Definitional unfolding of `generalAbrahamPoset`. -/
theorem generalAbrahamPoset_def (α : Ordinal.{u}) :
    generalAbrahamPoset α =
      (H_ (Cardinal.aleph 1)).sep fun z ↦ ∃ p : GeneralAbrahamCond α, p.toZFSet = z := by rfl

/-- Membership characterization for `generalAbrahamPoset α`. -/
@[simp, grind =]
theorem mem_generalAbrahamPoset_iff {α : Ordinal.{u}} {z : ZFSet.{u}} :
    z ∈ generalAbrahamPoset α ↔ ∃ p : GeneralAbrahamCond α, p.toZFSet = z := by
  rw [generalAbrahamPoset_def, ZFSet.mem_sep]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨p, hp⟩ ↦ ⟨hp ▸ p.toZFSet_mem_hereditarilyLt_aleph_one, p, hp⟩⟩

/-- Every condition in `generalAbrahamPoset α` belongs to $H(\omega_1)$. -/
theorem generalAbrahamPoset_subset_hereditarilyLt_aleph_one (α : Ordinal.{u}) :
    generalAbrahamPoset α ⊆ H_ (Cardinal.aleph 1) := by
  rw [generalAbrahamPoset_def]; exact ZFSet.sep_subset

/-- `generalAbrahamPoset α` belongs to $\mathcal{P}(H(\omega_1))$. -/
theorem generalAbrahamPoset_mem_powerset_hereditarilyLt_aleph_one (α : Ordinal.{u}) :
    generalAbrahamPoset α ∈ (H_ (Cardinal.aleph 1)).powerset :=
  ZFSet.mem_powerset.mpr (generalAbrahamPoset_subset_hereditarilyLt_aleph_one α)

/-- For $0 < \alpha$, `generalAbrahamPoset α` has cardinality at least $\aleph_1$ and therefore
does not belong to $H(\omega_1)$ as an element. -/
theorem not_generalAbrahamPoset_mem_hereditarilyLt_aleph_one {α : Ordinal.{u}} (hα : 0 < α) :
    generalAbrahamPoset α ∉ H_ (Cardinal.aleph 1) := by
  intro hmem
  have : Countable ↥(generalAbrahamPoset α : Set ZFSet.{u}) :=
    (card_le_aleph0_iff_countable.mp (Order.lt_succ_iff.mp
      (Cardinal.succ_aleph0 ▸ ZFSet.card_lt_of_mem_hereditarilyLt hmem))).to_subtype
  have : Countable (GeneralAbrahamCond α) := Function.Injective.countable
    (f := fun p : GeneralAbrahamCond α ↦ (⟨p.toZFSet, mem_generalAbrahamPoset_iff.mpr ⟨p, rfl⟩⟩ :
      ↥(generalAbrahamPoset α : Set ZFSet.{u})))
    fun _ _ h ↦ GeneralAbrahamCond.toZFSet_injective (congrArg Subtype.val h)
  have hω1 : (Cardinal.aleph 1 : Cardinal.{u}).ord = Ordinal.omega 1 := by simp [Cardinal.ord_aleph]
  obtain ⟨β, hβ, hSβ⟩ := Set.Countable.exists_lt_omega_one_forall_lt
    (Set.countable_range fun p : GeneralAbrahamCond α ↦ ZFSet.ordHeight (p.models 0)) (r := id)
    fun _ ⟨p, hp⟩ ↦ hp ▸ hω1 ▸ ZFSet.ordHeight_lt_omega_one (p.models_mem 0 zero_le)
  have hβH : β.toZFSet ∈ H_ (Cardinal.aleph 1) := by
    rw [ZFSet.mem_hereditarilyLt_iff, ZFSet.transitiveClosure_toZFSet, Ordinal.card_toZFSet]
    exact Cardinal.lt_ord.mp (hω1.symm ▸ hβ)
  obtain ⟨M, hM, hβM⟩ := ZFSet.exists_mem_countableElemSubmodels_of_countable
    (Set.countable_singleton β.toZFSet) (Set.singleton_subset_iff.mpr hβH)
  let p₀ := GeneralAbrahamCond.singleModel hα M hM
  have hlt1 : β < ZFSet.ordHeight (p₀.models 0) := by
    rw [GeneralAbrahamCond.singleModel_models_zero,
      ZFSet.lt_ordHeight_iff_of_mem_countableElemSubmodels hM]
    exact hβM (Set.mem_singleton _)
  exact (hlt1.trans (hSβ _ ⟨p₀, rfl⟩)).false

/-- ZFC relation encoding the extension preorder $q \le p$ on `generalAbrahamPoset α`. -/
noncomputable def generalAbrahamLe (α : Ordinal.{u}) : ZFSet.{u} :=
  ((generalAbrahamPoset α).prod (generalAbrahamPoset α)).sep fun w ↦
    ∃ q p : GeneralAbrahamCond α, q ≤ p ∧ w = ZFSet.pair q.toZFSet p.toZFSet

/-- Definitional unfolding of `generalAbrahamLe`. -/
theorem generalAbrahamLe_def (α : Ordinal.{u}) :
    generalAbrahamLe α =
      ((generalAbrahamPoset α).prod (generalAbrahamPoset α)).sep fun w ↦
        ∃ q p : GeneralAbrahamCond α, q ≤ p ∧ w = ZFSet.pair q.toZFSet p.toZFSet := by rfl

/-- Kuratowski-pair membership characterization for `generalAbrahamLe α`. -/
@[simp, grind =]
theorem pair_mem_generalAbrahamLe_iff {α : Ordinal.{u}} {qZF pZF : ZFSet.{u}} :
    ZFSet.pair qZF pZF ∈ generalAbrahamLe α ↔
      ∃ q p : GeneralAbrahamCond α, q ≤ p ∧ q.toZFSet = qZF ∧ p.toZFSet = pZF := by
  rw [generalAbrahamLe_def, ZFSet.mem_sep]
  refine ⟨fun ⟨_, q, p, hqp, heq⟩ ↦ ?_, fun ⟨q, p, hqp, hq, hp⟩ ↦ ?_⟩
  · obtain ⟨hq, hp⟩ := ZFSet.pair_injective heq; exact ⟨q, p, hqp, hq.symm, hp.symm⟩
  · subst hq hp
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨mem_generalAbrahamPoset_iff.mpr ⟨q, rfl⟩,
      mem_generalAbrahamPoset_iff.mpr ⟨p, rfl⟩⟩, q, p, hqp, rfl⟩

/-- `(generalAbrahamPoset α, generalAbrahamLe α)` is a set-theoretic forcing preorder. -/
theorem isZFPreorder_generalAbraham (α : Ordinal.{u}) :
    ZFSet.IsZFPreorder (generalAbrahamPoset α) (generalAbrahamLe α) := by
  refine ⟨by rw [generalAbrahamLe_def]; exact ZFSet.sep_subset,
    fun pZF hp ↦ ?_, fun rZF _ qZF _ pZF _ hrq hqp ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := mem_generalAbrahamPoset_iff.mp hp
    exact pair_mem_generalAbrahamLe_iff.mpr ⟨p, p, le_rfl, rfl, rfl⟩
  · obtain ⟨r, q₁, hrq', rfl, hq₁⟩ := pair_mem_generalAbrahamLe_iff.mp hrq
    obtain ⟨q₂, p, hqp', hq₂, rfl⟩ := pair_mem_generalAbrahamLe_iff.mp hqp
    obtain rfl : q₁ = q₂ := GeneralAbrahamCond.toZFSet_injective (hq₁.trans hq₂.symm)
    exact pair_mem_generalAbrahamLe_iff.mpr ⟨r, p, hrq'.trans hqp', rfl, rfl⟩

/-- `Fact` instance registering `isZFPreorder_generalAbraham α`. -/
instance instFactIsZFPreorderGeneralAbraham (α : Ordinal.{u}) :
    Fact (ZFSet.IsZFPreorder (generalAbrahamPoset α) (generalAbrahamLe α)) :=
  ⟨isZFPreorder_generalAbraham α⟩

/-- Canonical order isomorphism `GeneralAbrahamCond α ≃o ZFSet.ForcingCond (generalAbrahamPoset α)
(generalAbrahamLe α)`. -/
noncomputable def generalAbrahamOrderIso (α : Ordinal.{u}) :
    GeneralAbrahamCond α ≃o
      ZFSet.ForcingCond (generalAbrahamPoset α) (generalAbrahamLe α) where
  toFun p := ⟨p.toZFSet, mem_generalAbrahamPoset_iff.mpr ⟨p, rfl⟩⟩
  invFun x := Classical.choose (mem_generalAbrahamPoset_iff.mp x.mem)
  left_inv p := GeneralAbrahamCond.toZFSet_injective
    (Classical.choose_spec (mem_generalAbrahamPoset_iff.mp
      (mem_generalAbrahamPoset_iff.mpr ⟨p, rfl⟩)))
  right_inv x := ZFSet.ForcingCond.ext
    (Classical.choose_spec (mem_generalAbrahamPoset_iff.mp x.mem))
  map_rel_iff' {q p} := by
    rw [ZFSet.ForcingCond.le_iff, pair_mem_generalAbrahamLe_iff]
    refine ⟨fun ⟨q', p', hle, hq, hp⟩ ↦ ?_, fun hle ↦ ⟨q, p, hle, rfl, rfl⟩⟩
    obtain rfl := GeneralAbrahamCond.toZFSet_injective hq
    obtain rfl := GeneralAbrahamCond.toZFSet_injective hp
    exact hle

/-- Forward evaluation of `generalAbrahamOrderIso α` on underlying ZFC sets. -/
@[simp, grind =]
theorem generalAbrahamOrderIso_apply_val {α : Ordinal.{u}} (p : GeneralAbrahamCond α) :
    (generalAbrahamOrderIso α p).val = p.toZFSet := by rfl

/-- Inverse evaluation of `generalAbrahamOrderIso α` composed with `toZFSet`. -/
@[simp, grind =]
theorem generalAbrahamOrderIso_symm_toZFSet {α : Ordinal.{u}}
    (x : ZFSet.ForcingCond (generalAbrahamPoset α) (generalAbrahamLe α)) :
    ((generalAbrahamOrderIso α).symm x).toZFSet = x.val := by
  exact Classical.choose_spec (mem_generalAbrahamPoset_iff.mp x.mem)

/-! ### 4. Height Extension and Generic Club Addition -/

/-- For every infinite additively indecomposable countable ordinal $\alpha$, condition
$p \in \mathbb{P}[\alpha]$, and countable ordinal $\gamma < \omega_1$, there exists an extension
$q \le p$ with $\gamma < \delta_N$ for $N = M^q_{\gamma_q}$. -/
theorem exists_extension_gt_ordHeight {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) (p : GeneralAbrahamCond α) {γ : Ordinal.{u}}
    (hγ : γ < (Cardinal.aleph 1).ord) :
    ∃ q : GeneralAbrahamCond α, q ≤ p ∧ γ < ZFSet.ordHeight (q.models q.len) := by
  have hγH : γ.toZFSet ∈ H_ (Cardinal.aleph 1) := by
    rw [ZFSet.mem_hereditarilyLt_iff, ZFSet.transitiveClosure_toZFSet, Ordinal.card_toZFSet]
    exact Cardinal.lt_ord.mp hγ
  have htopH := ZFSet.mem_hereditarilyLt_aleph_one_of_mem_countableElemSubmodels
    (p.models_mem p.len le_rfl)
  have hsideH := p.side_mem_hereditarilyLt_aleph_one le_rfl
  obtain ⟨N, hN, hSN⟩ := ZFSet.exists_mem_countableElemSubmodels_of_countable
    (Set.to_countable ({p.models p.len, p.side p.len, γ.toZFSet} : Set ZFSet.{u}))
    (by rintro z (rfl | rfl | rfl) <;> assumption)
  have htop_N : p.models p.len ∈ N := hSN (Set.mem_insert _ _)
  have hside_N : p.side p.len ∈ N := hSN (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hγ_N : γ.toZFSet ∈ N :=
    hSN (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hN_tr := ZFSet.isTransitive_of_mem_countableElemSubmodels hN
  have hall_N : ∀ ξ ≤ p.len, p.models ξ ∈ N := fun ξ hξ ↦ (eq_or_lt_of_le hξ).elim
    (fun h ↦ h ▸ htop_N) fun hlt ↦ hN_tr.mem_trans (p.models_strictMem hlt le_rfl) htop_N
  let models' : Ordinal.{u} → ZFSet.{u} := fun ξ ↦
    if ξ ≤ p.len then p.models ξ else if ξ = p.len + 1 then N else ∅
  let side' : Ordinal.{u} → ZFSet.{u} := fun ξ ↦ if ξ ≤ p.len then p.side ξ else ∅
  have hm_le : ∀ ξ ≤ p.len, models' ξ = p.models ξ :=
    fun ξ hξ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hξ h
  have hm_top : models' (p.len + 1) = N := by
    simp [models', not_le_of_gt (Order.lt_add_one_iff.mpr le_rfl)]
  have hs_le : ∀ ξ ≤ p.len, side' ξ = p.side ξ :=
    fun ξ hξ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hξ h
  let q : GeneralAbrahamCond α :=
    { len := p.len + 1, models := models', side := side', witness := p.witness
      len_lt := hα.add_one_lt p.len_lt
      models_mem := fun ξ hξ ↦ (eq_or_lt_of_le hξ).elim (fun h ↦ by rw [h, hm_top]; exact hN)
        fun hlt ↦ by
          have hle := Order.lt_add_one_iff.mp hlt
          rw [hm_le ξ hle]; exact p.models_mem ξ hle
      models_strictMem := fun ξ ζ hlt hζ ↦ (eq_or_lt_of_le hζ).elim
        (fun h ↦ by
          have hξle := Order.lt_add_one_iff.mp (h ▸ hlt)
          rw [hm_le ξ hξle, h, hm_top]; exact hall_N ξ hξle)
        fun hζlt ↦ by
          have hζle := Order.lt_add_one_iff.mp hζlt
          rw [hm_le ξ (hlt.le.trans hζle), hm_le ζ hζle]; exact p.models_strictMem hlt hζle
      models_continuous := fun δ hδ hlim ↦ by
        have hδle := Order.lt_add_one_iff.mp (lt_of_le_of_ne hδ fun heq ↦
          Order.not_isSuccLimit_succ p.len (by rwa [Order.succ_eq_add_one, ← heq]))
        rw [hm_le δ hδle, p.models_continuous δ hδle hlim]
        exact congrArg ZFSet.iUnion (funext fun ξ ↦ (hm_le ξ.1 (ξ.2.le.trans hδle)).symm)
      models_gt := fun ξ hξ ↦ by
        simp [models', not_le_of_gt ((Order.lt_add_one_iff.mpr le_rfl).trans hξ), hξ.ne']
      side_finite := fun ξ _ ↦ by
        dsimp [side']; split_ifs with h
        · exact p.side_finite ξ h
        · rw [ZFSet.coe_empty]; exact Set.finite_empty
      side_subset_succ := fun ξ hξ ↦ by
        rcases eq_or_lt_of_le (Order.lt_add_one_iff.mp hξ) with rfl | hlt
        · rw [hs_le p.len le_rfl, hm_top]; exact hN_tr.subset_of_mem hside_N
        · rw [hs_le ξ hlt.le, hm_le (ξ + 1) (Order.add_one_le_of_lt hlt)]
          exact p.side_subset_succ ξ hlt
      side_len_subset := by simp [side', not_le_of_gt (Order.lt_add_one_iff.mpr le_rfl)]
      side_gt := fun ξ hξ ↦ by
        simp [side', not_le_of_gt ((Order.lt_add_one_iff.mpr le_rfl).trans hξ)]
      witness_subset := fun _ hξ ↦
        Set.mem_Iic.mpr ((p.witness_subset hξ).trans (Order.lt_add_one_iff.mpr le_rfl).le)
      witness_restrict_mem := fun ξ hξw ↦ by
        have hξle := p.witness_subset hξw
        rw [hm_le ξ hξle]
        let M := p.models ξ
        have hN_nM : N ∉ M := ZFSet.mem_asymm (hall_N ξ hξle)
        have hM_eq : rawModelsSet (p.len + 1) models' ∩ M = p.modelsSet ∩ M := by
          ext z; simp only [ZFSet.mem_inter, rawModelsSet, ZFSet.mem_range,
            GeneralAbrahamCond.mem_modelsSet_iff]
          refine and_congr_left fun hzM ↦ ⟨fun ⟨⟨ζ, hζ⟩, hζeq⟩ ↦ ?_, fun ⟨ζ, hζ, hζeq⟩ ↦
            ⟨⟨ζ, hζ.trans (Order.lt_add_one_iff.mpr le_rfl).le⟩, (hm_le ζ hζ).trans hζeq⟩⟩
          rcases eq_or_lt_of_le (Set.mem_Iic.mp hζ) with rfl | hlt
          · exact absurd (hm_top ▸ hζeq ▸ hzM) hN_nM
          · exact ⟨ζ, Order.lt_add_one_iff.mp hlt,
              (hm_le ζ (Order.lt_add_one_iff.mp hlt)).symm.trans hζeq⟩
        have hF_eq : ZFSet.zfRestrict (rawSideGraph (p.len + 1) models' side') (p.modelsSet ∩ M) =
            ZFSet.zfRestrict p.sideGraph (p.modelsSet ∩ M) := by
          ext z; simp only [ZFSet.mem_zfRestrict_iff, rawSideGraph, ZFSet.mem_range,
            GeneralAbrahamCond.mem_sideGraph_iff]
          refine and_congr_left fun ⟨x, hx, y, hxy⟩ ↦ ⟨fun ⟨⟨ζ, hζ⟩, hζeq⟩ ↦ ?_,
            fun ⟨ζ, hζ, hζeq⟩ ↦ ⟨⟨ζ, hζ.trans (Order.lt_add_one_iff.mpr le_rfl).le⟩,
              by rwa [hm_le ζ hζ, hs_le ζ hζ]⟩⟩
          rcases eq_or_lt_of_le (Set.mem_Iic.mp hζ) with rfl | hlt
          · rw [hm_top] at hζeq
            exact absurd ((ZFSet.pair_injective (hxy.symm.trans hζeq.symm)).1 ▸
              (ZFSet.mem_inter.mp hx).2) hN_nM
          · have hζle := Order.lt_add_one_iff.mp hlt
            rw [hm_le ζ hζle, hs_le ζ hζle] at hζeq; exact ⟨ζ, hζle, hζeq⟩
        have hW_eq : rawWitnessSet (p.len + 1) models' p.witness ∩ M = p.witnessSet ∩ M := by
          ext z; simp only [ZFSet.mem_inter, rawWitnessSet, ZFSet.mem_sep,
            GeneralAbrahamCond.mem_witnessSet_iff]
          refine and_congr_left fun hzM ↦ ⟨fun ⟨_, ζ, hζw, _, hζeq⟩ ↦
            ⟨ζ, hζw, (hm_le ζ (p.witness_subset hζw)).symm.trans hζeq⟩, fun ⟨ζ, hζw, hζeq⟩ ↦ ?_⟩
          have hζle := p.witness_subset hζw
          exact ⟨(ZFSet.mem_inter.mp (hM_eq.symm ▸ ZFSet.mem_inter.mpr
            ⟨GeneralAbrahamCond.mem_modelsSet_iff.mpr ⟨ζ, hζle, hζeq⟩, hzM⟩)).1,
            ζ, hζw, hζle.trans (Order.lt_add_one_iff.mpr le_rfl).le, (hm_le ζ hζle).trans hζeq⟩
        have heq : rawRestrictZF (p.len + 1) models' side' p.witness M = p.restrictZF M := by
          dsimp [rawRestrictZF]; rw [GeneralAbrahamCond.restrictZF_def, hM_eq, hF_eq, hW_eq]
        exact heq ▸ p.witness_restrict_mem ξ hξw }
  refine ⟨q, GeneralAbrahamCond.le_of_initial (Order.lt_add_one_iff.mpr le_rfl).le hm_le
    (fun ξ hξ ↦ by dsimp [q]; rw [hs_le ξ hξ]) (fun _ h ↦ h), ?_⟩
  change γ < ZFSet.ordHeight (models' (p.len + 1))
  rwa [hm_top, ZFSet.lt_ordHeight_iff_of_mem_countableElemSubmodels hN]

/-- ZFC dense open set $D_\gamma = \{q \in \mathbb{P}[\alpha] \mid \exists \xi \le \gamma_q,
\gamma \le \delta_{M_\xi}\}$ witnessing unboundedness above $\gamma < \omega_1$. -/
noncomputable def abrahamUnboundedZFDense (α γ : Ordinal.{u}) : ZFSet.{u} :=
  (generalAbrahamPoset α).sep fun z ↦
    ∃ q : GeneralAbrahamCond α, q.toZFSet = z ∧ ∃ ξ ≤ q.len, γ ≤ ZFSet.ordHeight (q.models ξ)

/-- Definitional unfolding of `abrahamUnboundedZFDense`. -/
theorem abrahamUnboundedZFDense_def (α γ : Ordinal.{u}) :
    abrahamUnboundedZFDense α γ =
      (generalAbrahamPoset α).sep fun z ↦
        ∃ q : GeneralAbrahamCond α, q.toZFSet = z ∧
          ∃ ξ ≤ q.len, γ ≤ ZFSet.ordHeight (q.models ξ) := by rfl

/-- Membership characterization for `abrahamUnboundedZFDense α γ`. -/
@[simp, grind =]
theorem mem_abrahamUnboundedZFDense_iff {α γ : Ordinal.{u}} {z : ZFSet.{u}} :
    z ∈ abrahamUnboundedZFDense α γ ↔
      ∃ q : GeneralAbrahamCond α, q.toZFSet = z ∧
        ∃ ξ ≤ q.len, γ ≤ ZFSet.ordHeight (q.models ξ) := by
  rw [abrahamUnboundedZFDense_def, ZFSet.mem_sep]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨q, hq, hξ⟩ ↦ ⟨mem_generalAbrahamPoset_iff.mpr ⟨q, hq⟩, q, hq, hξ⟩⟩

/-- `abrahamUnboundedZFDense α γ` is dense open in `(generalAbrahamPoset α, generalAbrahamLe α)`
for every $\gamma < \omega_1$. -/
theorem isZFDenseOpen_abrahamUnboundedZFDense {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) {γ : Ordinal.{u}} (hγ : γ < (Cardinal.aleph 1).ord) :
    ZFSet.IsZFDenseOpen (generalAbrahamPoset α) (generalAbrahamLe α)
      (abrahamUnboundedZFDense α γ) := by
  refine ⟨ZFSet.sep_subset, fun pZF hp ↦ ?_, fun dZF hd rZF _ hrd ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := mem_generalAbrahamPoset_iff.mp hp
    obtain ⟨q, hqp, hgt⟩ := exists_extension_gt_ordHeight hα p hγ
    exact ⟨q.toZFSet, ZFSet.mem_sep.mpr ⟨mem_generalAbrahamPoset_iff.mpr ⟨q, rfl⟩,
      q, rfl, q.len, le_rfl, hgt.le⟩, pair_mem_generalAbrahamLe_iff.mpr ⟨q, p, hqp, rfl, rfl⟩⟩
  · obtain ⟨_, q', hq'd, ξ, hξ, hγle⟩ := ZFSet.mem_sep.mp hd
    obtain ⟨r, q, hrq, rfl, hqd⟩ := pair_mem_generalAbrahamLe_iff.mp hrd
    obtain rfl : q' = q := GeneralAbrahamCond.toZFSet_injective (hq'd.trans hqd.symm)
    obtain ⟨ζ, hζ, hζeq⟩ := GeneralAbrahamCond.mem_modelsSet_iff.mp
      ((GeneralAbrahamCond.le_iff.mp hrq).1 (GeneralAbrahamCond.mem_modelsSet_iff.mpr ⟨ξ, hξ, rfl⟩))
    exact ZFSet.mem_sep.mpr ⟨mem_generalAbrahamPoset_iff.mpr ⟨r, rfl⟩, r, rfl, ζ, hζ, hζeq ▸ hγle⟩

private lemma exists_side_freeze_extension {α : Ordinal.{u}} (p : GeneralAbrahamCond α)
    {γ : Ordinal.{u}} (h0 : ZFSet.ordHeight (p.models 0) < γ)
    (htop : γ < ZFSet.ordHeight (p.models p.len))
    (hne : ∀ ξ ≤ p.len, ZFSet.ordHeight (p.models ξ) ≠ γ) :
    ∃ (δ : Ordinal.{u}) (q : GeneralAbrahamCond α), δ < γ ∧ q ≤ p ∧
      ∀ r : GeneralAbrahamCond α, r ≤ q → ∀ ν ≤ r.len,
        ¬ (δ < ZFSet.ordHeight (r.models ν) ∧ ZFSet.ordHeight (r.models ν) ≤ γ + 1) := by
  let I : Set Ordinal.{u} := {ξ : Ordinal.{u} | ξ ≤ p.len ∧ ZFSet.ordHeight (p.models ξ) < γ}
  let H : Set Ordinal.{u} := {ZFSet.ordHeight (p.models ξ) | ξ ∈ I}
  have h0I : (0 : Ordinal.{u}) ∈ I := ⟨zero_le, h0⟩
  have hI_bdd : BddAbove I := ⟨p.len, fun _ h ↦ h.1⟩
  have hH_bdd : BddAbove H := ⟨γ, by rintro _ ⟨ξ, hξ, rfl⟩; exact hξ.2.le⟩
  let δ : Ordinal.{u} := sSup H
  let η : Ordinal.{u} := sSup I
  have hη_le : η ≤ p.len := csSup_le ⟨0, h0I⟩ fun _ h ↦ h.1
  have hηI : η ∈ I := by
    by_contra hnotI
    have hη_lim : Order.IsSuccLimit η := by
      rcases Ordinal.zero_or_succ_or_isSuccLimit η with h | ⟨θ, hθ⟩ | hlim
      · exact False.elim (hnotI (h ▸ h0I))
      · rw [Order.succ_eq_add_one] at hθ
        have hle_θ : η ≤ θ := csSup_le ⟨0, h0I⟩ fun ξ hξ ↦
          Order.lt_add_one_iff.mp (lt_of_le_of_ne (hθ.symm ▸ le_csSup hI_bdd hξ)
            fun heq ↦ hnotI (hθ ▸ heq ▸ hξ))
        exact absurd (hθ.symm ▸ hle_θ) (not_le_of_gt (Order.lt_add_one_iff.mpr le_rfl))
      · exact hlim
    have hlim_le : ZFSet.ordHeight (p.models η) ≤ γ := by
      rw [p.ordHeight_models_limit hη_le hη_lim]; refine ciSup_le' fun ξ ↦ ?_
      obtain ⟨ξ', hξ'I, hξlt⟩ := (lt_csSup_iff hI_bdd ⟨0, h0I⟩).mp ξ.2
      exact ((p.ordHeight_models_strictMono hξlt hξ'I.1).trans hξ'I.2).le
    exact hnotI ⟨hη_le, lt_of_le_of_ne hlim_le (hne η hη_le)⟩
  have hδ_eq : ZFSet.ordHeight (p.models η) = δ := by
    refine le_antisymm (le_csSup hH_bdd ⟨η, hηI, rfl⟩) (csSup_le ⟨_, 0, h0I, rfl⟩ ?_)
    rintro _ ⟨ξ, hξI, rfl⟩
    exact p.ordHeight_models_mono (le_csSup hI_bdd hξI) hη_le
  have hη_lt_len : η < p.len := lt_of_le_of_ne hη_le fun h ↦ (hηI.2.trans (h ▸ htop)).false
  have hη1_le : η + 1 ≤ p.len := Order.add_one_le_of_lt hη_lt_len
  have hγ_lt_succ : γ < ZFSet.ordHeight (p.models (η + 1)) := lt_of_le_of_ne
    (le_of_not_gt fun hlt ↦ (not_le_of_gt (Order.lt_add_one_iff.mpr le_rfl))
      (le_csSup hI_bdd ⟨hη1_le, hlt⟩)) (hne (η + 1) hη1_le).symm
  have hζ_mem : (γ + 1).toZFSet ∈ p.models (η + 1) :=
    (ZFSet.lt_ordHeight_iff_of_mem_countableElemSubmodels (p.models_mem (η + 1) hη1_le)).mp <|
      (ZFSet.isSuccLimit_ordHeight_of_mem_countableElemSubmodels
        (p.models_mem (η + 1) hη1_le)).add_one_lt hγ_lt_succ
  let side' : Ordinal.{u} → ZFSet.{u} := fun ξ ↦
    if ξ = η then insert (γ + 1).toZFSet (p.side η) else p.side ξ
  let q : GeneralAbrahamCond α :=
    { len := p.len, models := p.models, side := side', witness := p.witness
      len_lt := p.len_lt, models_mem := p.models_mem, models_strictMem := p.models_strictMem
      models_continuous := p.models_continuous, models_gt := p.models_gt
      side_finite := fun ξ hξ ↦ by
        dsimp [side']; split_ifs with h
        · rw [ZFSet.coe_insert]; exact (p.side_finite η hη_le).insert _
        · exact p.side_finite ξ hξ
      side_subset_succ := fun ξ hξ ↦ by
        dsimp [side']; rcases eq_or_ne ξ η with rfl | hne_ξ
        · simp only [↓reduceIte]
          exact fun _ hz ↦ (ZFSet.mem_insert_iff.mp hz).elim (fun h ↦ h ▸ hζ_mem)
            (fun hz' ↦ p.side_subset_succ η hξ hz')
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_ξ]; exact p.side_subset_succ ξ hξ
      side_len_subset := by
        dsimp [side']; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hη_lt_len.ne']
        exact p.side_len_subset
      side_gt := fun ξ hξ ↦ by
        dsimp [side']; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hη_lt_len.trans hξ).ne']
        exact p.side_gt ξ hξ
      witness_subset := p.witness_subset
      witness_restrict_mem := fun ξ hξw ↦ by
        have hξle := p.witness_subset hξw
        let N := p.models ξ
        have hN := p.models_mem ξ hξle
        have hN_tr := ZFSet.isTransitive_of_mem_countableElemSubmodels hN
        have hp_mem : p.restrictZF N ∈ N := p.witness_restrict_mem ξ hξw
        rcases le_or_gt ξ η with hξη | hηξ
        · have hF_eq : ZFSet.zfRestrict (rawSideGraph p.len p.models side')
              (rawModelsSet p.len p.models ∩ N) =
              ZFSet.zfRestrict p.sideGraph (p.modelsSet ∩ N) := by
            ext z; simp only [ZFSet.mem_zfRestrict_iff, rawSideGraph, ZFSet.mem_range,
              GeneralAbrahamCond.mem_sideGraph_iff, GeneralAbrahamCond.modelsSet, ZFSet.mem_inter,
              rawModelsSet]
            refine and_congr_left fun ⟨x, ⟨⟨⟨θ, hθ⟩, hθx⟩, hxN⟩, y, hxy⟩ ↦ ?_
            have hθlt : θ < ξ := (p.models_mem_models_iff hθ hξle).mp (hθx ▸ hxN)
            refine ⟨fun ⟨⟨θ', hθ'⟩, hp⟩ ↦ ?_, fun ⟨θ', hθ', hp⟩ ↦ ⟨⟨θ', hθ'⟩, ?_⟩⟩
            · dsimp [side'] at hp; rcases eq_or_ne θ' η with rfl | hne_θ'
              · exact absurd (p.models_inj_of_le hθ hη_le
                  (hθx.trans (ZFSet.pair_injective (hxy.symm.trans hp.symm)).1))
                  (hθlt.trans_le hξη).ne
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_θ'] at hp; exact ⟨θ', hθ', hp⟩
            · dsimp [side']; rcases eq_or_ne θ' η with rfl | hne_θ'
              · exact absurd (p.models_inj_of_le hθ hη_le
                  (hθx.trans (ZFSet.pair_injective (hxy.symm.trans hp.symm)).1))
                  (hθlt.trans_le hξη).ne
              · rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hne_θ']
          have heq : rawRestrictZF p.len p.models side' p.witness N = p.restrictZF N := by
            dsimp [rawRestrictZF]; rw [GeneralAbrahamCond.restrictZF_def, hF_eq]; rfl
          exact heq ▸ hp_mem
        · rw [GeneralAbrahamCond.restrictZF_def, zfTriple_def] at hp_mem
          obtain ⟨hA_mem, hBC_mem⟩ := mem_of_pair_mem_of_isTransitive hN_tr hp_mem
          obtain ⟨hB_mem, hC_mem⟩ := mem_of_pair_mem_of_isTransitive hN_tr hBC_mem
          have hMη_dom : p.models η ∈ p.modelsSet ∩ N := ZFSet.mem_inter.mpr
            ⟨GeneralAbrahamCond.mem_modelsSet_iff.mpr ⟨η, hη_le, rfl⟩, p.models_strictMem hηξ hξle⟩
          have hold_N : ZFSet.pair (p.models η) (p.side η) ∈ N := hN_tr.mem_trans
            (ZFSet.pair_mem_zfRestrict_iff.mpr
              ⟨GeneralAbrahamCond.mem_sideGraph_iff.mpr ⟨η, hη_le, rfl⟩, hMη_dom⟩) hB_mem
          obtain ⟨hMη_N, hsideη_N⟩ := mem_of_pair_mem_of_isTransitive hN_tr hold_N
          have h1 : Cardinal.aleph0 ≤ Cardinal.aleph 1 := Cardinal.aleph0_lt_aleph_one.le
          let B_old := ZFSet.zfRestrict p.sideGraph (p.modelsSet ∩ N)
          let p_old := ZFSet.pair (p.models η) (p.side η)
          let p_new := ZFSet.pair (p.models η) (insert (γ + 1).toZFSet (p.side η))
          have hB_eq : ZFSet.zfRestrict (rawSideGraph p.len p.models side')
              (rawModelsSet p.len p.models ∩ N) = insert p_new (B_old \ {p_old}) := by
            ext z; rw [ZFSet.mem_insert_iff, ZFSet.mem_sdiff, ZFSet.mem_singleton,
              ZFSet.mem_zfRestrict_iff]
            constructor
            · rintro ⟨hzS, x, hx, y, rfl⟩
              obtain ⟨⟨θ, hθ⟩, hp⟩ := ZFSet.mem_range.mp hzS
              obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp
              rcases eq_or_ne θ η with rfl | hθη
              · left; simp [side', p_new]
              · right; rw [show side' θ = p.side θ from ite_eq_right_iff.mpr fun h ↦ absurd h hθη]
                exact ⟨ZFSet.pair_mem_zfRestrict_iff.mpr
                  ⟨GeneralAbrahamCond.mem_sideGraph_iff.mpr ⟨θ, hθ, rfl⟩, hx⟩,
                  fun hp_eq ↦ hθη (p.models_inj_of_le hθ hη_le (ZFSet.pair_injective hp_eq).1)⟩
            · rintro (rfl | ⟨hzB, hzne⟩)
              · exact ⟨ZFSet.mem_range.mpr ⟨⟨η, hη_le⟩, by simp [side', p_new]⟩,
                  p.models η, hMη_dom, _, rfl⟩
              · obtain ⟨⟨θ, hθ, hp⟩, x, hx, y, rfl⟩ := by
                  rwa [ZFSet.mem_zfRestrict_iff, GeneralAbrahamCond.mem_sideGraph_iff] at hzB
                obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp
                have hθη : θ ≠ η := fun h ↦ hzne (by subst h; rfl)
                have hsd : side' θ = p.side θ := ite_eq_right_iff.mpr fun h ↦ absurd h hθη
                exact ⟨ZFSet.mem_range.mpr ⟨⟨θ, Set.mem_Iic.mpr hθ⟩, by dsimp; rw [hsd]⟩,
                  p.models θ, hx, p.side θ, rfl⟩
          have hB_N : insert p_new (B_old \ {p_old}) ∈ N := elemSubmodel_insert_mem h1 hN.2
            (hN.2.pair_mem h1 hMη_N (elemSubmodel_insert_mem h1 hN.2
              (p.models_subset_of_le (Order.add_one_le_of_lt hηξ) hξle hζ_mem) hsideη_N))
            (elemSubmodel_sdiff_mem hN.2 hB_mem (hN.2.singleton_mem h1 hold_N))
          dsimp [rawRestrictZF]; rw [hB_eq, zfTriple_def]
          exact hN.2.pair_mem h1 hA_mem (hN.2.pair_mem h1 hB_N hC_mem) }
  have hqp : q ≤ p := GeneralAbrahamCond.le_of_initial le_rfl (fun _ _ ↦ rfl)
    (fun ξ _ ↦ by
      dsimp [q, side']; split_ifs with h
      · exact fun _ hz ↦ ZFSet.mem_insert_iff.mpr (.inr (h ▸ hz))
      · exact fun _ hz ↦ hz) (fun _ h ↦ h)
  refine ⟨δ, q, hδ_eq ▸ hηI.2, hqp, fun r hrq ν hν ⟨hδ_lt_ν, hν_le⟩ ↦ ?_⟩
  obtain ⟨θ, hθ, hθeq⟩ := GeneralAbrahamCond.mem_modelsSet_iff.mp
    ((GeneralAbrahamCond.le_iff.mp hrq).1
      (GeneralAbrahamCond.mem_modelsSet_iff.mpr ⟨η, hη_le, rfl⟩))
  have hθ_lt_ν : θ < ν := lt_of_not_ge fun hle ↦
    (hδ_lt_ν.trans_le (hδ_eq ▸ hθeq ▸ r.ordHeight_models_mono hle hθ)).false
  have hζ_side : (γ + 1).toZFSet ∈ q.side η := by change (γ + 1).toZFSet ∈ side' η; simp [side']
  exact (((ZFSet.lt_ordHeight_iff_of_mem_countableElemSubmodels (r.models_mem ν hν)).mpr
    (r.models_subset_of_le (Order.add_one_le_of_lt hθ_lt_ν) hν (r.side_subset_succ θ
      (hθ_lt_ν.trans_le hν) ((GeneralAbrahamCond.le_iff.mp hrq).2.1 η hη_le θ hθ hθeq
        hζ_side)))).trans_le hν_le).false

/-- Witness-set family on `Set.Iio (Cardinal.aleph 1).ord` assigning to each $\gamma < \omega_1$
the set of conditions in $\mathbb{P}[\alpha]$ containing a model of height $\delta_M = \gamma$. -/
def abrahamClubWitness (α : Ordinal.{u}) :
    Set.Iio (Cardinal.aleph 1).ord →
      Set (ZFSet.ForcingCond (generalAbrahamPoset α) (generalAbrahamLe α)) :=
  fun γ ↦ {p | ∃ q : GeneralAbrahamCond α,
    q.toZFSet = p.val ∧ ∃ ξ ≤ q.len, ZFSet.ordHeight (q.models ξ) = γ.1}

/-- Definitional unfolding of `abrahamClubWitness`. -/
theorem abrahamClubWitness_def (α : Ordinal.{u}) (γ : Set.Iio (Cardinal.aleph 1).ord) :
    abrahamClubWitness α γ = {p | ∃ q : GeneralAbrahamCond α,
      q.toZFSet = p.val ∧ ∃ ξ ≤ q.len, ZFSet.ordHeight (q.models ξ) = γ.1} := by rfl

/-- Membership characterization for `abrahamClubWitness`. -/
@[simp, grind =]
theorem mem_abrahamClubWitness_iff {α : Ordinal.{u}} {γ : Set.Iio (Cardinal.aleph 1).ord}
    {p : ZFSet.ForcingCond (generalAbrahamPoset α) (generalAbrahamLe α)} :
    p ∈ abrahamClubWitness α γ ↔ ∃ q : GeneralAbrahamCond α,
      q.toZFSet = p.val ∧ ∃ ξ ≤ q.len, ZFSet.ordHeight (q.models ξ) = γ.1 := by rfl

/-- Every witness fiber `abrahamClubWitness α γ` is downward closed (`IsLowerSet`). -/
theorem isLowerSet_abrahamClubWitness (α : Ordinal.{u}) (γ : Set.Iio (Cardinal.aleph 1).ord) :
    IsLowerSet (abrahamClubWitness α γ) := fun _ _ hrp hp ↦ by
  obtain ⟨q, hqp, ξ, hξ, hγ⟩ := mem_abrahamClubWitness_iff.mp hp
  obtain ⟨r', q', hrq, hr'val, hq'val⟩ :=
    pair_mem_generalAbrahamLe_iff.mp (ZFSet.ForcingCond.le_iff.mp hrp)
  obtain rfl : q = q' := GeneralAbrahamCond.toZFSet_injective (hqp.trans hq'val.symm)
  obtain ⟨ζ, hζ, hζeq⟩ := GeneralAbrahamCond.mem_modelsSet_iff.mp
    ((GeneralAbrahamCond.le_iff.mp hrq).1 (GeneralAbrahamCond.mem_modelsSet_iff.mpr ⟨ξ, hξ, rfl⟩))
  exact mem_abrahamClubWitness_iff.mpr ⟨r', hr'val, ζ, hζ, hζeq ▸ hγ⟩

/-- Dense open decision set at $\gamma < \omega_1$ ensuring that any generic filter either puts
$\gamma$ into $C$ or bounds $C \cap \gamma$ strictly below $\gamma$. -/
def abrahamClosedDecisionSet (α : Ordinal.{u}) (γ : Set.Iio (Cardinal.aleph 1).ord) :
    Set (ZFSet.ForcingCond (generalAbrahamPoset α) (generalAbrahamLe α)) :=
  {p | p ∈ abrahamClubWitness α γ ∨
    (∀ r ≤ p, ∀ ξ : Set.Iio γ.1,
      r ∉ abrahamClubWitness α ⟨ξ.1, Set.mem_Iio.mpr (ξ.2.trans γ.2)⟩) ∨
    ∃ β < γ.1, ∀ r ≤ p, ∀ ξ : Set.Ioo β γ.1,
      r ∉ abrahamClubWitness α ⟨ξ.1, Set.mem_Iio.mpr (ξ.2.2.trans γ.2)⟩}

/-- Membership characterization for `abrahamClosedDecisionSet`. -/
@[simp, grind =]
theorem mem_abrahamClosedDecisionSet_iff {α : Ordinal.{u}} {γ : Set.Iio (Cardinal.aleph 1).ord}
    {p : ZFSet.ForcingCond (generalAbrahamPoset α) (generalAbrahamLe α)} :
    p ∈ abrahamClosedDecisionSet α γ ↔ p ∈ abrahamClubWitness α γ ∨
      (∀ r ≤ p, ∀ ξ : Set.Iio γ.1,
        r ∉ abrahamClubWitness α ⟨ξ.1, Set.mem_Iio.mpr (ξ.2.trans γ.2)⟩) ∨
      ∃ β < γ.1, ∀ r ≤ p, ∀ ξ : Set.Ioo β γ.1,
        r ∉ abrahamClubWitness α ⟨ξ.1, Set.mem_Iio.mpr (ξ.2.2.trans γ.2)⟩ := by rfl

/-- Canonical family of dense open subsets of `ZFSet.ForcingCond (generalAbrahamPoset α)
(generalAbrahamLe α)` deciding unboundedness and closure of the generic club in $\omega_1$. -/
def abrahamClubDenseFamily (α : Ordinal.{u}) :
    Set (Set (ZFSet.ForcingCond (generalAbrahamPoset α) (generalAbrahamLe α))) :=
  (Set.range fun γ : Set.Iio (Cardinal.aleph 1).ord ↦
      {p | ∃ δ : Set.Ioo γ.1 (Cardinal.aleph 1).ord, p ∈ abrahamClubWitness α ⟨δ.1, δ.2.2⟩}) ∪
    (Set.range fun γ : Set.Iio (Cardinal.aleph 1).ord ↦ abrahamClosedDecisionSet α γ)

/-- Definitional unfolding of `abrahamClubDenseFamily`. -/
theorem abrahamClubDenseFamily_def (α : Ordinal.{u}) :
    abrahamClubDenseFamily α =
      (Set.range fun γ : Set.Iio (Cardinal.aleph 1).ord ↦
          {p | ∃ δ : Set.Ioo γ.1 (Cardinal.aleph 1).ord, p ∈ abrahamClubWitness α ⟨δ.1, δ.2.2⟩}) ∪
        (Set.range fun γ : Set.Iio (Cardinal.aleph 1).ord ↦ abrahamClosedDecisionSet α γ) := by rfl

/-- Every set in `abrahamClubDenseFamily α` is dense and downward closed (`IsLowerSet`). -/
theorem isDense_and_isLowerSet_of_mem_abrahamClubDenseFamily {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α)
    {D : Set (ZFSet.ForcingCond (generalAbrahamPoset α) (generalAbrahamLe α))}
    (hD : D ∈ abrahamClubDenseFamily α) : Forcing.IsDense D ∧ IsLowerSet D := by
  rw [abrahamClubDenseFamily_def] at hD
  rcases hD with ⟨γ, rfl⟩ | ⟨γ, rfl⟩
  · refine ⟨Forcing.isDense_iff.mpr fun p ↦ ?_,
      fun _ _ hrp ⟨δ, hp⟩ ↦ ⟨δ, isLowerSet_abrahamClubWitness α _ hrp hp⟩⟩
    obtain ⟨q₀, hqp₀, hgt⟩ :=
      exists_extension_gt_ordHeight hα ((generalAbrahamOrderIso α).symm p) γ.2
    refine ⟨generalAbrahamOrderIso α q₀, ?_, ⟨ZFSet.ordHeight (q₀.models q₀.len), hgt,
      ZFSet.ordHeight_lt_omega_one (q₀.models_mem q₀.len le_rfl)⟩,
      mem_abrahamClubWitness_iff.mpr ⟨q₀, rfl, q₀.len, le_rfl, rfl⟩⟩
    rw [← (generalAbrahamOrderIso α).apply_symm_apply p]
    exact (generalAbrahamOrderIso α).map_rel_iff.mpr hqp₀
  · refine ⟨Forcing.isDense_iff.mpr fun p ↦ ?_, fun _ _ hrp hp ↦ ?_⟩
    · by_cases hex_eq : ∃ q ≤ p, q ∈ abrahamClubWitness α γ
      · obtain ⟨q, hqp, hq⟩ := hex_eq
        exact ⟨q, hqp, mem_abrahamClosedDecisionSet_iff.mpr (.inl hq)⟩
      push Not at hex_eq
      by_cases hex_lt : ∃ p₁ ≤ p, ∃ ξ : Set.Iio γ.1,
          p₁ ∈ abrahamClubWitness α ⟨ξ.1, Set.mem_Iio.mpr (ξ.2.trans γ.2)⟩
      · obtain ⟨p₁, hp₁_p, ξ₀, hp₁_wit⟩ := hex_lt
        let c₁ := (generalAbrahamOrderIso α).symm p₁
        obtain ⟨c₁', hc₁'val, ν₀, hν₀, hν₀_eq⟩ := mem_abrahamClubWitness_iff.mp hp₁_wit
        obtain rfl : c₁' = c₁ := GeneralAbrahamCond.toZFSet_injective
          (hc₁'val.trans (generalAbrahamOrderIso_symm_toZFSet p₁).symm)
        obtain ⟨c₂, hc₂_c₁, hc₂_top⟩ := exists_extension_gt_ordHeight hα c₁ γ.2
        have hc₂_0 : ZFSet.ordHeight (c₂.models 0) < γ.1 := by
          obtain ⟨ζ, hζ, hζeq⟩ := GeneralAbrahamCond.mem_modelsSet_iff.mp
            ((GeneralAbrahamCond.le_iff.mp hc₂_c₁).1
              (GeneralAbrahamCond.mem_modelsSet_iff.mpr ⟨0, zero_le, rfl⟩))
          exact (c₂.ordHeight_models_mono zero_le hζ).trans_lt
            (hζeq ▸ (c₁.ordHeight_models_mono zero_le hν₀).trans_lt (hν₀_eq.symm ▸ ξ₀.2))
        have hp₂_p : generalAbrahamOrderIso α c₂ ≤ p :=
          ((by rw [← (generalAbrahamOrderIso α).apply_symm_apply p₁]
               exact (generalAbrahamOrderIso α).map_rel_iff.mpr hc₂_c₁ :
             generalAbrahamOrderIso α c₂ ≤ p₁)).trans hp₁_p
        obtain ⟨δ, q₀, hδ_lt, hq₀_c₂, hfreeze⟩ := exists_side_freeze_extension c₂ hc₂_0 hc₂_top
          fun ξ hξ heq ↦ hex_eq _ hp₂_p (mem_abrahamClubWitness_iff.mpr ⟨c₂, rfl, ξ, hξ, heq⟩)
        refine ⟨generalAbrahamOrderIso α q₀,
          ((generalAbrahamOrderIso α).map_rel_iff.mpr hq₀_c₂).trans hp₂_p,
          mem_abrahamClosedDecisionSet_iff.mpr (.inr (.inr ⟨δ, hδ_lt, fun r hrq ξ hr_wit ↦ ?_⟩))⟩
        obtain ⟨r₀, hr₀_val, ν, hν, hν_eq⟩ := mem_abrahamClubWitness_iff.mp hr_wit
        have hr₀_q₀ : r₀ ≤ q₀ := by
          have hs : (generalAbrahamOrderIso α).symm r = r₀ := GeneralAbrahamCond.toZFSet_injective
            ((generalAbrahamOrderIso_symm_toZFSet r).trans hr₀_val.symm)
          rw [← hs, ← (generalAbrahamOrderIso α).symm_apply_apply q₀]
          exact (generalAbrahamOrderIso α).symm.map_rel_iff.mpr hrq
        exact hfreeze r₀ hr₀_q₀ ν hν ⟨hν_eq.symm ▸ ξ.2.1,
          hν_eq.symm ▸ ξ.2.2.le.trans (Order.lt_add_one_iff.mpr le_rfl).le⟩
      · push Not at hex_lt
        exact ⟨p, le_rfl, mem_abrahamClosedDecisionSet_iff.mpr (.inr (.inl hex_lt))⟩
    · rw [mem_abrahamClosedDecisionSet_iff] at hp ⊢
      rcases hp with hp | hp | ⟨β, hβ, hp⟩
      · exact .inl (isLowerSet_abrahamClubWitness α γ hrp hp)
      · exact .inr (.inl fun s hsr ξ ↦ hp s (hsr.trans hrp) ξ)
      · exact .inr (.inr ⟨β, hβ, fun s hsr ξ ↦ hp s (hsr.trans hrp) ξ⟩)

/-- Canonical `RegularOpenAlgebra`-valued name $\dot{C}$ for the club added by
$\mathbb{P}[\alpha]$, constructed via `ZFSet.bvOrdSetName`. -/
noncomputable def abrahamClubBVName (α : Ordinal.{u}) :
    Forcing.BVSet.{u, u + 1} (Forcing.RegularOpenAlgebra
      (ZFSet.ForcingCond (generalAbrahamPoset α) (generalAbrahamLe α))) :=
  ZFSet.bvOrdSetName (abrahamClubWitness α)

/-- Definitional unfolding of `abrahamClubBVName`. -/
theorem abrahamClubBVName_def (α : Ordinal.{u}) :
    abrahamClubBVName α = ZFSet.bvOrdSetName (abrahamClubWitness α) := by rfl

/-- Boolean truth value of "$\gamma$ is a limit point (accumulation point below $\gamma$) of the
ordinal-set name $X$" in a complete Boolean algebra $B$. -/
noncomputable def bvIsOrdLimitPoint {B : Type*} [CompleteBooleanAlgebra B]
    (X : Forcing.BVSet.{u, _} B) (γ : Ordinal.{u}) : B :=
  (⨆ β : Set.Iio γ, Forcing.BVSet.bvMem (Forcing.BVSet.checkZF β.1.toZFSet) X) ⊓
    (⨅ β : Set.Iio γ,
      ⨆ ξ : Set.Ioo β.1 γ, Forcing.BVSet.bvMem (Forcing.BVSet.checkZF ξ.1.toZFSet) X)

/-- Definitional unfolding of `bvIsOrdLimitPoint`. -/
theorem bvIsOrdLimitPoint_def {B : Type*} [CompleteBooleanAlgebra B]
    (X : Forcing.BVSet.{u, _} B) (γ : Ordinal.{u}) :
    bvIsOrdLimitPoint X γ =
      (⨆ β : Set.Iio γ, Forcing.BVSet.bvMem (Forcing.BVSet.checkZF β.1.toZFSet) X) ⊓
        (⨅ β : Set.Iio γ,
          ⨆ ξ : Set.Ioo β.1 γ, Forcing.BVSet.bvMem (Forcing.BVSet.checkZF ξ.1.toZFSet) X) := by rfl

/-- **Boolean-Valued Unboundedness**: for every $\gamma < \omega_1$, the Boolean truth value of
$\exists \delta \in (\gamma, \omega_1), \check{\delta} \in \dot{C}$ in
`Forcing.RegularOpenAlgebra` is $\top$. -/
theorem bv_abrahamClubBVName_unbounded {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) {γ : Ordinal.{u}} (hγ : γ < (Cardinal.aleph 1).ord) :
    (⨆ δ : Set.Ioo γ (Cardinal.aleph 1).ord,
      Forcing.BVSet.bvMem (Forcing.BVSet.checkZF δ.1.toZFSet) (abrahamClubBVName α)) = ⊤ := by
  have hD := (isDense_and_isLowerSet_of_mem_abrahamClubDenseFamily hα
    (by rw [abrahamClubDenseFamily_def]; exact .inl ⟨⟨γ, hγ⟩, rfl⟩)).1
  rw [eq_top_iff, ← Forcing.biSup_toRegularOpen_eq_top_of_isDense hD]
  refine iSup₂_le fun q ⟨δ, hqδ⟩ ↦ le_iSup_of_le δ ?_
  rw [abrahamClubBVName_def, ZFSet.bvMem_checkZF_bvOrdSetName_of_lt _ δ.2.2]
  exact le_biSup Forcing.toRegularOpen hqδ

/-- **Boolean-Valued Closure (Forcing Form)**: if $p \Vdash \check{\gamma} \notin \dot{C}$ for
$\gamma < \omega_1$, then $p$ forces that $\gamma$ is not a limit point of $\dot{C}$. -/
theorem bv_not_limitPoint_of_forces_notMem {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α)
    (p : ZFSet.ForcingCond (generalAbrahamPoset α) (generalAbrahamLe α))
    {γ : Ordinal.{u}} (hγ : γ < (Cardinal.aleph 1).ord)
    (hp : Forcing.toRegularOpen p ≤
      (Forcing.BVSet.bvMem (Forcing.BVSet.checkZF γ.toZFSet) (abrahamClubBVName α))ᶜ) :
    Forcing.toRegularOpen p ≤ (bvIsOrdLimitPoint (abrahamClubBVName α) γ)ᶜ := by
  rw [le_compl_iff_disjoint_right, disjoint_iff]
  by_contra hne_bot
  obtain ⟨r₀, hr₀⟩ := Forcing.exists_toRegularOpen_le hne_bot
  obtain ⟨hr₀_p, hr₀_lim⟩ := le_inf_iff.mp hr₀
  obtain ⟨p₀, hp₀_r₀, hp₀_p⟩ := Forcing.compat_iff.mp
    (Forcing.toRegularOpen_le_iff.mp hr₀_p r₀ le_rfl)
  have hD_dec := (isDense_and_isLowerSet_of_mem_abrahamClubDenseFamily hα
    (by rw [abrahamClubDenseFamily_def]; exact .inr ⟨⟨γ, hγ⟩, rfl⟩)).1
  obtain ⟨q, hq_p₀, hqD⟩ := Forcing.isDense_iff.mp hD_dec p₀
  have hq_lim := (Forcing.toRegularOpen.monotone (hq_p₀.trans hp₀_r₀)).trans hr₀_lim
  rw [bvIsOrdLimitPoint_def] at hq_lim
  obtain ⟨hq_ne, hq_cof⟩ := le_inf_iff.mp hq_lim
  rcases mem_abrahamClosedDecisionSet_iff.mp hqD with hq_in | hq_empty | ⟨β, hβ, hq_gap⟩
  · have hq_mem : Forcing.toRegularOpen q ≤
        Forcing.BVSet.bvMem (Forcing.BVSet.checkZF γ.toZFSet) (abrahamClubBVName α) := by
      rw [abrahamClubBVName_def, ZFSet.bvMem_checkZF_bvOrdSetName_of_lt _ hγ]
      exact le_biSup Forcing.toRegularOpen hq_in
    have hq_nmem := (Forcing.toRegularOpen.monotone (hq_p₀.trans hp₀_p)).trans hp
    exact Forcing.toRegularOpen_ne_bot q (le_bot_iff.mp (by simpa using le_inf hq_mem hq_nmem))
  · have hbot : Forcing.toRegularOpen q ⊓ (⨆ β : Set.Iio γ,
        Forcing.BVSet.bvMem (Forcing.BVSet.checkZF β.1.toZFSet) (abrahamClubBVName α)) = ⊥ := by
      rw [inf_iSup_eq, iSup_eq_bot]; intro β
      rw [abrahamClubBVName_def, ZFSet.bvMem_checkZF_bvOrdSetName_of_lt _ (β.2.trans hγ),
        inf_iSup_eq, iSup_eq_bot]; intro s; rw [inf_iSup_eq, iSup_eq_bot]; intro hs
      exact Forcing.toRegularOpen_inf_eq_bot_iff.mpr fun hc ↦
        let ⟨r, hrq, hrs⟩ := Forcing.compat_iff.mp hc
        hq_empty r hrq β (isLowerSet_abrahamClubWitness α _ hrs hs)
    exact Forcing.toRegularOpen_ne_bot q ((inf_eq_left.mpr hq_ne).symm.trans hbot)
  · have hq_sup := hq_cof.trans (iInf_le _ (⟨β, hβ⟩ : Set.Iio γ))
    have hbot : Forcing.toRegularOpen q ⊓ (⨆ ξ : Set.Ioo β γ,
        Forcing.BVSet.bvMem (Forcing.BVSet.checkZF ξ.1.toZFSet) (abrahamClubBVName α)) = ⊥ := by
      rw [inf_iSup_eq, iSup_eq_bot]; intro ξ
      rw [abrahamClubBVName_def, ZFSet.bvMem_checkZF_bvOrdSetName_of_lt _ (ξ.2.2.trans hγ),
        inf_iSup_eq, iSup_eq_bot]; intro s; rw [inf_iSup_eq, iSup_eq_bot]; intro hs
      exact Forcing.toRegularOpen_inf_eq_bot_iff.mpr fun hc ↦
        let ⟨r, hrq, hrs⟩ := Forcing.compat_iff.mp hc
        hq_gap r hrq ξ (isLowerSet_abrahamClubWitness α _ hrs hs)
    exact Forcing.toRegularOpen_ne_bot q ((inf_eq_left.mpr hq_sup).symm.trans hbot)

/-- **Boolean-Valued Closure (Algebraic Inequality)**: in `Forcing.RegularOpenAlgebra`, being a
limit point of $\dot{C}$ below $\omega_1$ implies membership in $\dot{C}$. -/
theorem bvIsOrdLimitPoint_le_bvMem_abrahamClubBVName {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) {γ : Ordinal.{u}} (hγ : γ < (Cardinal.aleph 1).ord) :
    bvIsOrdLimitPoint (abrahamClubBVName α) γ ≤
      Forcing.BVSet.bvMem (Forcing.BVSet.checkZF γ.toZFSet) (abrahamClubBVName α) := by
  rw [← compl_compl (Forcing.BVSet.bvMem (Forcing.BVSet.checkZF γ.toZFSet) (abrahamClubBVName α)),
    le_compl_iff_disjoint_right, disjoint_iff]
  by_contra hne_bot
  obtain ⟨p, hp⟩ := Forcing.exists_toRegularOpen_le hne_bot
  obtain ⟨hpL, hpM⟩ := le_inf_iff.mp hp
  exact Forcing.toRegularOpen_ne_bot p (le_bot_iff.mp
    (by simpa using le_inf hpL (bv_not_limitPoint_of_forces_notMem hα p hγ hpM)))

/-- **Boolean-Valued Club Theorem**: in
`Forcing.RegularOpenAlgebra (ZFSet.ForcingCond (generalAbrahamPoset α) (generalAbrahamLe α))`, the
canonical ordinal-set name `abrahamClubBVName α` has Boolean value $\top$ of being unbounded and
closed under limit points in $\omega_1$. -/
theorem bv_abrahamClubBVName_isClub {α : Ordinal.{u}} (hα : IsInfAddIndecomposableCountable α) :
    ((⨅ γ : Set.Iio (Cardinal.aleph 1).ord,
        ⨆ δ : Set.Ioo γ.1 (Cardinal.aleph 1).ord,
          Forcing.BVSet.bvMem (Forcing.BVSet.checkZF δ.1.toZFSet) (abrahamClubBVName α)) ⊓
      (⨅ γ : Set.Iio (Cardinal.aleph 1).ord,
        bvIsOrdLimitPoint (abrahamClubBVName α) γ.1 ⇨
          Forcing.BVSet.bvMem (Forcing.BVSet.checkZF γ.1.toZFSet) (abrahamClubBVName α))) = ⊤ :=
  inf_eq_top_iff.mpr
    ⟨eq_top_iff.mpr (le_iInf fun γ ↦ (bv_abrahamClubBVName_unbounded hα γ.2).ge),
     eq_top_iff.mpr (le_iInf fun γ ↦ top_le_iff.mpr
       (himp_eq_top_iff.mpr (bvIsOrdLimitPoint_le_bvMem_abrahamClubBVName hα γ.2)))⟩

/-- Subset $C = \{\delta_M \colon M \in \mathcal{M}_p \text{ for some } p \in G\} \subseteq
\omega_1$ determined by a filter $G$ on $\mathbb{P}[\alpha]$. -/
def abrahamGenericClub (α : Ordinal.{u})
    (G : Order.PFilter (ZFSet.ForcingCond (generalAbrahamPoset α) (generalAbrahamLe α))) :
    Set (Set.Iio (Cardinal.aleph 1).ord) :=
  {γ | ∃ p ∈ G, p ∈ abrahamClubWitness α γ}

/-- Definitional unfolding of `abrahamGenericClub`. -/
theorem abrahamGenericClub_def (α : Ordinal.{u})
    (G : Order.PFilter (ZFSet.ForcingCond (generalAbrahamPoset α) (generalAbrahamLe α))) :
    abrahamGenericClub α G = {γ | ∃ p ∈ G, p ∈ abrahamClubWitness α γ} := by rfl

/-- Membership characterization for `abrahamGenericClub α G`. -/
@[simp, grind =]
theorem mem_abrahamGenericClub_iff {α : Ordinal.{u}}
    {G : Order.PFilter (ZFSet.ForcingCond (generalAbrahamPoset α) (generalAbrahamLe α))}
    {γ : Set.Iio (Cardinal.aleph 1).ord} :
    γ ∈ abrahamGenericClub α G ↔ ∃ p ∈ G, ∃ q : GeneralAbrahamCond α,
      q.toZFSet = p.val ∧ ∃ ξ ≤ q.len, ZFSet.ordHeight (q.models ξ) = γ.1 := by
  rw [abrahamGenericClub_def]; rfl

/-- **Generic Filter Club Lemma**: for every family $\mathcal{D}$ containing
`abrahamClubDenseFamily α` and every $\mathcal{D}$-generic filter $G$ on $\mathbb{P}[\alpha]$,
the set $C = \{\delta_M \colon M \in \mathcal{M}_p \text{ for some } p \in G\}$ is a club in
$\omega_1$. -/
theorem isClub_abrahamGenericClub {α : Ordinal.{u}}
    {𝒟 : Set (Set (ZFSet.ForcingCond (generalAbrahamPoset α) (generalAbrahamLe α)))}
    (h𝒟 : abrahamClubDenseFamily α ⊆ 𝒟)
    {G : Order.PFilter (ZFSet.ForcingCond (generalAbrahamPoset α) (generalAbrahamLe α))}
    (hG : G.IsGeneric 𝒟) : IsClub (abrahamGenericClub α G) := by
  have hG' : G.IsGeneric (abrahamClubDenseFamily α) := hG.mono h𝒟
  refine ⟨dirSupClosed_iff_of_linearOrder.mpr fun t ht htne γ hγ ↦ ?_, fun γ ↦ ?_⟩
  · by_cases hγt : γ ∈ t
    · exact ht hγt
    obtain ⟨x₀, hx₀⟩ := htne
    have hx₀_lt : x₀ < γ := lt_of_le_of_ne (hγ.1 hx₀) fun h ↦ hγt (h ▸ hx₀)
    obtain ⟨p, hpD, hpG⟩ := hG' (abrahamClosedDecisionSet α γ)
      (by rw [abrahamClubDenseFamily_def]; exact .inr ⟨γ, rfl⟩)
    rcases mem_abrahamClosedDecisionSet_iff.mp hpD with hp_in | hp_empty | ⟨β, hβ, hp_gap⟩
    · exact ⟨p, hpG, hp_in⟩
    · obtain ⟨p₀, hp₀G, hp₀_wit⟩ := ht hx₀
      obtain ⟨r, hrp, hrp₀⟩ := Forcing.compat_iff.mp (G.compat hpG hp₀G)
      exact absurd (isLowerSet_abrahamClubWitness α x₀ hrp₀ hp₀_wit)
        (hp_empty r hrp ⟨x₀.1, hx₀_lt⟩)
    · have hnot_ub : ¬ (⟨β, hβ.trans γ.2⟩ : Set.Iio (Cardinal.aleph 1).ord) ∈ upperBounds t :=
        fun hub ↦ (Subtype.mk_lt_mk.mpr hβ).not_ge (hγ.2 hub)
      rw [mem_upperBounds] at hnot_ub; push Not at hnot_ub
      obtain ⟨x, hxt, hβx⟩ := hnot_ub
      obtain ⟨pₓ, hpₓG, hpₓ_wit⟩ := ht hxt
      obtain ⟨r, hrp, hrpₓ⟩ := Forcing.compat_iff.mp (G.compat hpG hpₓG)
      exact absurd (isLowerSet_abrahamClubWitness α x hrpₓ hpₓ_wit)
        (hp_gap r hrp ⟨x.1, Subtype.mk_lt_mk.mp hβx,
          lt_of_le_of_ne (hγ.1 hxt) fun h ↦ hγt (Subtype.ext h ▸ hxt)⟩)
  · obtain ⟨p, ⟨δ, hpδ⟩, hpG⟩ := hG' _ (by rw [abrahamClubDenseFamily_def]; exact .inl ⟨γ, rfl⟩)
    exact ⟨⟨δ.1, δ.2.2⟩, ⟨p, hpG, hpδ⟩, δ.2.1.le⟩

/-- Rasiowa–Sikorski existence of a generic filter meeting any countable subfamily of
`abrahamClubDenseFamily α` below any condition $p \in \mathbb{P}[\alpha]$. -/
theorem exists_generic_pfilter_abrahamClubDenseFamily {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α)
    {𝒮 : Set (Set (ZFSet.ForcingCond (generalAbrahamPoset α) (generalAbrahamLe α)))}
    (h𝒮 : 𝒮.Countable) (hsub : 𝒮 ⊆ abrahamClubDenseFamily α)
    (p : ZFSet.ForcingCond (generalAbrahamPoset α) (generalAbrahamLe α)) :
    ∃ G : Order.PFilter (ZFSet.ForcingCond (generalAbrahamPoset α) (generalAbrahamLe α)),
      p ∈ G ∧ G.IsGeneric 𝒮 :=
  Forcing.exists_generic_pfilter 𝒮 h𝒮
    (fun _ hD ↦ (isDense_and_isLowerSet_of_mem_abrahamClubDenseFamily hα (hsub hD)).1) p

end Papers.arxiv_2409_09697
