module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Andrews, Steffen Lempp, Alberto
   Marcone, Joseph S. Miller, Manlio Valenti, "A jump operator on the Weihrauch degrees",
   arXiv:2402.13163, https://arxiv.org/abs/2402.13163v2, DOI:
   https://doi.org/10.1177/22113568241309768. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.ComputableAnalysis.Omniscience.Parallelization

/-!
# Baire-Space Problem Operators, Bottom Degree, and Parallel Products

This module develops the foundational problem constructors, domain-restriction and empty-problem
APIs, and parallel-product monotonicity on `Weihrauch.Problem` and `Computability.WeihrauchDegree`
under standard Lean axioms for the formalization of Andrews, Lempp, Marcone, Miller, and Valenti,
*A jump operator on the Weihrauch degrees* (`arXiv:2402.13163v2`):

- Direct Baire-space multi-function bundling `ofBaireMulti`, idempotence of
  `Weihrauch.Problem.toBaire`, strong Weihrauch `toBaire` invariance, and forward/backward
  characterizations of computable Weihrauch and strong Weihrauch reducibility on Baire space
  (`weihrauchReducible_baire_iff`, `strongWeihrauchReducible_baire_iff`).
- Domain restriction `restrictDom`, the bottom Baire-space problem `emptyProblem`, the `OrderBot`
  instance on `Computability.WeihrauchDegree`, and computable-input criteria below
  `Weihrauch.Problem.idBaire`.
- Monotonicity of binary parallel products `Weihrauch.Problem.prod` under computable strong and
  ordinary Weihrauch reducibility and compatibility with `Problem.toBaire`.

## Main declarations

- `Papers.arxiv_2402_13163.ofBaireMulti`, `Papers.arxiv_2402_13163.toBaire_eq_self`,
  `Papers.arxiv_2402_13163.weihrauchReducible_baire_iff`,
  `Papers.arxiv_2402_13163.strongWeihrauchReducible_baire_iff`.
- `Papers.arxiv_2402_13163.restrictDom`, `Papers.arxiv_2402_13163.emptyProblem`,
  `Papers.arxiv_2402_13163.instOrderBotWeihrauchDegree`,
  `Papers.arxiv_2402_13163.weihrauchReducible_idBaire_of_mem_realizerDom`.
- `Papers.arxiv_2402_13163.strongWeihrauchReducible_prod`,
  `Papers.arxiv_2402_13163.weihrauchReducible_prod`.

## Source correspondence

- `jump.tex` (`arXiv:2402.13163v2`,
  lines 197–253): Baire-space Weihrauch and strong Weihrauch reducibility, bottom degree
  `emptyProblem` / `OrderBot`, and parallel product monotonicity.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_13163

open Weihrauch Computability
open scoped Topology

section BaireConstructorAndToBaire

/-- Bundles a partial multi-function on Baire space $\mathbb{N} \to \mathbb{N}$ as a computational
problem equipped with `Representation.idBaire` on both domain and codomain. -/
def ofBaireMulti (M : Multifunction (ℕ → ℕ) (ℕ → ℕ)) : Problem (ℕ → ℕ) (ℕ → ℕ) :=
  ⟨Representation.idBaire, Representation.idBaire, M⟩

/-- Definitional equality for `ofBaireMulti`. -/
theorem ofBaireMulti_def (M : Multifunction (ℕ → ℕ) (ℕ → ℕ)) :
    ofBaireMulti M = ⟨Representation.idBaire, Representation.idBaire, M⟩ := by rfl

/-- Input representation of `ofBaireMulti M`. -/
@[simp, grind =] theorem ofBaireMulti_ρX (M : Multifunction (ℕ → ℕ) (ℕ → ℕ)) :
    (ofBaireMulti M).ρX = Representation.idBaire := by rfl

/-- Output representation of `ofBaireMulti M`. -/
@[simp, grind =] theorem ofBaireMulti_ρY (M : Multifunction (ℕ → ℕ) (ℕ → ℕ)) :
    (ofBaireMulti M).ρY = Representation.idBaire := by rfl

/-- Underlying multi-function of `ofBaireMulti M`. -/
@[simp, grind =] theorem ofBaireMulti_toMultifunction (M : Multifunction (ℕ → ℕ) (ℕ → ℕ)) :
    (ofBaireMulti M).toMultifunction = M := by rfl

/-- Input domain of `ofBaireMulti M`. -/
@[grind =] theorem ofBaireMulti_dom (M : Multifunction (ℕ → ℕ) (ℕ → ℕ)) :
    (ofBaireMulti M).dom = M.dom := by rfl

/-- Realizer domain of `ofBaireMulti M`. -/
@[simp, grind =] theorem ofBaireMulti_realizerDom (M : Multifunction (ℕ → ℕ) (ℕ → ℕ)) :
    (ofBaireMulti M).realizerDom = M.dom := by
  ext p; simp [Problem.mem_realizerDom_iff]

/-- The multi-function domain of `f.toBaire` coincides with `f.realizerDom`. -/
@[simp, grind =] theorem toBaire_toMultifunction_dom {X Y : Type*} (f : Problem X Y) :
    f.toBaire.toMultifunction.dom = f.realizerDom := by
  ext p
  simp only [Multifunction.mem_dom_iff, Set.nonempty_def, Problem.mem_toBaire_toMultifunction_iff,
    Problem.mem_realizerDom_iff, Representation.isName_iff_mem, Problem.dom_eq]
  refine ⟨fun ⟨_, x, hxp, hne, _⟩ ↦ ⟨x, hxp, hne⟩, fun ⟨x, hxp, y, hy⟩ ↦ ?_⟩
  obtain ⟨q, hq⟩ := f.ρY.exists_mem y
  exact ⟨q, x, hxp, ⟨y, hy⟩, y, hq, hy⟩

/-- The input domain of `f.toBaire` coincides with `f.realizerDom`. -/
@[grind =] theorem toBaire_dom {X Y : Type*} (f : Problem X Y) :
    f.toBaire.dom = f.realizerDom := toBaire_toMultifunction_dom f

/-- The realizer domain of `f.toBaire` coincides with `f.realizerDom`. -/
@[simp, grind =] theorem toBaire_realizerDom {X Y : Type*} (f : Problem X Y) :
    f.toBaire.realizerDom = f.realizerDom := by ext p; simp

/-- Any Baire-space problem whose input and output representations are `Representation.idBaire`
equals its own Baire reflection `f.toBaire`. -/
theorem toBaire_eq_self {f : Problem (ℕ → ℕ) (ℕ → ℕ)}
    (hX : f.ρX = Representation.idBaire) (hY : f.ρY = Representation.idBaire) :
    f.toBaire = f := by
  refine Problem.ext (by simp [hX]) (by simp [hY]) (Multifunction.ext fun p q ↦ ?_)
  rw [Problem.mem_toBaire_toMultifunction_iff, hX, hY]
  simp only [Representation.mem_idBaire_iff, exists_eq_left]
  exact ⟨fun ⟨_, hq⟩ ↦ hq, fun hq ↦ ⟨⟨q, hq⟩, hq⟩⟩

/-- Baire reflection fixes `ofBaireMulti M`. -/
@[simp, grind =] theorem toBaire_ofBaireMulti (M : Multifunction (ℕ → ℕ) (ℕ → ℕ)) :
    (ofBaireMulti M).toBaire = ofBaireMulti M :=
  toBaire_eq_self (ofBaireMulti_ρX M) (ofBaireMulti_ρY M)

/-- Baire reflection `Problem.toBaire` is idempotent. -/
@[simp, grind =] theorem toBaire_toBaire {X Y : Type*} (f : Problem X Y) :
    f.toBaire.toBaire = f.toBaire :=
  toBaire_eq_self (Problem.toBaire_ρX f) (Problem.toBaire_ρY f)

/-- Baire reflection fixes `Problem.idBaire`. -/
@[simp, grind =] theorem toBaire_idBaire : Problem.idBaire.toBaire = Problem.idBaire :=
  toBaire_eq_self Problem.idBaire_ρX Problem.idBaire_ρY

/-- Baire reflection fixes `Problem.lim`. -/
@[simp, grind =] theorem toBaire_lim : Problem.lim.toBaire = Problem.lim :=
  toBaire_eq_self Problem.lim_ρX Problem.lim_ρY

end BaireConstructorAndToBaire

section RestrictDomAndEmpty

/-- Restricts the input domain of a computational problem `f : Problem X Y` to a subset
`A : Set X`, keeping valid outputs unchanged on `A` and empty outside `A`. -/
def restrictDom {X Y : Type*} (f : Problem X Y) (A : Set X) : Problem X Y :=
  ⟨f.ρX, f.ρY, ⟨fun x ↦ {y : Y | x ∈ A ∧ y ∈ f.toMultifunction x}⟩⟩

/-- Definitional equality for `restrictDom`. -/
theorem restrictDom_def {X Y : Type*} (f : Problem X Y) (A : Set X) :
    restrictDom f A = ⟨f.ρX, f.ρY, ⟨fun x ↦ {y : Y | x ∈ A ∧ y ∈ f.toMultifunction x}⟩⟩ := by
  rfl

/-- Input representation of `restrictDom f A`. -/
@[simp, grind =] theorem restrictDom_ρX {X Y : Type*} (f : Problem X Y) (A : Set X) :
    (restrictDom f A).ρX = f.ρX := by rfl

/-- Output representation of `restrictDom f A`. -/
@[simp, grind =] theorem restrictDom_ρY {X Y : Type*} (f : Problem X Y) (A : Set X) :
    (restrictDom f A).ρY = f.ρY := by rfl

/-- Membership characterization for `(restrictDom f A).toMultifunction x`. -/
@[simp, grind =] theorem mem_restrictDom_toMultifunction_iff {X Y : Type*}
    {f : Problem X Y} {A : Set X} {x : X} {y : Y} :
    y ∈ (restrictDom f A).toMultifunction x ↔ x ∈ A ∧ y ∈ f.toMultifunction x := by rfl

/-- Multi-function domain of `restrictDom f A`. -/
@[simp, grind =] theorem restrictDom_toMultifunction_dom {X Y : Type*}
    (f : Problem X Y) (A : Set X) :
    (restrictDom f A).toMultifunction.dom = A ∩ f.toMultifunction.dom := by
  ext x
  simp only [Multifunction.mem_dom_iff, Set.nonempty_def, mem_restrictDom_toMultifunction_iff,
    Set.mem_inter_iff]
  exact ⟨fun ⟨y, hxA, hy⟩ ↦ ⟨hxA, y, hy⟩, fun ⟨hxA, y, hy⟩ ↦ ⟨y, hxA, hy⟩⟩

/-- The input domain of `restrictDom f A` equals `A ∩ f.dom`. -/
@[grind =] theorem restrictDom_dom {X Y : Type*} (f : Problem X Y) (A : Set X) :
    (restrictDom f A).dom = A ∩ f.dom := restrictDom_toMultifunction_dom f A

/-- The empty computational problem on Baire space with empty domain everywhere. -/
def emptyProblem : Problem (ℕ → ℕ) (ℕ → ℕ) := ofBaireMulti ⟨fun _ ↦ ∅⟩

/-- Definitional equality for `emptyProblem`. -/
theorem emptyProblem_def : emptyProblem = ofBaireMulti ⟨fun _ ↦ ∅⟩ := by rfl

/-- Input representation of `emptyProblem`. -/
@[simp, grind =] theorem emptyProblem_ρX : emptyProblem.ρX = Representation.idBaire := by rfl

/-- Output representation of `emptyProblem`. -/
@[simp, grind =] theorem emptyProblem_ρY : emptyProblem.ρY = Representation.idBaire := by rfl

/-- No stream belongs to `emptyProblem.toMultifunction p`. -/
@[simp] theorem notMem_emptyProblem_toMultifunction (p q : ℕ → ℕ) :
    q ∉ emptyProblem.toMultifunction p := Set.notMem_empty q

/-- Multi-function domain of `emptyProblem`. -/
@[simp, grind =] theorem emptyProblem_toMultifunction_dom :
    emptyProblem.toMultifunction.dom = ∅ := by
  ext p; simp [Set.nonempty_def]

/-- The input domain of `emptyProblem` is empty. -/
@[grind =] theorem emptyProblem_dom : emptyProblem.dom = ∅ := emptyProblem_toMultifunction_dom

/-- The realizer domain of `emptyProblem` is empty. -/
@[simp, grind =] theorem emptyProblem_realizerDom : emptyProblem.realizerDom = ∅ := by
  ext p; simp [Problem.mem_realizerDom_iff]

/-- Baire reflection fixes `emptyProblem`. -/
@[simp, grind =] theorem toBaire_emptyProblem : emptyProblem.toBaire = emptyProblem :=
  toBaire_eq_self emptyProblem_ρX emptyProblem_ρY

end RestrictDomAndEmpty

section BaireReductions

/-- Left `Problem.toBaire` invariance of `StrongWeihrauchReducible`. -/
theorem strongWeihrauchReducible_toBaire_left {X Y U V : Type*}
    {f : Problem X Y} {g : Problem U V} :
    StrongWeihrauchReducible f.toBaire g ↔ StrongWeihrauchReducible f g :=
  ⟨(strongWeihrauchEquiv_toBaire f).1.trans, (strongWeihrauchEquiv_toBaire f).2.trans⟩

/-- Right `Problem.toBaire` invariance of `StrongWeihrauchReducible`. -/
theorem strongWeihrauchReducible_toBaire_right {X Y U V : Type*}
    {f : Problem X Y} {g : Problem U V} :
    StrongWeihrauchReducible f g.toBaire ↔ StrongWeihrauchReducible f g :=
  ⟨fun h ↦ h.trans (strongWeihrauchEquiv_toBaire g).2,
    fun h ↦ h.trans (strongWeihrauchEquiv_toBaire g).1⟩

/-- Direct forward/backward characterization of computable Weihrauch reducibility between problems
on Baire space equipped with `Representation.idBaire`. -/
theorem weihrauchReducible_baire_iff {f g : Problem (ℕ → ℕ) (ℕ → ℕ)}
    (hfX : f.ρX = Representation.idBaire) (hfY : f.ρY = Representation.idBaire)
    (hgX : g.ρX = Representation.idBaire) (hgY : g.ρY = Representation.idBaire) :
    WeihrauchReducible f g ↔
      ∃ Φ Ψ : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable Φ ∧ IsType2Computable Ψ ∧
        ∀ p ∈ f.dom, ∃ hp ∈ Φ p, hp ∈ g.dom ∧
          ∀ q ∈ g.toMultifunction hp, ∃ r ∈ Ψ (pairStream p q), r ∈ f.toMultifunction p := by
  rw [weihrauchReducible_iff_pointwise]
  refine exists₂_congr fun Φ Ψ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [hfX, hfY, hgX, hgY, Representation.mem_idBaire_iff, Problem.dom_eq,
    Multifunction.mem_dom_iff]
  refine ⟨fun h p hp ↦ ?_, fun h p x hxp hp ↦ ?_⟩
  · obtain ⟨hp', hhp', u, hu_eq, hgu, hpost⟩ := h rfl hp
    subst u
    exact ⟨hp', hhp', hgu, fun q hq ↦ by
      obtain ⟨r, hr, y, hy_eq, hy⟩ := hpost rfl hq
      subst y
      exact ⟨r, hr, hy⟩⟩
  · subst x
    obtain ⟨hp', hhp', hgu, hpost⟩ := h p hp
    exact ⟨hp', hhp', hp', rfl, hgu, fun q v hvq hv ↦ by
      subst v
      obtain ⟨r, hr, hy⟩ := hpost q hv
      exact ⟨r, hr, r, rfl, hy⟩⟩

/-- Direct forward/backward characterization of computable strong Weihrauch reducibility between
problems on Baire space equipped with `Representation.idBaire`. -/
theorem strongWeihrauchReducible_baire_iff {f g : Problem (ℕ → ℕ) (ℕ → ℕ)}
    (hfX : f.ρX = Representation.idBaire) (hfY : f.ρY = Representation.idBaire)
    (hgX : g.ρX = Representation.idBaire) (hgY : g.ρY = Representation.idBaire) :
    StrongWeihrauchReducible f g ↔
      ∃ Φ Ψ : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable Φ ∧ IsType2Computable Ψ ∧
        ∀ p ∈ f.dom, ∃ hp ∈ Φ p, hp ∈ g.dom ∧
          ∀ q ∈ g.toMultifunction hp, ∃ r ∈ Ψ q, r ∈ f.toMultifunction p := by
  rw [strongWeihrauchReducible_iff_pointwise]
  refine exists₂_congr fun Φ Ψ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [hfX, hfY, hgX, hgY, Representation.mem_idBaire_iff, Problem.dom_eq,
    Multifunction.mem_dom_iff]
  refine ⟨fun h p hp ↦ ?_, fun h p x hxp hp ↦ ?_⟩
  · obtain ⟨hp', hhp', u, hu_eq, hgu, hpost⟩ := h rfl hp
    subst u
    exact ⟨hp', hhp', hgu, fun q hq ↦ by
      obtain ⟨r, hr, y, hy_eq, hy⟩ := hpost rfl hq
      subst y
      exact ⟨r, hr, hy⟩⟩
  · subst x
    obtain ⟨hp', hhp', hgu, hpost⟩ := h p hp
    exact ⟨hp', hhp', hp', rfl, hgu, fun q v hvq hv ↦ by
      subst v
      obtain ⟨r, hr, hy⟩ := hpost q hv
      exact ⟨r, hr, r, rfl, hy⟩⟩

/-- Forward/backward characterization of computable Weihrauch reducibility between `ofBaireMulti`
problems. -/
theorem weihrauchReducible_ofBaireMulti_iff {M₁ M₂ : Multifunction (ℕ → ℕ) (ℕ → ℕ)} :
    WeihrauchReducible (ofBaireMulti M₁) (ofBaireMulti M₂) ↔
      ∃ Φ Ψ : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable Φ ∧ IsType2Computable Ψ ∧
        ∀ p ∈ M₁.dom, ∃ hp ∈ Φ p, hp ∈ M₂.dom ∧
          ∀ q ∈ M₂ hp, ∃ r ∈ Ψ (pairStream p q), r ∈ M₁ p :=
  weihrauchReducible_baire_iff rfl rfl rfl rfl

/-- Forward/backward characterization of computable strong Weihrauch reducibility between
`ofBaireMulti` problems. -/
theorem strongWeihrauchReducible_ofBaireMulti_iff {M₁ M₂ : Multifunction (ℕ → ℕ) (ℕ → ℕ)} :
    StrongWeihrauchReducible (ofBaireMulti M₁) (ofBaireMulti M₂) ↔
      ∃ Φ Ψ : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable Φ ∧ IsType2Computable Ψ ∧
        ∀ p ∈ M₁.dom, ∃ hp ∈ Φ p, hp ∈ M₂.dom ∧
          ∀ q ∈ M₂ hp, ∃ r ∈ Ψ q, r ∈ M₁ p :=
  strongWeihrauchReducible_baire_iff rfl rfl rfl rfl

end BaireReductions

section RestrictDomEmptyAndBot

/-- Restricting the domain of a problem strongly Weihrauch reduces to the original problem:
$f|_A \le_{\mathrm{sW}} f$. -/
theorem strongWeihrauchReducible_restrictDom {X Y : Type*} (f : Problem X Y) (A : Set X) :
    StrongWeihrauchReducible (restrictDom f A) f := by
  refine strongWeihrauchReducible_iff_pointwise.mpr
    ⟨PFun.id (ℕ → ℕ), PFun.id (ℕ → ℕ), IsType2Computable.id, IsType2Computable.id,
      fun p x hxp ⟨y₀, hy₀⟩ ↦ ?_⟩
  obtain ⟨hxA, hy₀f⟩ := mem_restrictDom_toMultifunction_iff.mp hy₀
  exact ⟨p, Part.mem_some p, x, hxp, ⟨y₀, hy₀f⟩,
    fun r y hyr hyf ↦ ⟨r, Part.mem_some r, y, hyr, ⟨hxA, hyf⟩⟩⟩

/-- Restricting the domain of a problem Weihrauch reduces to the original problem:
$f|_A \le_{\mathrm{W}} f$. -/
theorem weihrauchReducible_restrictDom {X Y : Type*} (f : Problem X Y) (A : Set X) :
    WeihrauchReducible (restrictDom f A) f :=
  (strongWeihrauchReducible_restrictDom f A).weihrauchReducible

/-- The empty Baire-space problem strongly Weihrauch reduces to every computational problem. -/
theorem strongWeihrauchReducible_emptyProblem {X Y : Type*} (f : Problem X Y) :
    StrongWeihrauchReducible emptyProblem f :=
  strongWeihrauchReducible_iff_pointwise.mpr
    ⟨PFun.id (ℕ → ℕ), PFun.id (ℕ → ℕ), IsType2Computable.id, IsType2Computable.id,
      fun _ x _ ⟨q, hq⟩ ↦ (notMem_emptyProblem_toMultifunction x q hq).elim⟩

/-- The empty Baire-space problem Weihrauch reduces to every computational problem. -/
theorem weihrauchReducible_emptyProblem {X Y : Type*} (f : Problem X Y) :
    WeihrauchReducible emptyProblem f :=
  (strongWeihrauchReducible_emptyProblem f).weihrauchReducible

/-- A computational problem strongly Weihrauch reduces to `emptyProblem` if and only if its
domain is empty. -/
theorem strongWeihrauchReducible_emptyProblem_iff {X Y : Type*} {f : Problem X Y} :
    StrongWeihrauchReducible f emptyProblem ↔ f.dom = ∅ := by
  refine ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_, fun hdom ↦ ?_⟩
  · obtain ⟨H, K, _, _, hpt⟩ := strongWeihrauchReducible_iff_pointwise.mp h
    obtain ⟨p, hxp⟩ := f.ρX.exists_mem x
    obtain ⟨_, _, u, _, ⟨q, hq⟩, _⟩ := hpt hxp hx
    exact notMem_emptyProblem_toMultifunction u q hq
  · refine strongWeihrauchReducible_iff_pointwise.mpr
      ⟨PFun.id (ℕ → ℕ), PFun.id (ℕ → ℕ), IsType2Computable.id, IsType2Computable.id,
        fun _ x _ hne ↦ ?_⟩
    have hx : x ∈ f.dom := hne; rw [hdom] at hx; exact hx.elim

/-- A computational problem Weihrauch reduces to `emptyProblem` if and only if its domain is
empty. -/
theorem weihrauchReducible_emptyProblem_iff {X Y : Type*} {f : Problem X Y} :
    WeihrauchReducible f emptyProblem ↔ f.dom = ∅ := by
  refine ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_,
    fun hdom ↦ (strongWeihrauchReducible_emptyProblem_iff.mpr hdom).weihrauchReducible⟩
  obtain ⟨H, K, _, _, hpt⟩ := weihrauchReducible_iff_pointwise.mp h
  obtain ⟨p, hxp⟩ := f.ρX.exists_mem x
  obtain ⟨_, _, u, _, ⟨q, hq⟩, _⟩ := hpt hxp hx
  exact notMem_emptyProblem_toMultifunction u q hq

/-- Bottom element of `WeihrauchDegree`, given by the degree of `emptyProblem`. -/
scoped instance instOrderBotWeihrauchDegree : OrderBot WeihrauchDegree where
  bot := emptyProblem.degree
  bot_le a := Quotient.inductionOn' a fun f ↦
    weihrauchReducible_toBaire_left.mpr (weihrauchReducible_emptyProblem f)

/-- The Weihrauch degree of `emptyProblem` is `⊥`. -/
@[simp, grind =] theorem emptyProblem_degree : emptyProblem.degree = (⊥ : WeihrauchDegree) := rfl

/-- A computational problem has bottom Weihrauch degree `⊥` if and only if its domain is empty. -/
@[grind =] theorem degree_eq_bot_iff {X Y : Type*} {f : Problem X Y} :
    f.degree = (⊥ : WeihrauchDegree) ↔ f.dom = ∅ := by
  rw [← emptyProblem_degree, Problem.degree_eq_degree_iff, weihrauchEquiv_iff,
    and_iff_left (weihrauchReducible_emptyProblem f), weihrauchReducible_emptyProblem_iff]

/-- Any computational problem admitting a computable stream in its realizer domain lies above
`Problem.idBaire` in the Weihrauch degrees. -/
theorem weihrauchReducible_idBaire_of_mem_realizerDom {X Y : Type*} {f : Problem X Y}
    {p : ℕ → ℕ} (hp : p ∈ f.realizerDom) (hc : Computable p) :
    WeihrauchReducible Problem.idBaire f := by
  obtain ⟨x₀, hx₀, hne₀⟩ := (Problem.mem_realizerDom_iff _).mp hp
  refine weihrauchReducible_iff_pointwise.mpr
    ⟨fun _ ↦ Part.some p, fun pr ↦ Part.some (fstStream pr),
      IsType2Computable.const hc, isType2Computable_fstStream, fun q u huq _ ↦ ?_⟩
  have huq' : u = q := by simpa using huq
  subst u
  exact ⟨p, Part.mem_some p, x₀, hx₀, hne₀, fun r _ _ _ ↦ ⟨q, by simp, q, by simp, by simp⟩⟩

/-- Any computational problem whose realizer domain is all of Baire space lies above
`Problem.idBaire` under computable Weihrauch reducibility. -/
theorem weihrauchReducible_idBaire_of_realizerDom_eq_univ {X Y : Type*} {f : Problem X Y}
    (h : f.realizerDom = Set.univ) : WeihrauchReducible Problem.idBaire f :=
  weihrauchReducible_idBaire_of_mem_realizerDom (p := fun _ ↦ 0) (by simp [h]) (Computable.const 0)

/-- If $f <_{\mathrm{W}} \mathrm{id}_{\mathbb{N}^\mathbb{N}}$, then no stream in `f.realizerDom`
is computable. -/
theorem not_computable_of_mem_realizerDom_of_weihrauchStrictLt_idBaire {X Y : Type*}
    {f : Problem X Y} (hf : WeihrauchStrictLt f Problem.idBaire)
    {p : ℕ → ℕ} (hp : p ∈ f.realizerDom) : ¬ Computable p :=
  fun hc ↦ hf.2 (weihrauchReducible_idBaire_of_mem_realizerDom hp hc)

end RestrictDomEmptyAndBot

section ParallelProduct

/-- Parallel product `Problem.prod` is monotone with respect to computable strong Weihrauch
reducibility. -/
theorem strongWeihrauchReducible_prod {X₁ Y₁ U₁ V₁ X₂ Y₂ U₂ V₂ : Type*}
    {f₁ : Problem X₁ Y₁} {g₁ : Problem U₁ V₁}
    {f₂ : Problem X₂ Y₂} {g₂ : Problem U₂ V₂}
    (h₁ : StrongWeihrauchReducible f₁ g₁) (h₂ : StrongWeihrauchReducible f₂ g₂) :
    StrongWeihrauchReducible (f₁.prod f₂) (g₁.prod g₂) := by
  obtain ⟨H₁, K₁, hcH₁, hcK₁, hpt₁⟩ := strongWeihrauchReducible_iff_pointwise.mp h₁
  obtain ⟨H₂, K₂, hcH₂, hcK₂, hpt₂⟩ := strongWeihrauchReducible_iff_pointwise.mp h₂
  let H : (ℕ → ℕ) →. (ℕ → ℕ) :=
    fun p ↦ ((Part.some (fstStream p)).bind H₁).bind fun hp₁ ↦
      ((Part.some (sndStream p)).bind H₂).map fun hp₂ ↦ pairStream hp₁ hp₂
  let K : (ℕ → ℕ) →. (ℕ → ℕ) :=
    fun r ↦ ((Part.some (fstStream r)).bind K₁).bind fun q₁ ↦
      ((Part.some (sndStream r)).bind K₂).map fun q₂ ↦ pairStream q₁ q₂
  refine strongWeihrauchReducible_iff_pointwise.mpr
    ⟨H, K, (hcH₁.comp isType2Computable_fstStream).pair (hcH₂.comp isType2Computable_sndStream),
      (hcK₁.comp isType2Computable_fstStream).pair (hcK₂.comp isType2Computable_sndStream),
      fun p x hxp ⟨y₀, hy₀⟩ ↦ ?_⟩
  obtain ⟨hx₁, hx₂⟩ := Representation.mem_prod_iff.mp hxp
  rw [← fstStream_eq_evenSubseq] at hx₁; rw [← sndStream_eq_oddSubseq] at hx₂
  obtain ⟨hp₁, hhp₁, u₁, hu₁, ⟨v₁₀, hv₁₀⟩, hK₁⟩ := hpt₁ hx₁ ⟨y₀.1, hy₀.1⟩
  obtain ⟨hp₂, hhp₂, u₂, hu₂, ⟨v₂₀, hv₂₀⟩, hK₂⟩ := hpt₂ hx₂ ⟨y₀.2, hy₀.2⟩
  refine ⟨pairStream hp₁ hp₂,
    Part.mem_bind_iff.mpr ⟨hp₁, Part.mem_bind_iff.mpr ⟨fstStream p, Part.mem_some _, hhp₁⟩,
      (Part.mem_map_iff _).mpr
        ⟨hp₂, Part.mem_bind_iff.mpr ⟨sndStream p, Part.mem_some _, hhp₂⟩, rfl⟩⟩,
    (u₁, u₂), by simp [hu₁, hu₂], ⟨(v₁₀, v₂₀), hv₁₀, hv₂₀⟩, fun r v hvr hvu ↦ ?_⟩
  obtain ⟨hv₁, hv₂⟩ := Representation.mem_prod_iff.mp hvr
  rw [← fstStream_eq_evenSubseq] at hv₁; rw [← sndStream_eq_oddSubseq] at hv₂
  obtain ⟨q₁, hq₁, y₁, hy₁q, hy₁x⟩ := hK₁ hv₁ hvu.1
  obtain ⟨q₂, hq₂, y₂, hy₂q, hy₂x⟩ := hK₂ hv₂ hvu.2
  exact ⟨pairStream q₁ q₂,
    Part.mem_bind_iff.mpr ⟨q₁, Part.mem_bind_iff.mpr ⟨fstStream r, Part.mem_some _, hq₁⟩,
      (Part.mem_map_iff _).mpr
        ⟨q₂, Part.mem_bind_iff.mpr ⟨sndStream r, Part.mem_some _, hq₂⟩, rfl⟩⟩,
    (y₁, y₂), by simp [hy₁q, hy₂q], hy₁x, hy₂x⟩

/-- Parallel product `Problem.prod` is monotone with respect to computable Weihrauch
reducibility. -/
theorem weihrauchReducible_prod {X₁ Y₁ U₁ V₁ X₂ Y₂ U₂ V₂ : Type*}
    {f₁ : Problem X₁ Y₁} {g₁ : Problem U₁ V₁}
    {f₂ : Problem X₂ Y₂} {g₂ : Problem U₂ V₂}
    (h₁ : WeihrauchReducible f₁ g₁) (h₂ : WeihrauchReducible f₂ g₂) :
    WeihrauchReducible (f₁.prod f₂) (g₁.prod g₂) := by
  obtain ⟨H₁, K₁, hcH₁, hcK₁, hpt₁⟩ := weihrauchReducible_iff_pointwise.mp h₁
  obtain ⟨H₂, K₂, hcH₂, hcK₂, hpt₂⟩ := weihrauchReducible_iff_pointwise.mp h₂
  let H : (ℕ → ℕ) →. (ℕ → ℕ) :=
    fun p ↦ ((Part.some (fstStream p)).bind H₁).bind fun hp₁ ↦
      ((Part.some (sndStream p)).bind H₂).map fun hp₂ ↦ pairStream hp₁ hp₂
  let π₁ : (ℕ → ℕ) →. (ℕ → ℕ) :=
    fun pr ↦ ((Part.some (fstStream pr)).bind fun p ↦ Part.some (fstStream p)).bind fun p₁ ↦
      ((Part.some (sndStream pr)).bind fun r ↦ Part.some (fstStream r)).map fun r₁ ↦
        pairStream p₁ r₁
  let π₂ : (ℕ → ℕ) →. (ℕ → ℕ) :=
    fun pr ↦ ((Part.some (fstStream pr)).bind fun p ↦ Part.some (sndStream p)).bind fun p₂ ↦
      ((Part.some (sndStream pr)).bind fun r ↦ Part.some (sndStream r)).map fun r₂ ↦
        pairStream p₂ r₂
  have hcπ₁ : IsType2Computable π₁ :=
    (isType2Computable_fstStream.comp isType2Computable_fstStream).pair
      (isType2Computable_fstStream.comp isType2Computable_sndStream)
  have hcπ₂ : IsType2Computable π₂ :=
    (isType2Computable_sndStream.comp isType2Computable_fstStream).pair
      (isType2Computable_sndStream.comp isType2Computable_sndStream)
  let K : (ℕ → ℕ) →. (ℕ → ℕ) :=
    fun pr ↦ ((π₁ pr).bind K₁).bind fun q₁ ↦
      ((π₂ pr).bind K₂).map fun q₂ ↦ pairStream q₁ q₂
  refine weihrauchReducible_iff_pointwise.mpr
    ⟨H, K, (hcH₁.comp isType2Computable_fstStream).pair (hcH₂.comp isType2Computable_sndStream),
      (hcK₁.comp hcπ₁).pair (hcK₂.comp hcπ₂), fun p x hxp ⟨y₀, hy₀⟩ ↦ ?_⟩
  obtain ⟨hx₁, hx₂⟩ := Representation.mem_prod_iff.mp hxp
  rw [← fstStream_eq_evenSubseq] at hx₁; rw [← sndStream_eq_oddSubseq] at hx₂
  obtain ⟨hp₁, hhp₁, u₁, hu₁, ⟨v₁₀, hv₁₀⟩, hK₁⟩ := hpt₁ hx₁ ⟨y₀.1, hy₀.1⟩
  obtain ⟨hp₂, hhp₂, u₂, hu₂, ⟨v₂₀, hv₂₀⟩, hK₂⟩ := hpt₂ hx₂ ⟨y₀.2, hy₀.2⟩
  refine ⟨pairStream hp₁ hp₂,
    Part.mem_bind_iff.mpr ⟨hp₁, Part.mem_bind_iff.mpr ⟨fstStream p, Part.mem_some _, hhp₁⟩,
      (Part.mem_map_iff _).mpr
        ⟨hp₂, Part.mem_bind_iff.mpr ⟨sndStream p, Part.mem_some _, hhp₂⟩, rfl⟩⟩,
    (u₁, u₂), by simp [hu₁, hu₂], ⟨(v₁₀, v₂₀), hv₁₀, hv₂₀⟩, fun r v hvr hvu ↦ ?_⟩
  obtain ⟨hv₁, hv₂⟩ := Representation.mem_prod_iff.mp hvr
  rw [← fstStream_eq_evenSubseq] at hv₁; rw [← sndStream_eq_oddSubseq] at hv₂
  obtain ⟨q₁, hq₁, y₁, hy₁q, hy₁x⟩ := hK₁ hv₁ hvu.1
  obtain ⟨q₂, hq₂, y₂, hy₂q, hy₂x⟩ := hK₂ hv₂ hvu.2
  have hm₁ : pairStream (fstStream p) (fstStream r) ∈ π₁ (pairStream p r) :=
    Part.mem_bind_iff.mpr ⟨fstStream p, Part.mem_bind_iff.mpr ⟨p, by simp, Part.mem_some _⟩,
      (Part.mem_map_iff _).mpr
        ⟨fstStream r, Part.mem_bind_iff.mpr ⟨r, by simp, Part.mem_some _⟩, rfl⟩⟩
  have hm₂ : pairStream (sndStream p) (sndStream r) ∈ π₂ (pairStream p r) :=
    Part.mem_bind_iff.mpr ⟨sndStream p, Part.mem_bind_iff.mpr ⟨p, by simp, Part.mem_some _⟩,
      (Part.mem_map_iff _).mpr
        ⟨sndStream r, Part.mem_bind_iff.mpr ⟨r, by simp, Part.mem_some _⟩, rfl⟩⟩
  exact ⟨pairStream q₁ q₂,
    Part.mem_bind_iff.mpr ⟨q₁, Part.mem_bind_iff.mpr ⟨_, hm₁, hq₁⟩,
      (Part.mem_map_iff _).mpr ⟨q₂, Part.mem_bind_iff.mpr ⟨_, hm₂, hq₂⟩, rfl⟩⟩,
    (y₁, y₂), by simp [hy₁q, hy₂q], hy₁x, hy₂x⟩

/-- Parallel product `Problem.prod` preserves computable strong Weihrauch equivalence. -/
theorem strongWeihrauchEquiv_prod {X₁ Y₁ U₁ V₁ X₂ Y₂ U₂ V₂ : Type*}
    {f₁ : Problem X₁ Y₁} {g₁ : Problem U₁ V₁}
    {f₂ : Problem X₂ Y₂} {g₂ : Problem U₂ V₂}
    (h₁ : StrongWeihrauchEquiv f₁ g₁) (h₂ : StrongWeihrauchEquiv f₂ g₂) :
    StrongWeihrauchEquiv (f₁.prod f₂) (g₁.prod g₂) :=
  ⟨strongWeihrauchReducible_prod h₁.1 h₂.1, strongWeihrauchReducible_prod h₁.2 h₂.2⟩

/-- Parallel product `Problem.prod` preserves computable Weihrauch equivalence. -/
theorem weihrauchEquiv_prod {X₁ Y₁ U₁ V₁ X₂ Y₂ U₂ V₂ : Type*}
    {f₁ : Problem X₁ Y₁} {g₁ : Problem U₁ V₁}
    {f₂ : Problem X₂ Y₂} {g₂ : Problem U₂ V₂}
    (h₁ : WeihrauchEquiv f₁ g₁) (h₂ : WeihrauchEquiv f₂ g₂) :
    WeihrauchEquiv (f₁.prod f₂) (g₁.prod g₂) :=
  ⟨weihrauchReducible_prod h₁.1 h₂.1, weihrauchReducible_prod h₁.2 h₂.2⟩

/-- Baire reflection commutes with parallel products up to strong Weihrauch equivalence:
$(f \times g)^r \equiv_{\mathrm{sW}} f^r \times g^r$. -/
theorem strongWeihrauchEquiv_prod_toBaire {X Y U V : Type*}
    (f : Problem X Y) (g : Problem U V) :
    StrongWeihrauchEquiv (f.prod g).toBaire (f.toBaire.prod g.toBaire) :=
  ⟨(strongWeihrauchEquiv_toBaire (f.prod g)).2.trans
      (strongWeihrauchReducible_prod (strongWeihrauchEquiv_toBaire f).1
        (strongWeihrauchEquiv_toBaire g).1),
    (strongWeihrauchReducible_prod (strongWeihrauchEquiv_toBaire f).2
        (strongWeihrauchEquiv_toBaire g).2).trans
      (strongWeihrauchEquiv_toBaire (f.prod g)).1⟩

/-- Baire reflection commutes with parallel products up to Weihrauch equivalence:
$(f \times g)^r \equiv_{\mathrm{W}} f^r \times g^r$. -/
theorem weihrauchEquiv_prod_toBaire {X Y U V : Type*}
    (f : Problem X Y) (g : Problem U V) :
    WeihrauchEquiv (f.prod g).toBaire (f.toBaire.prod g.toBaire) :=
  (strongWeihrauchEquiv_prod_toBaire f g).weihrauchEquiv

end ParallelProduct

end Papers.arxiv_2402_13163
