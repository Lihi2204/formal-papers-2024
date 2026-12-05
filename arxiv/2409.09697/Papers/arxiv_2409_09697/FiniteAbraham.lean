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
public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.PFilter
public import Mathlib.SetTheory.Cardinal.Cofinality.Club

import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Sort

/-!
# Adding a Club in $\omega_1$ by Finite Conditions

This module formalizes Section 2 (`\section{Adding a club in $\omega_1$ by finite conditions}`)
of Mohammad Golshani and Rouholah Hoseini Naveh, *"Adding Abraham clubs and
$\alpha$-properness"* (`arXiv:2409.09697v1`), over `ZFSet.{u}` under standard Lean axioms:

1. **Finite-condition Abraham forcing (`FiniteAbrahamCond`, `finiteAbrahamPoset`,
   `finiteAbrahamLe`)**: Definition 2.1, encoding conditions
   $p = \langle \mathcal{M}_p, f_p \rangle$ with finite $\in$-increasing sequences of countable
   elementary submodels of $H(\omega_1)$ and finite constraint assignments (handling $n_p = 0$
   directly without index underflow), ZFC encoding inside $H(\omega_1)$
   (`finiteAbrahamPoset ⊆ H_ (ℵ_ 1)` while `finiteAbrahamPoset ∉ H_ (ℵ_ 1)`),
   `ZFSet.IsZFPreorder`, and `finiteAbrahamOrderIso`.
2. **Ordinal-height extension (`exists_le_ordHeight_gt`)**: Claim 2.3,
   extending any $p$ above any $\gamma < \omega_1$.
3. **Generic club in $\omega_1$ (`bvClubName_unbounded`,
   `forces_mem_clubName_of_forces_limitPoint`, `bvClubName_isClub_eq_top`,
   `isClub_genericClubSet`)**: Lemma 2.2, proved both in `Forcing.RegularOpenAlgebra` via
   `ZFSet.bvOrdSetName` (using interval exclusion via `insertConstraint`) and for generic filters
   meeting the dense open sets $D_\gamma, E_\gamma$.
4. **Strong properness and properness (`restrict_toZFSet_mem_inter`,
   `exists_common_extension_of_le_restrict`, `isZFStrongProper_finiteAbraham`,
   `isZFProper_finiteAbraham`)**: Lemma 2.4 with Claims 2.5 and 2.6.
5. **Failure of $\omega$-properness (`not_isZFAlphaProper_omega0`)**: Lemma 2.7.

## Source correspondence

* `main.tex`, Section 2, lines 138–203.

## Formalization notes

* **Ambient tower universe (`main.tex:197`)**: Lemma 2.7 assumes an $\omega$-tower of elements of
  $\mathcal{S}$ with $\dot{C}, \mathbb{P} \in N_0$. Since $M \subseteq H(\omega_1)$ for every
  $M \in \mathcal{S}$ while `finiteAbrahamPoset ∉ H_ (ℵ_ 1)`, `not_isZFAlphaProper_omega0` uses
  an `IsAlphaTower` over $H(\lambda)$ ($\lambda > \aleph_1$). See
  `Papers/arxiv_2409_09697/README.md`.
-/

public section

universe u

open scoped Cardinal Ordinal

namespace Papers.arxiv_2409_09697

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal
open scoped ZFSet

/-! ### ZFC Finite-Set Encoding and Elementary Submodel Helpers -/

section Helpers

/-- Encode a finite set `s : Finset ZFSet.{u}` as a `ZFSet.{u}` with the same elements. -/
noncomputable def finsetToZFSet (s : Finset ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun x : s ↦ x.1

/-- Definitional unfolding of `finsetToZFSet`. -/
theorem finsetToZFSet_def (s : Finset ZFSet.{u}) :
    finsetToZFSet s = ZFSet.range fun x : s ↦ x.1 := by rfl

@[simp, grind =]
theorem mem_finsetToZFSet_iff {s : Finset ZFSet.{u}} {z : ZFSet.{u}} :
    z ∈ finsetToZFSet s ↔ z ∈ s := by
  simp only [finsetToZFSet, ZFSet.mem_range]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩

@[simp]
theorem finsetToZFSet_empty : finsetToZFSet (∅ : Finset ZFSet.{u}) = ∅ := by ext z; simp

private lemma finsetToZFSet_injective {s₁ s₂ : Finset ZFSet.{u}}
    (h : finsetToZFSet s₁ = finsetToZFSet s₂) : s₁ = s₂ := by
  ext z; simpa using ZFSet.ext_iff.mp h z

private lemma finsetToZFSet_mem_hereditarilyLt {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    {s : Finset ZFSet.{u}} (hs : ∀ x ∈ s, x ∈ ZFSet.hereditarilyLt κ) :
    finsetToZFSet s ∈ ZFSet.hereditarilyLt κ := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [finsetToZFSet_empty]; exact ZFSet.empty_mem_hereditarilyLt hκ
  | @insert a t _ ih =>
    have hins : finsetToZFSet (insert a t) = insert a (finsetToZFSet t) := by
      ext z; simp [ZFSet.mem_insert_iff]
    rw [hins]
    exact ZFSet.insert_mem_hereditarilyLt hκ (hs a (Finset.mem_insert_self a t))
      (ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx))

/-- Encode a list `l : List ZFSet.{u}` as a `ZFSet.{u}` with the same elements. -/
noncomputable def listToZFSet (l : List ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun i : Fin l.length ↦ l[i.1]

/-- Definitional unfolding of `listToZFSet`. -/
theorem listToZFSet_def (l : List ZFSet.{u}) :
    listToZFSet l = ZFSet.range fun i : Fin l.length ↦ l[i.1] := by rfl

@[simp, grind =]
theorem mem_listToZFSet_iff {l : List ZFSet.{u}} {z : ZFSet.{u}} :
    z ∈ listToZFSet l ↔ z ∈ l := by
  simp only [listToZFSet, ZFSet.mem_range, List.mem_iff_getElem]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, hi⟩, fun ⟨i, hi, hz⟩ ↦ ⟨⟨i, hi⟩, hz⟩⟩

@[simp]
theorem listToZFSet_nil : listToZFSet ([] : List ZFSet.{u}) = ∅ := by ext z; simp

private abbrev vTerm {n : ℕ} (k : Fin n) : Language.setTheory.Term (Empty ⊕ Fin n) :=
  Term.var (Sum.inr k)

private def fMemB {n : ℕ} (i j : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  setTheory.memSymb.boundedFormula₂ (vTerm i) (vTerm j)

private def fEqB {n : ℕ} (i j : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  (vTerm i).bdEqual (vTerm j)

private lemma realize_fMemB {κ : Cardinal.{u}}
    (v : Empty → ↥((ZFSet.hereditarilyLt κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((ZFSet.hereditarilyLt κ).toSubstructure)) (i j : Fin n) :
    (fMemB i j).Realize v xs ↔ (xs i).1 ∈ (xs j).1 := by
  simp only [fMemB, BoundedFormula.realize_rel₂, vTerm]; rfl

private lemma realize_fEqB {κ : Cardinal.{u}}
    (v : Empty → ↥((ZFSet.hereditarilyLt κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((ZFSet.hereditarilyLt κ).toSubstructure)) (i j : Fin n) :
    (fEqB i j).Realize v xs ↔ (xs i).1 = (xs j).1 := by
  simp only [fEqB, vTerm, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr,
    Subtype.ext_iff]

private def fIsInsert {n : ℕ} (i j k : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  ∀' ((fMemB (Fin.last n) k.castSucc) ⇔
    (fEqB (Fin.last n) i.castSucc ⊔ fMemB (Fin.last n) j.castSucc))

private lemma realize_fIsInsert {κ : Cardinal.{u}}
    (v : Empty → ↥((ZFSet.hereditarilyLt κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((ZFSet.hereditarilyLt κ).toSubstructure)) (i j k : Fin n) :
    (fIsInsert i j k).Realize v xs ↔ (xs k).1 = insert (xs i).1 (xs j).1 := by
  have htr := (ZFSet.isTransitive_hereditarilyLt κ).isTransitiveClass
  simp only [fIsInsert, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, realize_fMemB, realize_fEqB, Fin.snoc_last, Fin.snoc_castSucc]
  refine ⟨fun h ↦ ?_, fun hk w ↦ by rw [hk, ZFSet.mem_insert_iff]⟩
  ext z; rw [ZFSet.mem_insert_iff]
  refine ⟨fun hz ↦ (h ⟨z, ZFSet.mem_toSubstructure_iff.mpr
      (htr.mem_of_mem (ZFSet.mem_toSubstructure_iff.mp (xs k).2) hz)⟩).1 hz, ?_⟩
  rintro (rfl | hz)
  · exact (h (xs i)).2 (Or.inl rfl)
  · exact (h ⟨z, ZFSet.mem_toSubstructure_iff.mpr
      (htr.mem_of_mem (ZFSet.mem_toSubstructure_iff.mp (xs j).2) hz)⟩).2 (Or.inr hz)

private def fIsUpairB {n : ℕ} (i j k : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  ∀' ((fMemB (Fin.last n) k.castSucc) ⇔
    (fEqB (Fin.last n) i.castSucc ⊔ fEqB (Fin.last n) j.castSucc))

private lemma realize_fIsUpairB {κ : Cardinal.{u}}
    (v : Empty → ↥((ZFSet.hereditarilyLt κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((ZFSet.hereditarilyLt κ).toSubstructure)) (i j k : Fin n) :
    (fIsUpairB i j k).Realize v xs ↔ (xs k).1 = {(xs i).1, (xs j).1} := by
  have _ := (ZFSet.isTransitive_hereditarilyLt κ).isTransitiveClass
  simp only [fIsUpairB, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, realize_fMemB, realize_fEqB, Fin.snoc_last, Fin.snoc_castSucc]
  rw [← ZFSet.IsTransitiveClass.forall_mem_iff_eq_or_eq_iff_eq_pair
    (M := (ZFSet.hereditarilyLt κ : Set ZFSet.{u}))
    (ZFSet.mem_toSubstructure_iff.mp (xs i).2) (ZFSet.mem_toSubstructure_iff.mp (xs j).2)
    (ZFSet.mem_toSubstructure_iff.mp (xs k).2)]
  exact ⟨fun h w hw ↦ h ⟨w, ZFSet.mem_toSubstructure_iff.mpr hw⟩,
    fun h w ↦ h w.1 (ZFSet.mem_toSubstructure_iff.mp w.2)⟩

private def fIsPairB {n : ℕ} (i j k : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  ∃' ∃' ((fIsUpairB i.castSucc.castSucc i.castSucc.castSucc (Fin.last n).castSucc) ⊓
    (fIsUpairB i.castSucc.castSucc j.castSucc.castSucc (Fin.last (n + 1))) ⊓
    (fIsUpairB (Fin.last n).castSucc (Fin.last (n + 1)) k.castSucc.castSucc))

private lemma realize_fIsPairB {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (v : Empty → ↥((ZFSet.hereditarilyLt κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((ZFSet.hereditarilyLt κ).toSubstructure)) (i j k : Fin n) :
    (fIsPairB i j k).Realize v xs ↔ (xs k).1 = ZFSet.pair (xs i).1 (xs j).1 := by
  simp only [fIsPairB, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_fIsUpairB,
    Fin.snoc_castSucc, Fin.snoc_last]
  refine ⟨fun ⟨a, b, ⟨ha, hb⟩, hk⟩ ↦ by rw [hk, ha, hb, ZFSet.pair_eq_singleton]; rfl,
    fun hk ↦ ?_⟩
  have hi := ZFSet.mem_toSubstructure_iff.mp (xs i).2
  have hj := ZFSet.mem_toSubstructure_iff.mp (xs j).2
  refine ⟨⟨{(xs i).1},
      ZFSet.mem_toSubstructure_iff.mpr (ZFSet.singleton_mem_hereditarilyLt hκ hi)⟩,
    ⟨{(xs i).1, (xs j).1},
      ZFSet.mem_toSubstructure_iff.mpr (ZFSet.upair_mem_hereditarilyLt hκ hi hj)⟩,
    ⟨by simp [ZFSet.pair_eq_singleton], rfl⟩, by simp [hk, ZFSet.pair]⟩

private lemma finsetToZFSet_mem_elemSubmodel {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    {N : ZFSet.{u}} (hN : ZFSet.IsElemSubmodelIn κ N) {s : Finset ZFSet.{u}}
    (hs : ∀ x ∈ s, x ∈ N) : finsetToZFSet s ∈ N := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [finsetToZFSet_empty]; exact hN.empty_mem (Cardinal.aleph0_pos.trans_le hκ)
  | @insert a t _ ih =>
    have hins : finsetToZFSet (insert a t) = insert a (finsetToZFSet t) := by
      ext z; simp [ZFSet.mem_insert_iff]
    rw [hins]
    have ha := hs a (Finset.mem_insert_self a t)
    have hb := ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)
    refine hN.mem_of_unique_formula (fIsInsert 0 1 2) ![a, finsetToZFSet t]
      (Fin.cases ha (Fin.cases hb fun i ↦ i.elim0))
      (ZFSet.insert_mem_hereditarilyLt hκ (hN.1 ha) (hN.1 hb))
      (by rw [realize_fIsInsert]; simp [Fin.snoc])
      (fun z hz ↦ Subtype.ext (by rwa [realize_fIsInsert] at hz))

private lemma zf_mem_irrefl (x : ZFSet.{u}) : x ∉ x := (WellFounded.irrefl ZFSet.mem_wf).irrefl x

private lemma zf_mem_asymm {x y : ZFSet.{u}} (hxy : x ∈ y) : y ∉ x :=
  (WellFounded.asymm ZFSet.mem_wf).asymm x y hxy

private lemma nodup_of_pairwise_mem {l : List ZFSet.{u}} (hl : l.Pairwise (· ∈ ·)) : l.Nodup :=
  hl.imp fun {a b} hab (h_eq : a = b) ↦ zf_mem_irrefl a (by rwa [← h_eq] at hab)

private lemma eq_of_pairwise_mem_of_iff {l₁ l₂ : List ZFSet.{u}}
    (h₁ : l₁.Pairwise (· ∈ ·)) (h₂ : l₂.Pairwise (· ∈ ·)) (hext : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁ = l₂ :=
  ((List.perm_ext_iff_of_nodup (nodup_of_pairwise_mem h₁) (nodup_of_pairwise_mem h₂)).mpr
    hext).eq_of_pairwise (fun {_ _} _ _ hab hba ↦ False.elim (zf_mem_asymm hab hba)) h₁ h₂

private lemma of_pair_mem_of_isTransitive {M a b : ZFSet.{u}} (htr : M.IsTransitive)
    (hp : ZFSet.pair a b ∈ M) : a ∈ M ∧ b ∈ M := by
  rw [ZFSet.pair] at hp
  exact ⟨htr.mem_trans (ZFSet.mem_singleton.mpr rfl)
      (htr.mem_trans (ZFSet.mem_insert_iff.mpr (.inl rfl)) hp),
    htr.mem_trans (ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl)))
      (htr.mem_trans (ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl))) hp)⟩

private lemma trichotomy_of_pairwise_mem {l : List ZFSet.{u}} (hl : l.Pairwise (· ∈ ·))
    {a b : ZFSet.{u}} (ha : a ∈ l) (hb : b ∈ l) : a ∈ b ∨ a = b ∨ b ∈ a := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact Or.inl (List.pairwise_iff_getElem.mp hl i j hi hj hij)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (List.pairwise_iff_getElem.mp hl j i hj hi hji))

end Helpers

/-! ### 1. Finite-Condition Abraham Forcing and ZFC Encoding -/

section PosetDef

/-- A condition $p = \langle \mathcal{M}_p, f_p \rangle$ in the finite-condition Abraham forcing
for adding a club in $\omega_1$: `models` is a finite $\in$-increasing sequence of countable
elementary submodels of $H(\omega_1)$, and `f` assigns to each $M^p_i$ a finite subset of
$M^p_{i+1}$ when $i + 1 < n_p$ and a finite subset of $H(\omega_1)$ when $i = n_p - 1$ (normalized
to $\emptyset$ outside `models`). -/
@[ext]
structure FiniteAbrahamCond : Type (u + 1) where
  /-- The finite $\in$-increasing sequence $\langle M^p_0, \dots, M^p_{n_p - 1} \rangle$ of
  countable elementary submodels of $H(\omega_1)$. -/
  models : List ZFSet.{u}
  /-- The finite-subset assignment $f_p$ on `models` (normalized to `∅` outside `models`). -/
  f : ZFSet.{u} → Finset ZFSet.{u}
  /-- Every model in `models` belongs to $\mathcal{S}$ (`ZFSet.countableElemSubmodels`). -/
  models_mem : ∀ M ∈ models, M ∈ ZFSet.countableElemSubmodels
  /-- The sequence `models` is strictly $\in$-increasing. -/
  models_chain : models.Pairwise (· ∈ ·)
  /-- Outside `models`, `f` takes the canonical value `∅`. -/
  f_default : ∀ M, M ∉ models → f M = ∅
  /-- For every $M \in \mathcal{M}_p$, $f_p(M)$ is a finite subset of $H(\omega_1)$. -/
  f_subset_hereditarily : ∀ M ∈ models, ∀ x ∈ f M, x ∈ ZFSet.hereditarilyLt (Cardinal.aleph 1)
  /-- For every $i$ with $i + 1 < n_p$, $f_p(M^p_i)$ is a subset of $M^p_{i+1}$. -/
  f_step : ∀ (i : ℕ) (hi : i + 1 < models.length),
    ∀ x ∈ f (models[i]'(Nat.lt_of_succ_lt hi)), x ∈ models[i + 1]'hi

theorem FiniteAbrahamCond.models_nodup (p : FiniteAbrahamCond.{u}) : p.models.Nodup :=
  nodup_of_pairwise_mem p.models_chain

theorem FiniteAbrahamCond.models_mem_of_lt (p : FiniteAbrahamCond.{u}) {i j : ℕ}
    (hij : i < j) (hj : j < p.models.length) :
    p.models[i]'(hij.trans hj) ∈ p.models[j]'hj :=
  List.pairwise_iff_getElem.mp p.models_chain i j (hij.trans hj) hj hij

theorem FiniteAbrahamCond.ordHeight_lt_of_lt (p : FiniteAbrahamCond.{u}) {i j : ℕ}
    (hij : i < j) (hj : j < p.models.length) :
    ZFSet.ordHeight (p.models[i]'(hij.trans hj)) < ZFSet.ordHeight (p.models[j]'hj) :=
  ZFSet.ordHeight_lt_of_mem_countableElemSubmodels (p.models_mem _ (List.getElem_mem _))
    (p.models_mem _ (List.getElem_mem hj)) (p.models_mem_of_lt hij hj)

/-- If $M, Q \in \mathcal{M}_p$ satisfy $M \in Q$, then $f_p(M) \subseteq Q$. -/
theorem FiniteAbrahamCond.f_mem_of_mem (p : FiniteAbrahamCond.{u}) {M Q : ZFSet.{u}}
    (hM : M ∈ p.models) (hQ : Q ∈ p.models) (hMQ : M ∈ Q) {x : ZFSet.{u}} (hx : x ∈ p.f M) :
    x ∈ Q := by
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hM
  obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hQ
  have hab : a < b := lt_of_not_ge fun hba ↦ by
    rcases eq_or_lt_of_le hba with rfl | hlt
    · exact zf_mem_irrefl _ hMQ
    · exact zf_mem_asymm hMQ (p.models_mem_of_lt hlt ha)
  have ha1 : a + 1 < p.models.length := by omega
  have hx1 : x ∈ p.models[a + 1]'ha1 := p.f_step a ha1 x hx
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hab) with heq | hlt
  · subst heq; exact hx1
  · exact (ZFSet.isTransitive_of_mem_countableElemSubmodels
      (p.models_mem _ (List.getElem_mem hb))).mem_trans hx1 (p.models_mem_of_lt hlt hb)

private lemma f_step_of_forall_mem {l : List ZFSet.{u}} (f : ZFSet.{u} → Finset ZFSet.{u})
    (hl : l.Pairwise (· ∈ ·)) (h : ∀ M ∈ l, ∀ Q ∈ l, M ∈ Q → ∀ x ∈ f M, x ∈ Q)
    (i : ℕ) (hi : i + 1 < l.length) :
    ∀ x ∈ f (l[i]'(Nat.lt_of_succ_lt hi)), x ∈ l[i + 1]'hi :=
  h _ (List.getElem_mem _) _ (List.getElem_mem hi)
    (List.pairwise_iff_getElem.mp hl i (i + 1) (Nat.lt_of_succ_lt hi) hi (Nat.lt_succ_self i))

/-- Equivalence between `Pairwise (· ∈ ·)` and `IsChain (· ∈ ·)` on submodels in $\mathcal{S}$. -/
theorem pairwise_mem_iff_isChain_of_countableElemSubmodels {l : List ZFSet.{u}}
    (hl : ∀ M ∈ l, M ∈ ZFSet.countableElemSubmodels) :
    l.Pairwise (· ∈ ·) ↔ l.IsChain (· ∈ ·) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b u =>
      have ht : ∀ M ∈ b :: u, M ∈ ZFSet.countableElemSubmodels :=
        fun M hM ↦ hl M (List.mem_cons_of_mem a hM)
      rw [List.pairwise_cons, List.isChain_cons_cons, ih ht]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 b List.mem_cons_self, h2⟩, fun ⟨hab, hchain⟩ ↦ ⟨?_, hchain⟩⟩
      have hpair := (ih ht).mpr hchain
      rintro c hc
      rcases List.mem_cons.mp hc with rfl | hcu
      · exact hab
      · exact (ZFSet.isTransitive_of_mem_countableElemSubmodels
          (hl c (List.mem_cons_of_mem a (List.mem_cons_of_mem b hcu)))).mem_trans
          hab ((List.pairwise_cons.mp hpair).1 c hcu)

/-- The empty condition ($n_p = 0$) with $\mathcal{M}_p = \emptyset$ and $f_p = \emptyset$. -/
def FiniteAbrahamCond.empty : FiniteAbrahamCond.{u} where
  models := []
  f := fun _ ↦ ∅
  models_mem := fun _ h ↦ False.elim (List.not_mem_nil h)
  models_chain := List.Pairwise.nil
  f_default := fun _ _ ↦ rfl
  f_subset_hereditarily := fun _ h ↦ False.elim (List.not_mem_nil h)
  f_step := fun _ hi ↦ False.elim (Nat.not_lt_zero _ hi)

@[simp, grind =]
theorem FiniteAbrahamCond.empty_models :
    (FiniteAbrahamCond.empty : FiniteAbrahamCond.{u}).models = [] := by rfl

@[simp, grind =]
theorem FiniteAbrahamCond.empty_f (M : ZFSet.{u}) :
    (FiniteAbrahamCond.empty : FiniteAbrahamCond.{u}).f M = ∅ := by rfl

instance instNonemptyFiniteAbrahamCond : Nonempty FiniteAbrahamCond.{u} :=
  ⟨FiniteAbrahamCond.empty⟩

/-- Partial order on `FiniteAbrahamCond`, where `q ≤ p` means `q` extends `p`. -/
instance instPartialOrderFiniteAbrahamCond : PartialOrder FiniteAbrahamCond.{u} where
  le q p := (∀ M ∈ p.models, M ∈ q.models) ∧ ∀ M ∈ p.models, p.f M ⊆ q.f M
  le_refl p := ⟨fun _ h ↦ h, fun _ _ ↦ Finset.Subset.refl _⟩
  le_trans r q p hrq hqp := ⟨fun M hM ↦ hrq.1 M (hqp.1 M hM),
    fun M hM ↦ (hqp.2 M hM).trans (hrq.2 M (hqp.1 M hM))⟩
  le_antisymm q p hqp hpq := by
    have hmod :=
      eq_of_pairwise_mem_of_iff q.models_chain p.models_chain fun M ↦ ⟨hpq.1 M, hqp.1 M⟩
    refine FiniteAbrahamCond.ext hmod (funext fun M ↦ ?_)
    by_cases hM : M ∈ p.models
    · exact Finset.Subset.antisymm (hpq.2 M (hmod ▸ hM)) (hqp.2 M hM)
    · rw [p.f_default M hM, q.f_default M (hmod ▸ hM)]

@[simp, grind =]
theorem FiniteAbrahamCond.le_iff {q p : FiniteAbrahamCond.{u}} :
    q ≤ p ↔ (∀ M ∈ p.models, M ∈ q.models) ∧ ∀ M ∈ p.models, p.f M ⊆ q.f M := by rfl

theorem FiniteAbrahamCond.le_empty (p : FiniteAbrahamCond.{u}) : p ≤ FiniteAbrahamCond.empty :=
  ⟨fun _ h ↦ False.elim (List.not_mem_nil h), fun _ h ↦ False.elim (List.not_mem_nil h)⟩

/-- ZFC set encoding of a condition $p = \langle \mathcal{M}_p, f_p \rangle$ as a Kuratowski pair
of its finite model set and finite constraint graph. -/
noncomputable def FiniteAbrahamCond.toZFSet (p : FiniteAbrahamCond.{u}) : ZFSet.{u} :=
  ZFSet.pair (listToZFSet p.models)
    (listToZFSet (p.models.map fun M ↦ ZFSet.pair M (finsetToZFSet (p.f M))))

theorem FiniteAbrahamCond.toZFSet_def (p : FiniteAbrahamCond.{u}) :
    p.toZFSet = ZFSet.pair (listToZFSet p.models)
      (listToZFSet (p.models.map fun M ↦ ZFSet.pair M (finsetToZFSet (p.f M)))) := by rfl

@[simp]
theorem FiniteAbrahamCond.empty_toZFSet :
    (FiniteAbrahamCond.empty : FiniteAbrahamCond.{u}).toZFSet = ZFSet.pair ∅ ∅ := by
  simp [FiniteAbrahamCond.toZFSet_def]

theorem FiniteAbrahamCond.toZFSet_injective :
    Function.Injective (FiniteAbrahamCond.toZFSet.{u}) := by
  intro p₁ p₂ h
  obtain ⟨hm, hf⟩ := ZFSet.pair_injective h
  have hmod : p₁.models = p₂.models :=
    eq_of_pairwise_mem_of_iff p₁.models_chain p₂.models_chain fun M ↦ by
      simpa using ZFSet.ext_iff.mp hm M
  refine FiniteAbrahamCond.ext hmod (funext fun M ↦ ?_)
  by_cases hM : M ∈ p₁.models
  · have hmem₁ : ZFSet.pair M (finsetToZFSet (p₁.f M)) ∈
        listToZFSet (p₁.models.map fun Q ↦ ZFSet.pair Q (finsetToZFSet (p₁.f Q))) :=
      mem_listToZFSet_iff.mpr (List.mem_map.mpr ⟨M, hM, rfl⟩)
    rw [hf, mem_listToZFSet_iff, List.mem_map] at hmem₁
    obtain ⟨Q, _, hpair⟩ := hmem₁
    obtain ⟨rfl, hfval⟩ := ZFSet.pair_injective hpair
    exact finsetToZFSet_injective hfval.symm
  · rw [p₁.f_default M hM, p₂.f_default M (hmod ▸ hM)]

/-- Every encoded condition `p.toZFSet` belongs to $H(\omega_1)$. -/
theorem FiniteAbrahamCond.toZFSet_mem_hereditarilyLt_aleph_one (p : FiniteAbrahamCond.{u}) :
    p.toZFSet ∈ ZFSet.hereditarilyLt (Cardinal.aleph 1) := by
  classical
  have hκ : Cardinal.aleph0 ≤ (Cardinal.aleph 1 : Cardinal.{u}) := Cardinal.aleph0_lt_aleph_one.le
  have hl2f : ∀ l : List ZFSet.{u}, listToZFSet l = finsetToZFSet l.toFinset :=
    fun l ↦ by ext z; simp
  rw [FiniteAbrahamCond.toZFSet_def, hl2f, hl2f]
  refine ZFSet.kuratowskiPair_mem_hereditarilyLt hκ
    (finsetToZFSet_mem_hereditarilyLt hκ fun M hM ↦
      ZFSet.mem_hereditarilyLt_aleph_one_of_mem_countableElemSubmodels
        (p.models_mem M (List.mem_toFinset.mp hM)))
    (finsetToZFSet_mem_hereditarilyLt hκ fun w hw ↦ ?_)
  obtain ⟨M, hM', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  exact ZFSet.kuratowskiPair_mem_hereditarilyLt hκ
    (ZFSet.mem_hereditarilyLt_aleph_one_of_mem_countableElemSubmodels (p.models_mem M hM'))
    (finsetToZFSet_mem_hereditarilyLt hκ (p.f_subset_hereditarily M hM'))

/-- Membership in a transitive set propagates from `p.toZFSet` to `p.models` and `p.f`. -/
theorem FiniteAbrahamCond.mem_of_toZFSet_mem_of_isTransitive {p : FiniteAbrahamCond.{u}}
    {T : ZFSet.{u}} (hT : T.IsTransitive) (hpT : p.toZFSet ∈ T) :
    (∀ M ∈ p.models, M ∈ T) ∧ ∀ M ∈ p.models, ∀ x ∈ p.f M, x ∈ T := by
  rw [FiniteAbrahamCond.toZFSet_def] at hpT
  obtain ⟨hmT, hfT⟩ := of_pair_mem_of_isTransitive hT hpT
  refine ⟨fun M hM ↦ hT.mem_trans (mem_listToZFSet_iff.mpr hM) hmT, fun M hM x hx ↦ ?_⟩
  have hp_mem : ZFSet.pair M (finsetToZFSet (p.f M)) ∈ T :=
    hT.mem_trans (mem_listToZFSet_iff.mpr (List.mem_map.mpr ⟨M, hM, rfl⟩)) hfT
  exact hT.mem_trans (mem_finsetToZFSet_iff.mpr hx) (of_pair_mem_of_isTransitive hT hp_mem).2

/-- Elementary submodels `N ≺ H(κ)` (`ℵ₀ ≤ κ`) are closed under `FiniteAbrahamCond.toZFSet`. -/
theorem FiniteAbrahamCond.toZFSet_mem_of_isElemSubmodelIn {κ : Cardinal.{u}}
    (hκ : Cardinal.aleph0 ≤ κ) {N : ZFSet.{u}} (hN : ZFSet.IsElemSubmodelIn κ N)
    {p : FiniteAbrahamCond.{u}} (hM : ∀ M ∈ p.models, M ∈ N)
    (hf : ∀ M ∈ p.models, ∀ x ∈ p.f M, x ∈ N) : p.toZFSet ∈ N := by
  classical
  have hl2f : ∀ l : List ZFSet.{u}, listToZFSet l = finsetToZFSet l.toFinset :=
    fun l ↦ by ext z; simp
  rw [FiniteAbrahamCond.toZFSet_def, hl2f, hl2f]
  refine hN.pair_mem hκ
    (finsetToZFSet_mem_elemSubmodel hκ hN fun M hMm ↦ hM M (List.mem_toFinset.mp hMm))
    (finsetToZFSet_mem_elemSubmodel hκ hN fun w hw ↦ ?_)
  obtain ⟨M, hM', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  exact hN.pair_mem hκ (hM M hM') (finsetToZFSet_mem_elemSubmodel hκ hN (hf M hM'))

/-- The ZFC domain set $\mathbb{P} \subseteq H(\omega_1)$ of finite-condition Abraham forcing. -/
noncomputable def finiteAbrahamPoset : ZFSet.{u} :=
  (ZFSet.hereditarilyLt (Cardinal.aleph 1)).sep fun z ↦ ∃ p : FiniteAbrahamCond.{u}, p.toZFSet = z

theorem finiteAbrahamPoset_def :
    finiteAbrahamPoset.{u} = ((ZFSet.hereditarilyLt (Cardinal.aleph 1)).sep fun z ↦
      ∃ p : FiniteAbrahamCond.{u}, p.toZFSet = z) := by rfl

@[simp, grind =]
theorem mem_finiteAbrahamPoset_iff {z : ZFSet.{u}} :
    z ∈ finiteAbrahamPoset.{u} ↔ ∃ p : FiniteAbrahamCond.{u}, p.toZFSet = z := by
  rw [finiteAbrahamPoset_def, ZFSet.mem_sep]
  exact ⟨fun h ↦ h.2, fun ⟨p, hp⟩ ↦ ⟨hp ▸ p.toZFSet_mem_hereditarilyLt_aleph_one, p, hp⟩⟩

theorem finiteAbrahamPoset_subset_hereditarilyLt_aleph_one :
    finiteAbrahamPoset.{u} ⊆ ZFSet.hereditarilyLt (Cardinal.aleph 1) := by
  rw [finiteAbrahamPoset_def]; exact ZFSet.sep_subset

/-- The ZFC extension relation $\le_{\mathbb{P}} \subseteq \mathbb{P} \times \mathbb{P}$. -/
noncomputable def finiteAbrahamLe : ZFSet.{u} :=
  (finiteAbrahamPoset.{u}.prod finiteAbrahamPoset.{u}).sep fun w ↦
    ∃ q p : FiniteAbrahamCond.{u}, q ≤ p ∧ w = ZFSet.pair q.toZFSet p.toZFSet

theorem finiteAbrahamLe_def :
    finiteAbrahamLe.{u} = ((finiteAbrahamPoset.{u}.prod finiteAbrahamPoset.{u}).sep fun w ↦
      ∃ q p : FiniteAbrahamCond.{u}, q ≤ p ∧ w = ZFSet.pair q.toZFSet p.toZFSet) := by rfl

theorem mem_finiteAbrahamLe_iff {w : ZFSet.{u}} :
    w ∈ finiteAbrahamLe.{u} ↔
      ∃ q p : FiniteAbrahamCond.{u}, q ≤ p ∧ w = ZFSet.pair q.toZFSet p.toZFSet := by
  rw [finiteAbrahamLe_def, ZFSet.mem_sep]
  refine ⟨fun h ↦ h.2, fun ⟨q, p, hle, hw⟩ ↦ ⟨hw ▸ ZFSet.pair_mem_prod.mpr
    ⟨mem_finiteAbrahamPoset_iff.mpr ⟨q, rfl⟩, mem_finiteAbrahamPoset_iff.mpr ⟨p, rfl⟩⟩,
    q, p, hle, hw⟩⟩

@[simp, grind =]
theorem pair_toZFSet_mem_finiteAbrahamLe_iff {q p : FiniteAbrahamCond.{u}} :
    ZFSet.pair q.toZFSet p.toZFSet ∈ finiteAbrahamLe.{u} ↔ q ≤ p := by
  rw [mem_finiteAbrahamLe_iff]
  refine ⟨fun ⟨q', p', hle, hpair⟩ ↦ ?_, fun hle ↦ ⟨q, p, hle, rfl⟩⟩
  obtain ⟨hq, hp⟩ := ZFSet.pair_injective hpair
  rwa [FiniteAbrahamCond.toZFSet_injective hq, FiniteAbrahamCond.toZFSet_injective hp]

/-- `(finiteAbrahamPoset, finiteAbrahamLe)` is a top-free set-theoretic forcing preorder. -/
theorem isZFPreorder_finiteAbraham :
    ZFSet.IsZFPreorder finiteAbrahamPoset.{u} finiteAbrahamLe.{u} := by
  rw [ZFSet.isZFPreorder_iff]
  refine ⟨by rw [finiteAbrahamLe_def]; exact ZFSet.sep_subset, fun p_zf hp ↦ ?_,
    fun r_zf _ q_zf _ p_zf _ hrq hqp ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := mem_finiteAbrahamPoset_iff.mp hp
    exact pair_toZFSet_mem_finiteAbrahamLe_iff.mpr le_rfl
  · obtain ⟨r, q, hrq', hpair₁⟩ := mem_finiteAbrahamLe_iff.mp hrq
    obtain ⟨q', p, hqp', hpair₂⟩ := mem_finiteAbrahamLe_iff.mp hqp
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hpair₁
    obtain ⟨hqeq, rfl⟩ := ZFSet.pair_injective hpair₂
    exact pair_toZFSet_mem_finiteAbrahamLe_iff.mpr
      (hrq'.trans (FiniteAbrahamCond.toZFSet_injective hqeq ▸ hqp'))

instance instFactIsZFPreorderFiniteAbraham :
    Fact (ZFSet.IsZFPreorder finiteAbrahamPoset.{u} finiteAbrahamLe.{u}) :=
  ⟨isZFPreorder_finiteAbraham⟩

/-- Canonical embedding of `FiniteAbrahamCond` into `ForcingCond`. -/
noncomputable def FiniteAbrahamCond.toForcingCond (p : FiniteAbrahamCond.{u}) :
    ZFSet.ForcingCond finiteAbrahamPoset.{u} finiteAbrahamLe.{u} :=
  ⟨p.toZFSet, mem_finiteAbrahamPoset_iff.mpr ⟨p, rfl⟩⟩

@[simp, grind =]
theorem FiniteAbrahamCond.toForcingCond_val (p : FiniteAbrahamCond.{u}) :
    p.toForcingCond.val = p.toZFSet := by rfl

/-- Order isomorphism between `FiniteAbrahamCond` and
`ZFSet.ForcingCond finiteAbrahamPoset finiteAbrahamLe`. -/
noncomputable def finiteAbrahamOrderIso :
    FiniteAbrahamCond.{u} ≃o ZFSet.ForcingCond finiteAbrahamPoset.{u} finiteAbrahamLe.{u} where
  toFun := FiniteAbrahamCond.toForcingCond
  invFun c := Classical.choose (mem_finiteAbrahamPoset_iff.mp c.mem)
  left_inv p := FiniteAbrahamCond.toZFSet_injective
    (Classical.choose_spec (mem_finiteAbrahamPoset_iff.mp p.toForcingCond.mem))
  right_inv c := ZFSet.ForcingCond.ext_val
    (Classical.choose_spec (mem_finiteAbrahamPoset_iff.mp c.mem))
  map_rel_iff' {q p} := by
    change ZFSet.pair q.toZFSet p.toZFSet ∈ finiteAbrahamLe.{u} ↔ q ≤ p
    exact pair_toZFSet_mem_finiteAbrahamLe_iff

@[simp, grind =]
theorem finiteAbrahamOrderIso_apply (p : FiniteAbrahamCond.{u}) :
    finiteAbrahamOrderIso p = p.toForcingCond := by rfl

@[simp, grind =]
theorem finiteAbrahamOrderIso_symm_toForcingCond (p : FiniteAbrahamCond.{u}) :
    finiteAbrahamOrderIso.symm p.toForcingCond = p :=
  finiteAbrahamOrderIso.symm_apply_apply p

theorem toForcingCond_le_iff {q p : FiniteAbrahamCond.{u}} :
    q.toForcingCond ≤ p.toForcingCond ↔ q ≤ p :=
  finiteAbrahamOrderIso.map_rel_iff

private lemma exists_cond_of_le_toForcingCond {c : FiniteAbrahamCond.{u}}
    {b : ZFSet.ForcingCond finiteAbrahamPoset.{u} finiteAbrahamLe.{u}}
    (h : b ≤ c.toForcingCond) :
    ∃ d : FiniteAbrahamCond.{u}, d.toForcingCond = b ∧ d ≤ c := by
  have hb : (finiteAbrahamOrderIso.symm b).toForcingCond = b :=
    finiteAbrahamOrderIso.apply_symm_apply b
  exact ⟨finiteAbrahamOrderIso.symm b, hb, toForcingCond_le_iff.mp (hb.symm ▸ h)⟩

noncomputable instance instPartialOrderForcingCondFiniteAbraham :
    PartialOrder (ZFSet.ForcingCond finiteAbrahamPoset.{u} finiteAbrahamLe.{u}) where
  le_antisymm _ _ hab hba := finiteAbrahamOrderIso.symm.injective
    (le_antisymm (finiteAbrahamOrderIso.symm.map_rel_iff.mpr hab)
      (finiteAbrahamOrderIso.symm.map_rel_iff.mpr hba))

end PosetDef

/-! ### 2. Appending a Submodel and Extending Ordinal Height -/

section ExtensionClaim

/-- Extend a condition `p` by appending `N ∈ S` at the top of `p.models` with
$f_{p'}(N) = \emptyset$. -/
def FiniteAbrahamCond.snoc (p : FiniteAbrahamCond.{u}) (N : ZFSet.{u})
    (hN : N ∈ ZFSet.countableElemSubmodels) (hM : ∀ M ∈ p.models, M ∈ N)
    (hf : ∀ M ∈ p.models, ∀ x ∈ p.f M, x ∈ N) : FiniteAbrahamCond.{u} where
  models := p.models ++ [N]
  f := p.f
  models_mem M hMm := by
    rcases List.mem_append.mp hMm with hMp | hMN
    · exact p.models_mem M hMp
    · exact (List.mem_singleton.mp hMN) ▸ hN
  models_chain := List.pairwise_append.mpr
    ⟨p.models_chain, List.pairwise_singleton _ _, fun M hMp _ hQN ↦
      (List.mem_singleton.mp hQN) ▸ hM M hMp⟩
  f_default M hMm := p.f_default M fun hMp ↦ hMm (List.mem_append_left [N] hMp)
  f_subset_hereditarily M hMm := by
    rcases List.mem_append.mp hMm with hMp | hMN
    · exact p.f_subset_hereditarily M hMp
    · rw [List.mem_singleton.mp hMN, p.f_default N (fun hNp ↦ zf_mem_irrefl N (hM N hNp))]
      exact fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)
  f_step := f_step_of_forall_mem p.f
    (List.pairwise_append.mpr ⟨p.models_chain, List.pairwise_singleton _ _,
      fun M hMp _ hQN ↦ (List.mem_singleton.mp hQN) ▸ hM M hMp⟩)
    fun M hMm Q hQm hMQ x hx ↦ by
      rcases List.mem_append.mp hMm with hMp | hMN
      · rcases List.mem_append.mp hQm with hQp | hQN
        · exact p.f_mem_of_mem hMp hQp hMQ hx
        · exact (List.mem_singleton.mp hQN) ▸ hf M hMp x hx
      · rw [List.mem_singleton.mp hMN,
          p.f_default N (fun hNp ↦ zf_mem_irrefl N (hM N hNp))] at hx
        exact False.elim (Finset.notMem_empty _ hx)

@[simp, grind =]
theorem FiniteAbrahamCond.snoc_models (p : FiniteAbrahamCond.{u}) (N : ZFSet.{u})
    (hN : N ∈ ZFSet.countableElemSubmodels) (hM : ∀ M ∈ p.models, M ∈ N)
    (hf : ∀ M ∈ p.models, ∀ x ∈ p.f M, x ∈ N) :
    (p.snoc N hN hM hf).models = p.models ++ [N] := by rfl

@[simp, grind =]
theorem FiniteAbrahamCond.snoc_f (p : FiniteAbrahamCond.{u}) (N : ZFSet.{u})
    (hN : N ∈ ZFSet.countableElemSubmodels) (hM : ∀ M ∈ p.models, M ∈ N)
    (hf : ∀ M ∈ p.models, ∀ x ∈ p.f M, x ∈ N) :
    (p.snoc N hN hM hf).f = p.f := by rfl

theorem FiniteAbrahamCond.snoc_le (p : FiniteAbrahamCond.{u}) (N : ZFSet.{u})
    (hN : N ∈ ZFSet.countableElemSubmodels) (hM : ∀ M ∈ p.models, M ∈ N)
    (hf : ∀ M ∈ p.models, ∀ x ∈ p.f M, x ∈ N) : p.snoc N hN hM hf ≤ p :=
  ⟨fun _ hMp ↦ List.mem_append_left [N] hMp, fun _ _ ↦ Finset.Subset.refl _⟩

theorem FiniteAbrahamCond.mem_snoc_self (p : FiniteAbrahamCond.{u}) (N : ZFSet.{u})
    (hN : N ∈ ZFSet.countableElemSubmodels) (hM : ∀ M ∈ p.models, M ∈ N)
    (hf : ∀ M ∈ p.models, ∀ x ∈ p.f M, x ∈ N) : N ∈ (p.snoc N hN hM hf).models :=
  List.mem_append_right p.models List.mem_cons_self

/-- For every condition `p` and countable ordinal $\gamma < \omega_1$, there exists an extension
`p' ≤ p` and a model $N \in \mathcal{M}_{p'}$ such that $\gamma < \delta_N$. -/
theorem exists_le_ordHeight_gt (p : FiniteAbrahamCond.{u}) {γ : Ordinal.{u}}
    (hγ : γ < (Cardinal.aleph 1).ord) :
    ∃ p' ≤ p, ∃ N ∈ p'.models, γ < ZFSet.ordHeight N := by
  have hγH : γ.toZFSet ∈ ZFSet.hereditarilyLt (Cardinal.aleph 1) := by
    rw [ZFSet.mem_hereditarilyLt_iff, ZFSet.transitiveClosure_toZFSet, Ordinal.card_toZFSet]
    exact Cardinal.lt_ord.mp hγ
  obtain ⟨N, hN, hsub⟩ := ZFSet.exists_mem_countableElemSubmodels_of_countable
    (Set.to_countable ({p.toZFSet, γ.toZFSet} : Set ZFSet.{u}))
    (by rintro z (rfl | rfl)
        · exact p.toZFSet_mem_hereditarilyLt_aleph_one
        · exact hγH)
  obtain ⟨hM, hf⟩ := p.mem_of_toZFSet_mem_of_isTransitive
    (ZFSet.isTransitive_of_mem_countableElemSubmodels hN) (hsub (Set.mem_insert _ _))
  exact ⟨p.snoc N hN hM hf, p.snoc_le N hN hM hf, N, p.mem_snoc_self N hN hM hf,
    (ZFSet.lt_ordHeight_iff_of_mem_countableElemSubmodels hN).mpr
      (hsub (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩

/-- The transitive closure of `finiteAbrahamPoset` has cardinality at least $\aleph_1$. -/
theorem aleph_one_le_card_transitiveClosure_finiteAbrahamPoset :
    Cardinal.aleph 1 ≤ finiteAbrahamPoset.{u}.transitiveClosure.card := by
  have hsub : (Cardinal.aleph 1).ord.toZFSet ⊆ finiteAbrahamPoset.{u}.transitiveClosure := by
    intro z hz
    obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    obtain ⟨p', _, N, hNp', hγN⟩ := exists_le_ordHeight_gt FiniteAbrahamCond.empty hγ
    have htc_tr := ZFSet.isTransitive_transitiveClosure finiteAbrahamPoset.{u}
    exact htc_tr.mem_trans
      ((ZFSet.lt_ordHeight_iff_of_mem_countableElemSubmodels (p'.models_mem N hNp')).mp hγN)
      ((p'.mem_of_toZFSet_mem_of_isTransitive htc_tr
        (ZFSet.mem_transitiveClosure_of_mem (mem_finiteAbrahamPoset_iff.mpr ⟨p', rfl⟩))).1 N hNp')
  have hcard : (Cardinal.aleph 1).ord.toZFSet.card = Cardinal.aleph 1 := by
    rw [Ordinal.card_toZFSet, Cardinal.card_ord]
  exact hcard ▸ ZFSet.card_mono hsub

/-- `finiteAbrahamPoset` is not an element of $H(\omega_1)$. -/
theorem finiteAbrahamPoset_notMem_hereditarilyLt_aleph_one :
    finiteAbrahamPoset.{u} ∉ ZFSet.hereditarilyLt (Cardinal.aleph 1) :=
  fun hmem ↦ (not_lt_of_ge aleph_one_le_card_transitiveClosure_finiteAbrahamPoset)
    (ZFSet.mem_hereditarilyLt_iff.mp hmem)

end ExtensionClaim

/-! ### 3. Forcing a Club Subset of $\omega_1$ -/

section GenericClub

/-- Strengthen `p` by inserting `x ∈ M^p_{i+1}` into $f_p(M^p_i)$ when $i + 1 < n_p$. -/
noncomputable def FiniteAbrahamCond.insertConstraint (p : FiniteAbrahamCond.{u}) (i : ℕ)
    (hi : i + 1 < p.models.length) (x : ZFSet.{u}) (hx : x ∈ p.models[i + 1]'hi) :
    FiniteAbrahamCond.{u} := by
  classical
  exact
    { models := p.models
      f := fun M ↦ if M = p.models[i]'(Nat.lt_of_succ_lt hi) then insert x (p.f M) else p.f M
      models_mem := p.models_mem
      models_chain := p.models_chain
      f_default := fun M hMm ↦ by
        have hne : M ≠ p.models[i]'(Nat.lt_of_succ_lt hi) :=
          fun heq ↦ hMm (heq ▸ List.getElem_mem _)
        simp [hne, p.f_default M hMm]
      f_subset_hereditarily := fun M hMm z hz ↦ by
        split_ifs at hz with heq
        · rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact (p.models_mem _ (List.getElem_mem hi)).2.1 hx
          · exact p.f_subset_hereditarily M hMm z hz'
        · exact p.f_subset_hereditarily M hMm z hz
      f_step := fun j hj z hz ↦ by
        split_ifs at hz with heq
        · have hji : j = i := (p.models_nodup.getElem_inj_iff
            (hi := Nat.lt_of_succ_lt hj) (hj := Nat.lt_of_succ_lt hi)).mp heq
          subst hji
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hx
          · exact p.f_step j hj z hz'
        · exact p.f_step j hj z hz }

@[simp, grind =]
theorem FiniteAbrahamCond.insertConstraint_models (p : FiniteAbrahamCond.{u}) (i : ℕ)
    (hi : i + 1 < p.models.length) (x : ZFSet.{u}) (hx : x ∈ p.models[i + 1]'hi) :
    (p.insertConstraint i hi x hx).models = p.models := by
  dsimp [FiniteAbrahamCond.insertConstraint]

theorem FiniteAbrahamCond.mem_insertConstraint_f_self (p : FiniteAbrahamCond.{u}) (i : ℕ)
    (hi : i + 1 < p.models.length) (x : ZFSet.{u}) (hx : x ∈ p.models[i + 1]'hi) :
    x ∈ (p.insertConstraint i hi x hx).f (p.models[i]'(Nat.lt_of_succ_lt hi)) := by
  classical
  dsimp [FiniteAbrahamCond.insertConstraint]
  simp

theorem FiniteAbrahamCond.insertConstraint_le (p : FiniteAbrahamCond.{u}) (i : ℕ)
    (hi : i + 1 < p.models.length) (x : ZFSet.{u}) (hx : x ∈ p.models[i + 1]'hi) :
    p.insertConstraint i hi x hx ≤ p := by
  classical
  refine ⟨fun _ h ↦ by simpa using h, fun M _ z hz ↦ ?_⟩
  dsimp [FiniteAbrahamCond.insertConstraint]
  split_ifs
  · exact Finset.mem_insert_of_mem hz
  · exact hz

/-- Interval exclusion: if $\xi < \delta_{M^p_{i+1}}$ is inserted into $f_p(M^p_i)$, then every
extension $r \le q$ and $Q \in \mathcal{M}_r$ satisfies $\delta_Q \le \delta_{M^p_i}$ or
$\xi < \delta_Q$. -/
theorem ordHeight_le_or_lt_of_le_insertConstraint (p : FiniteAbrahamCond.{u}) (i : ℕ)
    (hi : i + 1 < p.models.length) {ξ : Ordinal.{u}}
    (hξ : ξ < ZFSet.ordHeight (p.models[i + 1]'hi)) {r : FiniteAbrahamCond.{u}}
    (hr : r ≤ p.insertConstraint i hi ξ.toZFSet
      ((ZFSet.lt_ordHeight_iff_of_mem_countableElemSubmodels
        (p.models_mem _ (List.getElem_mem hi))).mp hξ))
    {Q : ZFSet.{u}} (hQr : Q ∈ r.models) :
    ZFSet.ordHeight Q ≤ ZFSet.ordHeight (p.models[i]'(Nat.lt_of_succ_lt hi)) ∨
      ξ < ZFSet.ordHeight Q := by
  let Mi := p.models[i]'(Nat.lt_of_succ_lt hi)
  have hMi_ins : Mi ∈ (p.insertConstraint i hi ξ.toZFSet
      ((ZFSet.lt_ordHeight_iff_of_mem_countableElemSubmodels
        (p.models_mem _ (List.getElem_mem hi))).mp hξ)).models := by
    rw [FiniteAbrahamCond.insertConstraint_models]; exact List.getElem_mem _
  have hMi_r : Mi ∈ r.models := hr.1 Mi hMi_ins
  rcases trichotomy_of_pairwise_mem r.models_chain hQr hMi_r with hQMi | rfl | hMiQ
  · exact Or.inl (ZFSet.ordHeight_lt_of_mem_countableElemSubmodels
      (r.models_mem Q hQr) (r.models_mem Mi hMi_r) hQMi).le
  · exact Or.inl le_rfl
  · right
    have hξ_mem := (ZFSet.lt_ordHeight_iff_of_mem_countableElemSubmodels
      (p.models_mem _ (List.getElem_mem hi))).mp hξ
    have hξ_Q := r.f_mem_of_mem hMi_r hQr hMiQ
      (hr.2 Mi hMi_ins (p.mem_insertConstraint_f_self i hi ξ.toZFSet hξ_mem))
    exact (ZFSet.lt_ordHeight_iff_of_mem_countableElemSubmodels (r.models_mem Q hQr)).mpr hξ_Q

private lemma exists_index_ordHeight_straddle (p : FiniteAbrahamCond.{u}) {γ : Ordinal.{u}}
    (h_lt : ∃ M ∈ p.models, ZFSet.ordHeight M < γ)
    (h_ge : ∃ N ∈ p.models, γ ≤ ZFSet.ordHeight N) :
    ∃ (i : ℕ) (hi : i + 1 < p.models.length),
      ZFSet.ordHeight (p.models[i]'(Nat.lt_of_succ_lt hi)) < γ ∧
      γ ≤ ZFSet.ordHeight (p.models[i + 1]'hi) := by
  obtain ⟨M, hM, hMlt⟩ := h_lt
  obtain ⟨j₀, hj₀, rfl⟩ := List.mem_iff_getElem.mp hM
  have h0_pos : 0 < p.models.length := Nat.zero_lt_of_lt hj₀
  have h0_lt : ZFSet.ordHeight (p.models[0]'h0_pos) < γ := by
    rcases Nat.eq_zero_or_pos j₀ with rfl | hpos
    · exact hMlt
    · exact (p.ordHeight_lt_of_lt hpos hj₀).trans hMlt
  obtain ⟨N, hN, hNge⟩ := h_ge
  obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp hN
  have h_ind : ∀ m (hm : m < p.models.length), γ ≤ ZFSet.ordHeight (p.models[m]'hm) →
      ∃ (i : ℕ) (hi : i + 1 < p.models.length),
        ZFSet.ordHeight (p.models[i]'(Nat.lt_of_succ_lt hi)) < γ ∧
        γ ≤ ZFSet.ordHeight (p.models[i + 1]'hi) := fun m ↦ by
    induction m with
    | zero => exact fun _ hm_ge ↦ False.elim ((not_le_of_gt h0_lt) hm_ge)
    | succ m ih =>
      intro hm1 hm1_ge
      have hm : m < p.models.length := Nat.lt_of_succ_lt hm1
      by_cases hm_ge : γ ≤ ZFSet.ordHeight (p.models[m]'hm)
      · exact ih hm hm_ge
      · exact ⟨m, hm1, lt_of_not_ge hm_ge, hm1_ge⟩
  exact h_ind k hk (hk_eq ▸ hNge)

private lemma exists_le_mem_or_sep_ordHeight (p : FiniteAbrahamCond.{u}) {γ : Ordinal.{u}}
    (hγ : γ < (Cardinal.aleph 1).ord) :
    ∃ q ≤ p, (∃ M ∈ q.models, ZFSet.ordHeight M = γ) ∨
      (∀ r ≤ q, ∀ M ∈ r.models, γ < ZFSet.ordHeight M) ∨
      (∃ β < γ, ∀ r ≤ q, ∀ M ∈ r.models, ZFSet.ordHeight M ≤ β ∨ γ < ZFSet.ordHeight M) := by
  by_cases hex_eq : ∃ q ≤ p, ∃ M ∈ q.models, ZFSet.ordHeight M = γ
  · obtain ⟨q, hqp, hM⟩ := hex_eq; exact ⟨q, hqp, Or.inl hM⟩
  · push Not at hex_eq
    by_cases hex_lt : ∃ p₂ ≤ p, ∃ M ∈ p₂.models, ZFSet.ordHeight M < γ
    · obtain ⟨p₂, hp₂p, M₀, hM₀, hM₀_lt⟩ := hex_lt
      obtain ⟨p₃, hp₃p₂, N₁, hN₁, hγN₁⟩ := exists_le_ordHeight_gt p₂ hγ
      have hp₃p : p₃ ≤ p := hp₃p₂.trans hp₂p
      obtain ⟨i, hi, hi_lt, hi_ge⟩ := exists_index_ordHeight_straddle p₃
        ⟨M₀, hp₃p₂.1 M₀ hM₀, hM₀_lt⟩ ⟨N₁, hN₁, hγN₁.le⟩
      have hi_gt := lt_of_le_of_ne hi_ge (hex_eq p₃ hp₃p _ (List.getElem_mem hi)).symm
      have hξ_lt : γ + 1 < ZFSet.ordHeight (p₃.models[i + 1]'hi) :=
        (ZFSet.isSuccLimit_ordHeight_of_mem_countableElemSubmodels
          (p₃.models_mem _ (List.getElem_mem hi))).add_one_lt hi_gt
      have hξ_mem := (ZFSet.lt_ordHeight_iff_of_mem_countableElemSubmodels
        (p₃.models_mem _ (List.getElem_mem hi))).mp hξ_lt
      refine ⟨p₃.insertConstraint i hi (γ + 1).toZFSet hξ_mem,
        (p₃.insertConstraint_le i hi (γ + 1).toZFSet hξ_mem).trans hp₃p,
        Or.inr (Or.inr ⟨ZFSet.ordHeight (p₃.models[i]'(Nat.lt_of_succ_lt hi)), hi_lt,
          fun r hrq M hMr ↦ (ordHeight_le_or_lt_of_le_insertConstraint p₃ i hi hξ_lt hrq
            hMr).imp_right fun hgt ↦ (Order.lt_add_one_iff.mpr le_rfl).trans hgt⟩)⟩
    · push Not at hex_lt
      exact ⟨p, le_rfl, Or.inr (Or.inl fun r hrp M hMr ↦
        lt_of_le_of_ne (hex_lt r hrp M hMr) (hex_eq r hrp M hMr).symm)⟩

/-- Witness conditions whose model sequence contains a submodel of ordinal height `γ`. -/
def finiteAbrahamClubWitness (γ : Set.Iio (Cardinal.aleph 1).ord) :
    Set (ZFSet.ForcingCond finiteAbrahamPoset.{u} finiteAbrahamLe.{u}) :=
  {s | ∃ c : FiniteAbrahamCond.{u}, c.toForcingCond = s ∧ ∃ M ∈ c.models, ZFSet.ordHeight M = γ.1}

@[simp, grind =]
theorem toForcingCond_mem_finiteAbrahamClubWitness_iff {p : FiniteAbrahamCond.{u}}
    {γ : Set.Iio (Cardinal.aleph 1).ord} :
    p.toForcingCond ∈ finiteAbrahamClubWitness.{u} γ ↔
      ∃ M ∈ p.models, ZFSet.ordHeight M = γ.1 := by
  refine ⟨fun ⟨c, hc, hM⟩ ↦ ?_, fun hM ↦ ⟨p, rfl, hM⟩⟩
  obtain rfl := FiniteAbrahamCond.toZFSet_injective (congrArg ZFSet.ForcingCond.val hc)
  exact hM

theorem isLowerSet_finiteAbrahamClubWitness (γ : Set.Iio (Cardinal.aleph 1).ord) :
    IsLowerSet (finiteAbrahamClubWitness.{u} γ) := by
  rintro a b hba ⟨c, rfl, M, hMc, hMγ⟩
  obtain ⟨d, rfl, hdc⟩ := exists_cond_of_le_toForcingCond hba
  exact ⟨d, rfl, M, hdc.1 M hMc, hMγ⟩

/-- Canonical Boolean-valued name $\dot{C}$ for $\{\delta_M : M \in \mathcal{M}_p, p \in G\}$. -/
noncomputable def finiteAbrahamClubName :
    Forcing.BVSet.{u, u + 1}
      (Forcing.RegularOpenAlgebra
        (ZFSet.ForcingCond finiteAbrahamPoset.{u} finiteAbrahamLe.{u})) :=
  ZFSet.bvOrdSetName finiteAbrahamClubWitness.{u}

theorem finiteAbrahamClubName_def :
    finiteAbrahamClubName.{u} = ZFSet.bvOrdSetName finiteAbrahamClubWitness.{u} := by rfl

/-- Boolean truth value expressing that `γ` is a limit point of $\dot{C}$. -/
noncomputable def bvIsLimitPointOfClub (γ : Ordinal.{u}) :
    Forcing.RegularOpenAlgebra (ZFSet.ForcingCond finiteAbrahamPoset.{u} finiteAbrahamLe.{u}) :=
  (⨆ α : Set.Iio γ,
    Forcing.BVSet.bvMem (Forcing.BVSet.checkZF α.1.toZFSet) finiteAbrahamClubName.{u}) ⊓
  ⨅ β : Set.Iio γ, ⨆ α : {α : Set.Iio γ // β.1 < α.1},
    Forcing.BVSet.bvMem (Forcing.BVSet.checkZF α.1.1.toZFSet) finiteAbrahamClubName.{u}

theorem bvIsLimitPointOfClub_def (γ : Ordinal.{u}) :
    bvIsLimitPointOfClub.{u} γ =
      ((⨆ α : Set.Iio γ,
          Forcing.BVSet.bvMem (Forcing.BVSet.checkZF α.1.toZFSet) finiteAbrahamClubName.{u}) ⊓
        ⨅ β : Set.Iio γ, ⨆ α : {α : Set.Iio γ // β.1 < α.1},
          Forcing.BVSet.bvMem (Forcing.BVSet.checkZF α.1.1.toZFSet)
            finiteAbrahamClubName.{u}) := by rfl

private lemma toRegularOpen_le_bvMem_clubName_of_mem_models {p : FiniteAbrahamCond.{u}}
    {M : ZFSet.{u}} (hM : M ∈ p.models) :
    Forcing.toRegularOpen p.toForcingCond ≤
      Forcing.BVSet.bvMem (Forcing.BVSet.checkZF (ZFSet.ordHeight M).toZFSet)
        finiteAbrahamClubName.{u} := by
  rw [finiteAbrahamClubName_def, ZFSet.toRegularOpen_le_bvMem_bvOrdSetName_iff
    finiteAbrahamClubWitness p.toForcingCond (ZFSet.ordHeight_lt_omega_one (p.models_mem M hM)),
    Forcing.isPredenseBelow_iff]
  exact fun r hr ↦ ⟨p.toForcingCond,
    toForcingCond_mem_finiteAbrahamClubWitness_iff.mpr ⟨M, hM, rfl⟩,
    Forcing.compat_iff.mpr ⟨r, le_rfl, hr⟩⟩

private lemma exists_le_witness_of_toRegularOpen_le_iSup {ι : Sort*}
    {α : ι → Set.Iio (Cardinal.aleph 1).ord} (p : FiniteAbrahamCond.{u})
    (hle : Forcing.toRegularOpen p.toForcingCond ≤
      ⨆ i : ι, Forcing.BVSet.bvMem (Forcing.BVSet.checkZF (α i).1.toZFSet)
        finiteAbrahamClubName.{u}) :
    ∃ (i : ι) (r : FiniteAbrahamCond.{u}), r ≤ p ∧
      ∃ M ∈ r.models, ZFSet.ordHeight M = (α i).1 := by
  have hsup_ne :
      (⨆ i : ι, Forcing.toRegularOpen p.toForcingCond ⊓
        Forcing.BVSet.bvMem (Forcing.BVSet.checkZF (α i).1.toZFSet)
          finiteAbrahamClubName.{u}) ≠ ⊥ := by
    rw [← inf_iSup_eq, inf_eq_left.mpr hle]; exact Forcing.toRegularOpen_ne_bot _
  have hex : ∃ i : ι,
      Forcing.toRegularOpen p.toForcingCond ⊓
        Forcing.BVSet.bvMem (Forcing.BVSet.checkZF (α i).1.toZFSet)
          finiteAbrahamClubName.{u} ≠ ⊥ := by
    by_contra! hall; exact hsup_ne (iSup_eq_bot.mpr hall)
  obtain ⟨i, hi_ne⟩ := hex
  obtain ⟨u, hu⟩ := Forcing.exists_toRegularOpen_le hi_ne
  obtain ⟨v, hvu, hvp⟩ := Forcing.compat_iff.mp
    ((Forcing.toRegularOpen_le_iff.mp (hu.trans inf_le_left)) u le_rfl)
  have hv_mem := (Forcing.toRegularOpen.monotone hvu).trans (hu.trans inf_le_right)
  rw [finiteAbrahamClubName_def,
    ZFSet.toRegularOpen_le_bvMem_bvOrdSetName_iff finiteAbrahamClubWitness v (α i).2] at hv_mem
  obtain ⟨s, hsW, hvs⟩ := (Forcing.isPredenseBelow_iff.mp hv_mem) v le_rfl
  obtain ⟨w, hwv, hws⟩ := Forcing.compat_iff.mp hvs
  obtain ⟨r, rfl, hrp⟩ := exists_cond_of_le_toForcingCond (hwv.trans hvp)
  exact ⟨i, r, hrp, toForcingCond_mem_finiteAbrahamClubWitness_iff.mp
    (isLowerSet_finiteAbrahamClubWitness (α i) hws hsW)⟩

/-- In the regular open algebra, $\dot{C}$ is forced to be unbounded in $\omega_1$. -/
theorem bvClubName_unbounded {γ : Ordinal.{u}} (hγ : γ < (Cardinal.aleph 1).ord) :
    (⨆ δ : {δ : Set.Iio (Cardinal.aleph 1).ord // γ < δ.1},
      Forcing.BVSet.bvMem (Forcing.BVSet.checkZF δ.1.1.toZFSet)
        finiteAbrahamClubName.{u}) = ⊤ := by
  let U := ⨆ δ : {δ : Set.Iio (Cardinal.aleph 1).ord // γ < δ.1},
    Forcing.BVSet.bvMem (Forcing.BVSet.checkZF δ.1.1.toZFSet) finiteAbrahamClubName.{u}
  change U = ⊤
  by_contra hne_top
  have hc_ne_bot : Uᶜ ≠ ⊥ := fun hc_bot ↦ hne_top (compl_eq_bot.mp hc_bot)
  obtain ⟨p_fc, hp_fc⟩ := Forcing.exists_toRegularOpen_le hc_ne_bot
  obtain ⟨p', hp'p, N, hNp', hγN⟩ := exists_le_ordHeight_gt (finiteAbrahamOrderIso.symm p_fc) hγ
  have hp'_le : p'.toForcingCond ≤ p_fc :=
    (finiteAbrahamOrderIso.apply_symm_apply p_fc) ▸ toForcingCond_le_iff.mpr hp'p
  let δ₀ : {δ : Set.Iio (Cardinal.aleph 1).ord // γ < δ.1} :=
    ⟨⟨ZFSet.ordHeight N, ZFSet.ordHeight_lt_omega_one (p'.models_mem N hNp')⟩, hγN⟩
  have hp'_U : Forcing.toRegularOpen p'.toForcingCond ≤ U :=
    (toRegularOpen_le_bvMem_clubName_of_mem_models hNp').trans
      (le_iSup (fun δ : {δ : Set.Iio (Cardinal.aleph 1).ord // γ < δ.1} ↦
        Forcing.BVSet.bvMem (Forcing.BVSet.checkZF δ.1.1.toZFSet) finiteAbrahamClubName.{u}) δ₀)
  have hbot : Forcing.toRegularOpen p'.toForcingCond ≤ ⊥ := by
    simpa only [inf_compl_eq_bot] using
      le_inf hp'_U ((Forcing.toRegularOpen.monotone hp'_le).trans hp_fc)
  exact Forcing.toRegularOpen_ne_bot _ (le_bot_iff.mp hbot)

/-- If `p` forces that $\gamma < \omega_1$ is a limit point of $\dot{C}$, then `p` forces
$\gamma \in \dot{C}$. -/
theorem forces_mem_clubName_of_forces_limitPoint
    (p : ZFSet.ForcingCond finiteAbrahamPoset.{u} finiteAbrahamLe.{u})
    {γ : Ordinal.{u}} (hγ : γ < (Cardinal.aleph 1).ord)
    (hlim : Forcing.toRegularOpen p ≤ bvIsLimitPointOfClub.{u} γ) :
    Forcing.toRegularOpen p ≤
      Forcing.BVSet.bvMem (Forcing.BVSet.checkZF γ.toZFSet) finiteAbrahamClubName.{u} := by
  rw [finiteAbrahamClubName_def,
    ZFSet.toRegularOpen_le_bvMem_bvOrdSetName_iff finiteAbrahamClubWitness p hγ,
    Forcing.isPredenseBelow_iff]
  intro r_fc hr_p
  obtain ⟨q, hqc₁, hcases⟩ := exists_le_mem_or_sep_ordHeight (finiteAbrahamOrderIso.symm r_fc) hγ
  have hq_r : q.toForcingCond ≤ r_fc :=
    (finiteAbrahamOrderIso.apply_symm_apply r_fc) ▸ toForcingCond_le_iff.mpr hqc₁
  have hq_lim := (Forcing.toRegularOpen.monotone (hq_r.trans hr_p)).trans hlim
  rw [bvIsLimitPointOfClub_def] at hq_lim
  rcases hcases with ⟨M, hMq, hMγ⟩ | hall_gt | ⟨β, hβγ, hsep⟩
  · exact ⟨q.toForcingCond, toForcingCond_mem_finiteAbrahamClubWitness_iff.mpr ⟨M, hMq, hMγ⟩,
      Forcing.compat_iff.mpr ⟨q.toForcingCond, hq_r, le_rfl⟩⟩
  · obtain ⟨α₀, r, hrq, M₀, hM₀, hM₀_eq⟩ := exists_le_witness_of_toRegularOpen_le_iSup
      (α := fun α : Set.Iio γ ↦ ⟨α.1, α.2.trans hγ⟩) q (hq_lim.trans inf_le_left)
    exact False.elim (lt_asymm (hM₀_eq ▸ α₀.2) (hall_gt r hrq M₀ hM₀))
  · let β' : Set.Iio γ := ⟨β, hβγ⟩
    obtain ⟨α₁, r, hrq, Q, hQr, hQ_eq⟩ := exists_le_witness_of_toRegularOpen_le_iSup
      (α := fun α : {α : Set.Iio γ // β'.1 < α.1} ↦ ⟨α.1.1, α.1.2.trans hγ⟩) q
      ((hq_lim.trans inf_le_right).trans (iInf_le _ β'))
    rcases hsep r hrq Q hQr with hle | hgt
    · exact False.elim ((not_le_of_gt (hQ_eq ▸ α₁.2)) hle)
    · exact False.elim ((not_lt_of_ge (hQ_eq ▸ α₁.1.2).le) hgt)

/-- Contrapositive form: if `p` does not force $\gamma \in \dot{C}$, then `p` does not force that
$\gamma$ is a limit point of $\dot{C}$. -/
theorem not_forces_limitPoint_of_not_forces_mem
    (p : ZFSet.ForcingCond finiteAbrahamPoset.{u} finiteAbrahamLe.{u})
    {γ : Ordinal.{u}} (hγ : γ < (Cardinal.aleph 1).ord)
    (hnot : ¬ Forcing.toRegularOpen p ≤
      Forcing.BVSet.bvMem (Forcing.BVSet.checkZF γ.toZFSet) finiteAbrahamClubName.{u}) :
    ¬ Forcing.toRegularOpen p ≤ bvIsLimitPointOfClub.{u} γ :=
  fun hlim ↦ hnot (forces_mem_clubName_of_forces_limitPoint p hγ hlim)

theorem bvIsLimitPointOfClub_le_bvMem {γ : Ordinal.{u}} (hγ : γ < (Cardinal.aleph 1).ord) :
    bvIsLimitPointOfClub.{u} γ ≤
      Forcing.BVSet.bvMem (Forcing.BVSet.checkZF γ.toZFSet) finiteAbrahamClubName.{u} := by
  rw [Forcing.eq_biSup_toRegularOpen (bvIsLimitPointOfClub.{u} γ)]
  exact iSup₂_le fun p hp ↦
    forces_mem_clubName_of_forces_limitPoint p hγ (Forcing.toRegularOpen_le_iff_mem.mpr hp)

/-- Boolean-valued club theorem: $\dot{C}$ is forced with Boolean value `⊤` to be a club in
$\omega_1$. -/
theorem bvClubName_isClub_eq_top :
    (⨅ γ : Set.Iio (Cardinal.aleph 1).ord,
      ⨆ δ : {δ : Set.Iio (Cardinal.aleph 1).ord // γ.1 < δ.1},
        Forcing.BVSet.bvMem (Forcing.BVSet.checkZF δ.1.1.toZFSet) finiteAbrahamClubName.{u}) ⊓
    (⨅ γ : Set.Iio (Cardinal.aleph 1).ord,
      bvIsLimitPointOfClub.{u} γ.1 ⇨
        Forcing.BVSet.bvMem (Forcing.BVSet.checkZF γ.1.toZFSet) finiteAbrahamClubName.{u}) = ⊤ :=
  inf_eq_top_iff.mpr ⟨iInf_eq_top.mpr fun γ ↦ bvClubName_unbounded γ.2,
    iInf_eq_top.mpr fun γ ↦ himp_eq_top_iff.mpr (bvIsLimitPointOfClub_le_bvMem γ.2)⟩

/-- Dense open set $D_\gamma = \{q \in \mathbb{P} : \exists M \in \mathcal{M}_q,
\gamma < \delta_M\}$. -/
def aboveDenseSet (γ : Ordinal.{u}) :
    Set (ZFSet.ForcingCond finiteAbrahamPoset.{u} finiteAbrahamLe.{u}) :=
  {q | ∃ c : FiniteAbrahamCond.{u}, c.toForcingCond = q ∧ ∃ M ∈ c.models, γ < ZFSet.ordHeight M}

theorem isDense_aboveDenseSet {γ : Ordinal.{u}} (hγ : γ < (Cardinal.aleph 1).ord) :
    Forcing.IsDense (aboveDenseSet.{u} γ) :=
  Forcing.isDense_iff.mpr fun p_fc ↦ by
    obtain ⟨p', hp'p, N, hNp', hγN⟩ := exists_le_ordHeight_gt (finiteAbrahamOrderIso.symm p_fc) hγ
    exact ⟨p'.toForcingCond,
      (finiteAbrahamOrderIso.apply_symm_apply p_fc) ▸ finiteAbrahamOrderIso.monotone hp'p,
      p', rfl, N, hNp', hγN⟩

theorem isLowerSet_aboveDenseSet (γ : Ordinal.{u}) : IsLowerSet (aboveDenseSet.{u} γ) := by
  rintro a b hba ⟨c, rfl, M, hMc, hγM⟩
  obtain ⟨d, rfl, hdc⟩ := exists_cond_of_le_toForcingCond hba
  exact ⟨d, rfl, M, hdc.1 M hMc, hγM⟩

/-- Dense open set $E_\gamma \subseteq \mathbb{P}$ deciding membership or isolation of $\gamma$ in
$C$. -/
def closureDenseSet (γ : Ordinal.{u}) :
    Set (ZFSet.ForcingCond finiteAbrahamPoset.{u} finiteAbrahamLe.{u}) :=
  {q | (∃ c : FiniteAbrahamCond.{u}, c.toForcingCond = q ∧
      ∃ M ∈ c.models, ZFSet.ordHeight M = γ) ∨
    (∀ r : FiniteAbrahamCond.{u}, r.toForcingCond ≤ q → ∀ M ∈ r.models, γ < ZFSet.ordHeight M) ∨
    (∃ β < γ, ∀ r : FiniteAbrahamCond.{u}, r.toForcingCond ≤ q →
      ∀ M ∈ r.models, ZFSet.ordHeight M ≤ β ∨ γ < ZFSet.ordHeight M)}

theorem isLowerSet_closureDenseSet (γ : Ordinal.{u}) : IsLowerSet (closureDenseSet.{u} γ) := by
  intro a b hba ha
  rcases ha with ⟨c, rfl, M, hMc, hMγ⟩ | hall | ⟨β, hβ, hsep⟩
  · obtain ⟨d, rfl, hdc⟩ := exists_cond_of_le_toForcingCond hba
    exact Or.inl ⟨d, rfl, M, hdc.1 M hMc, hMγ⟩
  · exact Or.inr (Or.inl fun r hrb ↦ hall r (hrb.trans hba))
  · exact Or.inr (Or.inr ⟨β, hβ, fun r hrb ↦ hsep r (hrb.trans hba)⟩)

theorem isDense_closureDenseSet {γ : Ordinal.{u}} (hγ : γ < (Cardinal.aleph 1).ord) :
    Forcing.IsDense (closureDenseSet.{u} γ) :=
  Forcing.isDense_iff.mpr fun p_fc ↦ by
    obtain ⟨q, hqp, hcases⟩ := exists_le_mem_or_sep_ordHeight (finiteAbrahamOrderIso.symm p_fc) hγ
    refine ⟨q.toForcingCond,
      (finiteAbrahamOrderIso.apply_symm_apply p_fc) ▸ finiteAbrahamOrderIso.monotone hqp, ?_⟩
    rcases hcases with ⟨M, hMq, hMγ⟩ | hall | ⟨β, hβ, hsep⟩
    · exact Or.inl ⟨q, rfl, M, hMq, hMγ⟩
    · exact Or.inr (Or.inl fun r hrq ↦ hall r (finiteAbrahamOrderIso.map_rel_iff.mp hrq))
    · exact Or.inr (Or.inr ⟨β, hβ, fun r hrq ↦ hsep r (finiteAbrahamOrderIso.map_rel_iff.mp hrq)⟩)

/-- The generic subset $C_G = \{\delta_M : M \in \mathcal{M}_p \text{ for some } p \in G\}$ of
$\omega_1$ induced by a filter `G`. -/
def genericClubSet
    (G : Order.PFilter (ZFSet.ForcingCond finiteAbrahamPoset.{u} finiteAbrahamLe.{u})) :
    Set (Set.Iio (Cardinal.aleph 1).ord) :=
  {γ | ∃ p : FiniteAbrahamCond.{u}, p.toForcingCond ∈ G ∧ ∃ M ∈ p.models, ZFSet.ordHeight M = γ.1}

@[simp, grind =]
theorem mem_genericClubSet_iff
    {G : Order.PFilter (ZFSet.ForcingCond finiteAbrahamPoset.{u} finiteAbrahamLe.{u})}
    {γ : Set.Iio (Cardinal.aleph 1).ord} :
    γ ∈ genericClubSet G ↔ ∃ p : FiniteAbrahamCond.{u}, p.toForcingCond ∈ G ∧
      ∃ M ∈ p.models, ZFSet.ordHeight M = γ.1 := by rfl

/-- For any filter `G` meeting $D_\gamma$ and $E_\gamma$ for all $\gamma < \omega_1$,
`genericClubSet G` is a club in $\omega_1$. -/
theorem isClub_genericClubSet
    (G : Order.PFilter (ZFSet.ForcingCond finiteAbrahamPoset.{u} finiteAbrahamLe.{u}))
    (hD : ∀ γ < (Cardinal.aleph 1).ord,
      ((G : Set (ZFSet.ForcingCond finiteAbrahamPoset.{u} finiteAbrahamLe.{u})) ∩
        aboveDenseSet.{u} γ).Nonempty)
    (hE : ∀ γ < (Cardinal.aleph 1).ord,
      ((G : Set (ZFSet.ForcingCond finiteAbrahamPoset.{u} finiteAbrahamLe.{u})) ∩
        closureDenseSet.{u} γ).Nonempty) :
    IsClub (genericClubSet G) where
  isCofinal γ := by
    obtain ⟨q_fc, hqG, c, rfl, M, hMc, hγM⟩ := hD γ.1 γ.2
    exact ⟨⟨ZFSet.ordHeight M, ZFSet.ordHeight_lt_omega_one (c.models_mem M hMc)⟩,
      ⟨c, hqG, M, hMc, rfl⟩, hγM.le⟩
  dirSupClosed d hd_sub hd_ne _ γ hγ_lub := by
    by_cases hγd : γ ∈ d
    · exact hd_sub hγd
    · obtain ⟨q_fc, hqG, hqE⟩ := hE γ.1 γ.2
      rcases hqE with ⟨c, rfl, M, hMc, hMγ⟩ | hall | ⟨β, hβ, hsep⟩
      · exact ⟨c, hqG, M, hMc, hMγ⟩
      · obtain ⟨x₀, hx₀d⟩ := hd_ne
        have hx₀_lt : x₀.1 < γ.1 :=
          lt_of_le_of_ne (hγ_lub.1 hx₀d) fun heq ↦ hγd (Subtype.ext heq ▸ hx₀d)
        obtain ⟨p₀, hp₀G, M₀, hM₀, hM₀_eq⟩ := hd_sub hx₀d
        obtain ⟨w_fc, _, hwq, hwp₀⟩ := G.directed q_fc hqG p₀.toForcingCond hp₀G
        obtain ⟨r, rfl, hr_p₀⟩ := exists_cond_of_le_toForcingCond hwp₀
        exact False.elim (lt_asymm hx₀_lt (hM₀_eq ▸ hall r hwq M₀ (hr_p₀.1 M₀ hM₀)))
      · have hnot_ub : (⟨β, hβ.trans γ.2⟩ : Set.Iio (Cardinal.aleph 1).ord) ∉ upperBounds d :=
          fun hub ↦ (not_le_of_gt hβ) (hγ_lub.2 hub)
        rw [mem_upperBounds] at hnot_ub; push Not at hnot_ub
        obtain ⟨α, hαd, hβα⟩ := hnot_ub
        have hα_lt : α.1 < γ.1 :=
          lt_of_le_of_ne (hγ_lub.1 hαd) fun heq ↦ hγd (Subtype.ext heq ▸ hαd)
        obtain ⟨p₁, hp₁G, M₁, hM₁, hM₁_eq⟩ := hd_sub hαd
        obtain ⟨w_fc, _, hwq, hwp₁⟩ := G.directed q_fc hqG p₁.toForcingCond hp₁G
        obtain ⟨r, rfl, hr_p₁⟩ := exists_cond_of_le_toForcingCond hwp₁
        rcases hsep r hwq M₁ (hr_p₁.1 M₁ hM₁) with hle | hgt
        · exact False.elim ((not_le_of_gt (show β < α.1 from hβα)) (hM₁_eq ▸ hle))
        · exact False.elim ((not_lt_of_ge hα_lt.le) (hM₁_eq ▸ hgt))

end GenericClub

/-! ### 4. Strong Properness and Properness -/

section StrongProperness

/-- Restriction $q{\restriction}_N = \langle \mathcal{M}_q \cap N,
f_q{\restriction}_{\mathcal{M}_q \cap N} \rangle$ of `q` to `N`. -/
noncomputable def FiniteAbrahamCond.restrict (q : FiniteAbrahamCond.{u}) (N : ZFSet.{u}) :
    FiniteAbrahamCond.{u} := by
  classical
  exact
    { models := q.models.filter fun M ↦ decide (M ∈ N)
      f := fun M ↦ if M ∈ q.models ∧ M ∈ N then q.f M else ∅
      models_mem := fun M hM ↦ q.models_mem M (List.mem_of_mem_filter hM)
      models_chain := q.models_chain.sublist List.filter_sublist
      f_default := fun M hM ↦ by
        have hnot : ¬ (M ∈ q.models ∧ M ∈ N) :=
          fun ⟨hm, hn⟩ ↦ hM (List.mem_filter.mpr ⟨hm, decide_eq_true hn⟩)
        simp [hnot]
      f_subset_hereditarily := fun M hM x hx ↦ by
        obtain ⟨hm, hn⟩ := List.mem_filter.mp hM
        have hn' : M ∈ N := of_decide_eq_true hn
        simp only [hm, hn', and_self, ↓reduceIte] at hx
        exact q.f_subset_hereditarily M hm x hx
      f_step := f_step_of_forall_mem (fun M ↦ if M ∈ q.models ∧ M ∈ N then q.f M else ∅)
        (q.models_chain.sublist List.filter_sublist) fun M hM Q hQ hMQ x hx ↦ by
          obtain ⟨hm, hn⟩ := List.mem_filter.mp hM
          have hn' : M ∈ N := of_decide_eq_true hn
          simp only [hm, hn', and_self, ↓reduceIte] at hx
          exact q.f_mem_of_mem hm (List.mem_of_mem_filter hQ) hMQ hx }

@[simp, grind =]
theorem FiniteAbrahamCond.mem_restrict_models_iff {q : FiniteAbrahamCond.{u}} {N M : ZFSet.{u}} :
    M ∈ (q.restrict N).models ↔ M ∈ q.models ∧ M ∈ N := by
  classical
  dsimp [FiniteAbrahamCond.restrict]
  simp

theorem FiniteAbrahamCond.restrict_f_of_mem {q : FiniteAbrahamCond.{u}} {N M : ZFSet.{u}}
    (hMq : M ∈ q.models) (hMN : M ∈ N) : (q.restrict N).f M = q.f M := by
  classical
  dsimp [FiniteAbrahamCond.restrict]
  simp [hMq, hMN]

theorem FiniteAbrahamCond.le_restrict_self (q : FiniteAbrahamCond.{u}) (N : ZFSet.{u}) :
    q ≤ q.restrict N := by
  refine ⟨fun M hM ↦ (FiniteAbrahamCond.mem_restrict_models_iff.mp hM).1, fun M hM ↦ ?_⟩
  obtain ⟨hMq, hMN⟩ := FiniteAbrahamCond.mem_restrict_models_iff.mp hM
  rw [q.restrict_f_of_mem hMq hMN]

/-- If $N \prec H(\lambda)$ (`ℵ₀ ≤ λ`) and $N \cap H(\omega_1) \in \mathcal{M}_q$, then
$q{\restriction}_N \in \mathbb{P} \cap N$. -/
theorem restrict_toZFSet_mem_inter {lam : Cardinal.{u}} (hlam0 : Cardinal.aleph0 ≤ lam)
    {N : ZFSet.{u}} (hN_elem : ZFSet.IsElemSubmodelIn lam N) {q : FiniteAbrahamCond.{u}}
    (hN'_mem : N ∩ ZFSet.hereditarilyLt (Cardinal.aleph 1) ∈ q.models) :
    (q.restrict N).toZFSet ∈ finiteAbrahamPoset.{u} ∩ N := by
  refine ZFSet.mem_inter.mpr ⟨mem_finiteAbrahamPoset_iff.mpr ⟨q.restrict N, rfl⟩,
    FiniteAbrahamCond.toZFSet_mem_of_isElemSubmodelIn hlam0 hN_elem
      (fun M hM ↦ (FiniteAbrahamCond.mem_restrict_models_iff.mp hM).2) (fun M hM x hx ↦ ?_)⟩
  obtain ⟨hMq, hMN⟩ := FiniteAbrahamCond.mem_restrict_models_iff.mp hM
  rw [q.restrict_f_of_mem hMq hMN] at hx
  have hMN' : M ∈ N ∩ ZFSet.hereditarilyLt (Cardinal.aleph 1) := ZFSet.mem_inter.mpr
    ⟨hMN, ZFSet.mem_hereditarilyLt_aleph_one_of_mem_countableElemSubmodels (q.models_mem M hMq)⟩
  exact (ZFSet.mem_inter.mp (q.f_mem_of_mem hMq hN'_mem hMN' hx)).1

/-- Amalgamation of `r ∈ P ∩ N` extending `q.restrict N` with `q` when
`N ∩ H(ω₁) ∈ q.models`. -/
theorem exists_common_extension_of_le_restrict {q r : FiniteAbrahamCond.{u}} {N : ZFSet.{u}}
    (hN'_mem : N ∩ ZFSet.hereditarilyLt (Cardinal.aleph 1) ∈ q.models)
    (hrN : r.toZFSet ∈ N) (hr_le : r ≤ q.restrict N) :
    ∃ s : FiniteAbrahamCond.{u}, s ≤ q ∧ s ≤ r ∧
      (∀ M, M ∈ s.models ↔ M ∈ r.models ∨ M ∈ q.models) ∧
      (∀ M ∈ r.models, s.f M = r.f M) ∧
      (∀ M, M ∈ q.models → M ∉ r.models → s.f M = q.f M) := by
  classical
  let N' : ZFSet.{u} := N ∩ ZFSet.hereditarilyLt (Cardinal.aleph 1)
  have hrN' : r.toZFSet ∈ N' := ZFSet.mem_inter.mpr ⟨hrN, r.toZFSet_mem_hereditarilyLt_aleph_one⟩
  obtain ⟨hrM_N', hrf_N'⟩ := r.mem_of_toZFSet_mem_of_isTransitive
    (ZFSet.isTransitive_of_mem_countableElemSubmodels (q.models_mem N' hN'_mem)) hrN'
  let tail := q.models.filter fun Q ↦ decide (Q ∉ N)
  have hN'_sub_tail : ∀ Q ∈ tail, ∀ z ∈ N', z ∈ Q := by
    intro Q hQt z hz
    obtain ⟨hQq, hQ_notN⟩ := List.mem_filter.mp hQt
    rcases trichotomy_of_pairwise_mem q.models_chain hQq hN'_mem with hQN' | rfl | hN'Q
    · exact False.elim (of_decide_eq_true hQ_notN (ZFSet.mem_inter.mp hQN').1)
    · exact hz
    · exact (ZFSet.isTransitive_of_mem_countableElemSubmodels (q.models_mem Q hQq)).mem_trans
        hz hN'Q
  have hr_lt_tail : ∀ M ∈ r.models, ∀ Q ∈ tail, M ∈ Q :=
    fun M hMr Q hQt ↦ hN'_sub_tail Q hQt M (hrM_N' M hMr)
  have hchain : (r.models ++ tail).Pairwise (· ∈ ·) := List.pairwise_append.mpr
    ⟨r.models_chain, q.models_chain.sublist List.filter_sublist, hr_lt_tail⟩
  have hmem_union : ∀ M, M ∈ r.models ++ tail ↔ M ∈ r.models ∨ M ∈ q.models := fun M ↦ by
    rw [List.mem_append]
    refine ⟨fun h ↦ h.imp_right List.mem_of_mem_filter, ?_⟩
    rintro (hMr | hMq)
    · exact Or.inl hMr
    · by_cases hMN : M ∈ N
      · exact Or.inl (hr_le.1 M (FiniteAbrahamCond.mem_restrict_models_iff.mpr ⟨hMq, hMN⟩))
      · exact Or.inr (List.mem_filter.mpr ⟨hMq, decide_eq_true hMN⟩)
  let s : FiniteAbrahamCond.{u} :=
    { models := r.models ++ tail
      f := fun M ↦ if M ∈ r.models then r.f M else q.f M
      models_mem := fun M hM ↦ by
        rcases List.mem_append.mp hM with hMr | hMt
        · exact r.models_mem M hMr
        · exact q.models_mem M (List.mem_of_mem_filter hMt)
      models_chain := hchain
      f_default := fun M hM ↦ by
        have hMr : M ∉ r.models := fun h ↦ hM ((hmem_union M).mpr (Or.inl h))
        have hMq : M ∉ q.models := fun h ↦ hM ((hmem_union M).mpr (Or.inr h))
        simp [hMr, q.f_default M hMq]
      f_subset_hereditarily := fun M hM x hx ↦ by
        split_ifs at hx with hMr
        · exact r.f_subset_hereditarily M hMr x hx
        · exact q.f_subset_hereditarily M (((hmem_union M).mp hM).resolve_left hMr) x hx
      f_step := f_step_of_forall_mem (fun M ↦ if M ∈ r.models then r.f M else q.f M) hchain
        fun A hA B hB hAB x hx ↦ by
          split_ifs at hx with hAr
          · rcases List.mem_append.mp hB with hBr | hBt
            · exact r.f_mem_of_mem hAr hBr hAB hx
            · exact hN'_sub_tail B hBt x (hrf_N' A hAr x hx)
          · have hAt : A ∈ tail := (List.mem_append.mp hA).resolve_left hAr
            rcases List.mem_append.mp hB with hBr | hBt
            · exact False.elim (zf_mem_asymm hAB (hr_lt_tail B hBr A hAt))
            · exact q.f_mem_of_mem
                (List.mem_of_mem_filter hAt) (List.mem_of_mem_filter hBt) hAB hx }
  refine ⟨s, ⟨fun M hMq ↦ (hmem_union M).mpr (Or.inr hMq), fun M hMq ↦ ?_⟩,
    ⟨fun M hMr ↦ (hmem_union M).mpr (Or.inl hMr), fun M hMr ↦ by simp [s, hMr]⟩,
    hmem_union, fun M hMr ↦ by simp [s, hMr], fun M _ hMr ↦ by simp [s, hMr]⟩
  by_cases hMr : M ∈ r.models
  · have hMN : M ∈ N := (ZFSet.mem_inter.mp (hrM_N' M hMr)).1
    have hsub := hr_le.2 M (FiniteAbrahamCond.mem_restrict_models_iff.mpr ⟨hMq, hMN⟩)
    rw [q.restrict_f_of_mem hMq hMN] at hsub
    simpa [s, hMr] using hsub
  · simp [s, hMr]

/-- The finite-condition Abraham forcing `(finiteAbrahamPoset, finiteAbrahamLe)` is strongly
proper. -/
theorem isZFStrongProper_finiteAbraham :
    ZFSet.IsZFStrongProper finiteAbrahamPoset.{u} finiteAbrahamLe.{u} := by
  rw [ZFSet.isZFStrongProper_iff]
  intro lam wo hlam
  have hlam1 : Cardinal.aleph 1 ≤ lam := (hlam.aleph_one_lt
    (Cardinal.aleph0_lt_aleph_one.le.trans
      aleph_one_le_card_transitiveClosure_finiteAbrahamPoset)).le
  obtain ⟨𝒞, h𝒞_club, h𝒞⟩ := ZFSet.exists_club_countable_isWOElemSubmodelIn_mem₂ hlam.1.pos wo
    hlam.mem_hereditarilyLt (hlam.prod_mem_hereditarilyLt isZFPreorder_finiteAbraham.1)
  refine ⟨𝒞, h𝒞_club, fun Z hZ ↦ ?_⟩
  obtain ⟨hN_cnt, hN_wo, hpSetN, hleSetN, _⟩ := h𝒞 Z hZ
  let N : ZFSet.{u} := ZFSet.range fun x : Z ↦ x.1.val
  have hN_elem : ZFSet.IsElemSubmodelIn lam N := hN_wo.isElemSubmodelIn
  let N' : ZFSet.{u} := N ∩ ZFSet.hereditarilyLt (Cardinal.aleph 1)
  have hN'_S : N' ∈ ZFSet.countableElemSubmodels :=
    ⟨(ZFSet.card_mono fun _ hz ↦ (ZFSet.mem_inter.mp hz).1).trans hN_cnt,
      hN_elem.hereditarilyLt_aleph_one_inter hlam1⟩
  refine ⟨hN_wo, hpSetN, hleSetN, fun p_zf hp_mem hp_in_N ↦ ?_⟩
  obtain ⟨p, rfl⟩ := mem_finiteAbrahamPoset_iff.mp hp_mem
  obtain ⟨hpM, hpf⟩ := p.mem_of_toZFSet_mem_of_isTransitive
    (ZFSet.isTransitive_of_mem_countableElemSubmodels hN'_S)
    (ZFSet.mem_inter.mpr ⟨hp_in_N, p.toZFSet_mem_hereditarilyLt_aleph_one⟩)
  let p' := p.snoc N' hN'_S hpM hpf
  refine ⟨p'.toZFSet, pair_toZFSet_mem_finiteAbrahamLe_iff.mpr (p.snoc_le N' hN'_S hpM hpf),
    ZFSet.isZFStrongGeneric_iff.mpr ⟨mem_finiteAbrahamPoset_iff.mpr ⟨p', rfl⟩, fun D hD ↦ ?_⟩⟩
  rw [ZFSet.isZFPredenseBelow_iff]
  intro q_zf hq_mem hqp'
  obtain ⟨q, rfl⟩ := mem_finiteAbrahamPoset_iff.mp hq_mem
  have hN'_in_q : N' ∈ q.models :=
    (pair_toZFSet_mem_finiteAbrahamLe_iff.mp hqp').1 N' (p.mem_snoc_self N' hN'_S hpM hpf)
  rw [ZFSet.isZFDenseOpen_iff] at hD
  obtain ⟨r_zf, hrD, hr_le_inter⟩ :=
    hD.2.1 (q.restrict N).toZFSet (restrict_toZFSet_mem_inter hlam.1.aleph0_le hN_elem hN'_in_q)
  obtain ⟨hr_mem, hr_in_N⟩ := ZFSet.mem_inter.mp (hD.1 hrD)
  obtain ⟨r, rfl⟩ := mem_finiteAbrahamPoset_iff.mp hr_mem
  obtain ⟨s, hsq, hsr, _⟩ := exists_common_extension_of_le_restrict hN'_in_q hr_in_N
    (pair_toZFSet_mem_finiteAbrahamLe_iff.mp (ZFSet.mem_inter.mp hr_le_inter).1)
  exact ⟨r.toZFSet, hrD, mem_finiteAbrahamPoset_iff.mpr ⟨r, rfl⟩,
    s.toZFSet, mem_finiteAbrahamPoset_iff.mpr ⟨s, rfl⟩,
    pair_toZFSet_mem_finiteAbrahamLe_iff.mpr hsq, pair_toZFSet_mem_finiteAbrahamLe_iff.mpr hsr⟩

/-- The finite-condition Abraham forcing `(finiteAbrahamPoset, finiteAbrahamLe)` is proper. -/
theorem isZFProper_finiteAbraham : ZFSet.IsZFProper finiteAbrahamPoset.{u} finiteAbrahamLe.{u} :=
  isZFStrongProper_finiteAbraham.isZFProper

end StrongProperness

/-! ### 5. Failure of $\omega$-Properness -/

section NotOmegaProper

private noncomputable def aboveDenseZFSet (β : Ordinal.{u}) : ZFSet.{u} :=
  finiteAbrahamPoset.{u}.sep fun x ↦
    ∃ hx : x ∈ finiteAbrahamPoset.{u},
      (⟨x, hx⟩ : ZFSet.ForcingCond finiteAbrahamPoset.{u} finiteAbrahamLe.{u}) ∈
        aboveDenseSet.{u} β

private lemma isZFDenseOpen_aboveDenseZFSet {β : Ordinal.{u}} (hβ : β < (Cardinal.aleph 1).ord) :
    ZFSet.IsZFDenseOpen finiteAbrahamPoset.{u} finiteAbrahamLe.{u} (aboveDenseZFSet.{u} β) :=
  ZFSet.isZFDenseOpen_sep_forcingCond (isDense_aboveDenseSet hβ) (isLowerSet_aboveDenseSet β)

private noncomputable def aboveDenseMap : ZFSet.{u} :=
  ZFSet.range fun β : Set.Iio (Cardinal.aleph 1).ord ↦
    ZFSet.pair β.1.toZFSet (aboveDenseZFSet.{u} β.1)

private lemma aboveDenseMap_mem_hereditarilyLt {lam : Cardinal.{u}}
    (hlam : ZFSet.IsLargeEnoughRegCard finiteAbrahamPoset.{u} lam) :
    aboveDenseMap.{u} ∈ ZFSet.hereditarilyLt lam := by
  have hω1H : (Cardinal.aleph 1).ord.toZFSet ∈ ZFSet.hereditarilyLt lam := by
    rw [ZFSet.mem_hereditarilyLt_iff, ZFSet.transitiveClosure_toZFSet, Ordinal.card_toZFSet,
      Cardinal.card_ord]
    exact hlam.aleph_one_lt (Cardinal.aleph0_lt_aleph_one.le.trans
      aleph_one_le_card_transitiveClosure_finiteAbrahamPoset)
  refine ZFSet.mem_hereditarilyLt_of_subset (fun w hw ↦ ?_)
    (ZFSet.prod_mem_hereditarilyLt hlam.1.aleph0_le hω1H hlam.powerset_mem_hereditarilyLt)
  obtain ⟨β, rfl⟩ := ZFSet.mem_range.mp hw
  exact ZFSet.pair_mem_prod.mpr
    ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr β.2, ZFSet.mem_powerset.mpr ZFSet.sep_subset⟩

private lemma aboveDenseZFSet_mem_of_mem {lam : Cardinal.{u}} (hlam0 : Cardinal.aleph0 ≤ lam)
    {M : ZFSet.{u}} (hM : ZFSet.IsElemSubmodelIn lam M) (hmap : aboveDenseMap.{u} ∈ M)
    (hpSetH : finiteAbrahamPoset.{u} ∈ ZFSet.hereditarilyLt lam)
    {β : Ordinal.{u}} (hβ : β < (Cardinal.aleph 1).ord) (hβM : β.toZFSet ∈ M) :
    aboveDenseZFSet.{u} β ∈ M := by
  have hyH : aboveDenseZFSet.{u} β ∈ ZFSet.hereditarilyLt lam :=
    ZFSet.mem_hereditarilyLt_of_subset ZFSet.sep_subset hpSetH
  let φ : Language.setTheory.BoundedFormula Empty (2 + 1) := ∃' (fIsPairB 0 2 3 ⊓ fMemB 3 1)
  refine hM.mem_of_unique_formula φ ![β.toZFSet, aboveDenseMap.{u}]
    (Fin.cases hβM (Fin.cases hmap fun i ↦ i.elim0)) hyH ?_ ?_
  · simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_fMemB]
    exact ⟨⟨ZFSet.pair β.toZFSet (aboveDenseZFSet.{u} β), ZFSet.mem_toSubstructure_iff.mpr
      (ZFSet.kuratowskiPair_mem_hereditarilyLt hlam0 (hM.1 hβM) hyH)⟩,
      by rw [realize_fIsPairB hlam0]; simp [Fin.snoc], ZFSet.mem_range.mpr ⟨⟨β, hβ⟩, rfl⟩⟩
  · intro y' hy'
    simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_fMemB] at hy'
    obtain ⟨w, hweq, hw_mem⟩ := hy'
    rw [realize_fIsPairB hlam0] at hweq
    simp only [Fin.snoc] at hweq hw_mem
    obtain ⟨γ, hγ_eq⟩ := ZFSet.mem_range.mp (hweq ▸ hw_mem)
    obtain ⟨hβγ, hy_eq⟩ := ZFSet.pair_injective hγ_eq
    obtain rfl : γ.1 = β := Ordinal.toZFSet_injective hβγ
    exact Subtype.ext hy_eq.symm

/-- The finite-condition Abraham forcing `(finiteAbrahamPoset, finiteAbrahamLe)` is not
$\omega$-proper. -/
theorem not_isZFAlphaProper_omega0 :
    ¬ ZFSet.IsZFAlphaProper finiteAbrahamPoset.{u} finiteAbrahamLe.{u} Ordinal.omega0 := by
  intro h_omega
  obtain ⟨hω_lt_ω1, h_proper⟩ := ZFSet.isZFAlphaProper_iff.mp h_omega
  obtain ⟨lam, hlam1, hlam⟩ :=
    ZFSet.exists_isLargeEnoughRegCard_ge finiteAbrahamPoset.{u} (Cardinal.aleph 1)
  let wo : ↥(ZFSet.hereditarilyLt lam) → ↥(ZFSet.hereditarilyLt lam) → Prop := WellOrderingRel
  let S : Set ZFSet.{u} := {finiteAbrahamPoset.{u}, finiteAbrahamLe.{u}, aboveDenseMap.{u}}
  obtain ⟨N, hN, hSN0⟩ := ZFSet.exists_isAlphaTower hlam.1 hlam1 wo hω_lt_ω1 (Set.to_countable S)
    (by rintro z (rfl | rfl | rfl)
        · exact hlam.mem_hereditarilyLt
        · exact hlam.prod_mem_hereditarilyLt isZFPreorder_finiteAbraham.1
        · exact aboveDenseMap_mem_hereditarilyLt hlam)
  have hN0_elem : ZFSet.IsElemSubmodelIn lam (N 0) := hN.isElemSubmodelIn bot_le
  have hempty_in_N0 : (FiniteAbrahamCond.empty : FiniteAbrahamCond.{u}).toZFSet ∈ N 0 := by
    rw [FiniteAbrahamCond.empty_toZFSet]
    exact hN0_elem.pair_mem hlam.1.aleph0_le
      (hN0_elem.empty_mem hlam.1.pos) (hN0_elem.empty_mem hlam.1.pos)
  obtain ⟨q_zf, _, hq_tower⟩ := h_proper lam wo inferInstance hlam N hN
    (hSN0 (Set.mem_insert _ _)) (hSN0 (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    (FiniteAbrahamCond.empty : FiniteAbrahamCond.{u}).toZFSet
    (mem_finiteAbrahamPoset_iff.mpr ⟨FiniteAbrahamCond.empty, rfl⟩) hempty_in_N0
  rw [ZFSet.isZFTowerGeneric_iff] at hq_tower
  obtain ⟨q, rfl⟩ := mem_finiteAbrahamPoset_iff.mp hq_tower.1
  have hmapN0 : aboveDenseMap.{u} ∈ N 0 :=
    hSN0 (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hq_forces_height : ∀ k : ℕ,
      Forcing.toRegularOpen q.toForcingCond ≤
        Forcing.BVSet.bvMem
          (Forcing.BVSet.checkZF (ZFSet.ordHeight (N (k : Ordinal.{u}))).toZFSet)
          finiteAbrahamClubName.{u} := fun k ↦ by
    have hk_le : (k : Ordinal.{u}) ≤ Ordinal.omega0 := (Ordinal.natCast_lt_omega0 k).le
    have hNk_elem := hN.isElemSubmodelIn hk_le
    have hNk'_S := hN.inter_mem_countableElemSubmodels hlam1 hk_le
    let δk := ZFSet.ordHeight (N (k : Ordinal.{u}))
    have hδk_eq : ZFSet.ordHeight
        (N (k : Ordinal.{u}) ∩ ZFSet.hereditarilyLt (Cardinal.aleph 1)) = δk :=
      ZFSet.ordHeight_inter_hereditarilyLt_aleph_one _
    have hδk_lt : δk < (Cardinal.aleph 1).ord := hδk_eq ▸ ZFSet.ordHeight_lt_omega_one hNk'_S
    have hδk_pos : (0 : Ordinal.{u}) < δk := Ordinal.omega0_pos.trans_le
      (hδk_eq ▸ ZFSet.omega0_le_ordHeight_of_mem_countableElemSubmodels hNk'_S)
    refine forces_mem_clubName_of_forces_limitPoint q.toForcingCond hδk_lt ?_
    have hstep : ∀ β : Set.Iio δk,
        Forcing.toRegularOpen q.toForcingCond ≤
          ⨆ α : {α : Set.Iio δk // β.1 < α.1},
            Forcing.BVSet.bvMem (Forcing.BVSet.checkZF α.1.1.toZFSet)
              finiteAbrahamClubName.{u} := fun β ↦ by
      have hβ_lt_ω1 := β.2.trans hδk_lt
      have hDβ_in_Nk := aboveDenseZFSet_mem_of_mem hlam.1.aleph0_le hNk_elem
        (hN.subset_of_le hlam1 bot_le hk_le hmapN0) hlam.mem_hereditarilyLt hβ_lt_ω1
        ((ZFSet.lt_ordHeight_iff_of_isElemSubmodelIn hlam1 hNk_elem (hN.countable _ hk_le)).mp
          β.2).2
      have hpred : Forcing.IsPredenseBelow q.toForcingCond
          {s : ZFSet.ForcingCond finiteAbrahamPoset.{u} finiteAbrahamLe.{u} |
            s.val ∈ aboveDenseZFSet.{u} β.1 ∩ N (k : Ordinal.{u})} :=
        (ZFSet.isZFPredenseBelow_iff_forcingCond (q := q.toForcingCond)).mp
          ((ZFSet.isZFGenericCond_iff.mp (hq_tower.2 _ hk_le)).2 _ hDβ_in_Nk
            (isZFDenseOpen_aboveDenseZFSet hβ_lt_ω1))
      rw [Forcing.isPredenseBelow_iff_toRegularOpen_le_biSup] at hpred
      refine hpred.trans (iSup₂_le fun s hs ↦ ?_)
      obtain ⟨hsD, hsNk⟩ := ZFSet.mem_inter.mp hs
      obtain ⟨_, _, c, hc_eq, M, hMc, hβM⟩ := ZFSet.mem_sep.mp hsD
      have hcs : c.toZFSet = s.val := congrArg ZFSet.ForcingCond.val hc_eq
      have hc_in_Nk' : c.toZFSet ∈
          N (k : Ordinal.{u}) ∩ ZFSet.hereditarilyLt (Cardinal.aleph 1) :=
        ZFSet.mem_inter.mpr ⟨hcs.symm ▸ hsNk, c.toZFSet_mem_hereditarilyLt_aleph_one⟩
      have hM_in_Nk' := (c.mem_of_toZFSet_mem_of_isTransitive
        (ZFSet.isTransitive_of_mem_countableElemSubmodels hNk'_S) hc_in_Nk').1 M hMc
      have hM_lt_δk : ZFSet.ordHeight M < δk :=
        hδk_eq ▸ ZFSet.ordHeight_lt_of_mem_countableElemSubmodels (c.models_mem M hMc)
          hNk'_S hM_in_Nk'
      have hs_eq : s = c.toForcingCond := ZFSet.ForcingCond.ext_val hcs.symm
      rw [hs_eq]
      exact (toRegularOpen_le_bvMem_clubName_of_mem_models hMc).trans
        (le_iSup (fun α : {α : Set.Iio δk // β.1 < α.1} ↦
          Forcing.BVSet.bvMem (Forcing.BVSet.checkZF α.1.1.toZFSet)
            finiteAbrahamClubName.{u}) ⟨⟨ZFSet.ordHeight M, hM_lt_δk⟩, hβM⟩)
    rw [bvIsLimitPointOfClub_def]
    refine le_inf ?_ (le_iInf hstep)
    exact (hstep ⟨0, hδk_pos⟩).trans (iSup_le fun α ↦
      le_iSup (fun γ : Set.Iio δk ↦
        Forcing.BVSet.bvMem (Forcing.BVSet.checkZF γ.1.toZFSet) finiteAbrahamClubName.{u}) α.1)
  have hδ0_lt := ZFSet.ordHeight_lt_omega_one_of_card_le (hN.countable 0 bot_le)
  have hδω_lt := ZFSet.ordHeight_lt_omega_one_of_card_le (hN.countable Ordinal.omega0 le_rfl)
  obtain ⟨_, q₀, hq₀q, M₀, hM₀, hM₀_eq⟩ := exists_le_witness_of_toRegularOpen_le_iSup
    (α := fun _ : Unit ↦ ⟨ZFSet.ordHeight (N 0), hδ0_lt⟩) q (by simpa using hq_forces_height 0)
  have hM₀_lt_δω : ZFSet.ordHeight M₀ < ZFSet.ordHeight (N Ordinal.omega0) := by
    rw [hM₀_eq]; simpa using hN.ordHeight_strictMono hlam1 Ordinal.omega0_pos le_rfl
  obtain ⟨q', hq'q₀, M₁, hM₁, hδω_lt_M₁⟩ := exists_le_ordHeight_gt q₀ hδω_lt
  obtain ⟨i, hi, hi_lt_δω, hδω_le_i1⟩ := exists_index_ordHeight_straddle q'
    ⟨M₀, hq'q₀.1 M₀ hM₀, hM₀_lt_δω⟩ ⟨M₁, hM₁, hδω_lt_M₁.le⟩
  rw [hN.ordHeight_limit le_rfl Ordinal.isSuccLimit_omega0] at hi_lt_δω
  have : Nonempty (Set.Iio Ordinal.omega0) := ⟨⟨0, Ordinal.omega0_pos⟩⟩
  obtain ⟨ζ, hi_lt_ζ⟩ := (lt_ciSup_iff Ordinal.bddAbove_of_small).mp hi_lt_δω
  obtain ⟨n, hn_eq⟩ := Ordinal.lt_omega0.mp ζ.2
  let m : ℕ := n + 1
  have hnm := hN.ordHeight_strictMono hlam1
    (Nat.cast_lt.mpr (Nat.lt_succ_self n)) (Ordinal.natCast_lt_omega0 m).le
  have hm_m1 := hN.ordHeight_strictMono hlam1
    (Nat.cast_lt.mpr (Nat.lt_succ_self m)) (Ordinal.natCast_lt_omega0 (m + 1)).le
  have hm1_δω := hN.ordHeight_strictMono hlam1 (Ordinal.natCast_lt_omega0 (m + 1)) le_rfl
  let ξ : Ordinal.{u} := ZFSet.ordHeight (N (m : Ordinal.{u})) + 1
  have hξ_lt_i1 : ξ < ZFSet.ordHeight (q'.models[i + 1]'hi) :=
    ((Order.add_one_le_of_lt hm_m1).trans_lt hm1_δω).trans_le hδω_le_i1
  have hξ_mem := (ZFSet.lt_ordHeight_iff_of_mem_countableElemSubmodels
    (q'.models_mem _ (List.getElem_mem hi))).mp hξ_lt_i1
  let q'' := q'.insertConstraint i hi ξ.toZFSet hξ_mem
  have hq''q : q'' ≤ q := (q'.insertConstraint_le i hi ξ.toZFSet hξ_mem).trans (hq'q₀.trans hq₀q)
  have hδm_lt := ZFSet.ordHeight_lt_omega_one_of_card_le
    (hN.countable (m : Ordinal.{u}) (Ordinal.natCast_lt_omega0 m).le)
  obtain ⟨_, r, hrq'', Q, hQr, hQ_eq⟩ := exists_le_witness_of_toRegularOpen_le_iSup
    (α := fun _ : Unit ↦ ⟨ZFSet.ordHeight (N (m : Ordinal.{u})), hδm_lt⟩) q''
    (by simpa using (Forcing.toRegularOpen.monotone
      (finiteAbrahamOrderIso.monotone hq''q)).trans (hq_forces_height m))
  dsimp only at hQ_eq
  rcases ordHeight_le_or_lt_of_le_insertConstraint q' i hi hξ_lt_i1 hrq'' hQr with hle | hgt
  · exact (not_le_of_gt ((hn_eq ▸ hi_lt_ζ).trans hnm)) (hQ_eq ▸ hle)
  · exact (not_lt_of_ge (Order.lt_add_one_iff.mpr le_rfl).le) (hQ_eq ▸ hgt)

/-- Every $M \in \mathcal{S}$ lies in $H(\omega_1)$ and therefore cannot contain
`finiteAbrahamPoset` as an element. -/
theorem finiteAbrahamPoset_notMem_of_mem_countableElemSubmodels {M : ZFSet.{u}}
    (hM : M ∈ ZFSet.countableElemSubmodels) : finiteAbrahamPoset.{u} ∉ M :=
  fun hmem ↦ finiteAbrahamPoset_notMem_hereditarilyLt_aleph_one (hM.2.1 hmem)

/-- No `ZFSet.IsAlphaTower lam wo α N` ($\aleph_1 \le \lambda$) with `finiteAbrahamPoset ∈ N 0`
consists of elements of $\mathcal{S}$ (`ZFSet.countableElemSubmodels`). -/
theorem alphaTower_notMem_countableElemSubmodels_of_finiteAbrahamPoset_mem
    {lam : Cardinal.{u}} (hlam1 : Cardinal.aleph 1 ≤ lam)
    {wo : ↥(ZFSet.hereditarilyLt lam) → ↥(ZFSet.hereditarilyLt lam) → Prop}
    {α : Ordinal.{u}} {N : Ordinal.{u} → ZFSet.{u}} (hN : ZFSet.IsAlphaTower lam wo α N)
    (hpN : finiteAbrahamPoset.{u} ∈ N 0) {ζ : Ordinal.{u}} (hζ : ζ ≤ α) :
    N ζ ∉ ZFSet.countableElemSubmodels :=
  fun hS ↦ finiteAbrahamPoset_notMem_of_mem_countableElemSubmodels hS
    (hN.subset_of_le hlam1 bot_le hζ hpN)

end NotOmegaProper

end Papers.arxiv_2409_09697
