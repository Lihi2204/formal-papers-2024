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

public import Papers.arxiv_2409_09697.GeneralAbrahamDefs
public import Papers.arxiv_2409_09697.GeneralAbrahamTower

import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Condition Concatenation and Master $\beta$-Tower Extensions in $\mathbb{P}[\alpha]$

This module formalizes end-concatenation of `GeneralAbrahamCond α` conditions and the
construction of the master extension $p' \le p$ along a $\beta$-tower $\mathcal{N}$
($\beta < \alpha$) from `arXiv:2409.09697v1`:

1. **Condition concatenation (`GeneralAbrahamCond.concat`)**: appending a continuous
   $\in$-increasing $\tau$-sequence of countable elementary submodels `T` with finite side
   conditions `S` and witness index set `W` onto an existing condition `p` with
   `p.toZFSet ∈ T 0`.
2. **Master tower extension (`towerExtension`, `alphaTowerExtension`)**: extending any
   $p \in \mathbb{P}[\alpha] \cap N_0$ along a $\beta$-tower $\mathcal{N} = \langle N_\zeta :
   \zeta \le \beta \rangle$ ($\beta < \alpha$) by appending $N_\zeta \cap H(\omega_1)$ with
   singleton side conditions $\{(\delta_{N_\zeta} + 1).\text{toZFSet}\}$ and non-limit witnesses.

## Source correspondence

* `main.tex`, Section 3 (construction of $p'$ and proof that
  $p' \in \mathbb{P}[\alpha]$, lines 247–264).

## Formalization notes

* **Infinite additively indecomposable ordinals (`main.tex:82, 96, 99, 205–207, 231–232`)**: uses
  `IsInfAddIndecomposableCountable α` ($\omega \le \alpha$); see `GeneralAbrahamProper.lean` for
  $\alpha = 0, 1$ counterexamples.
* **Singleton side conditions (`main.tex:252`)**: `main.tex` sets
  $f_{p'}(N_\zeta) = \delta_{N_\zeta} + 1$, which is an infinite countable ordinal (proved in
  `not_finite_ordHeight_add_one_of_mem_countableElemSubmodels` /
  `not_finite_ordHeight_add_one_of_isAlphaTower`); `towerExtension` uses the singleton
  $\{(\delta_{M_\zeta} + 1).\text{toZFSet}\}$.
* **Top index of concatenation (`main.tex:261`)**: `main.tex` gives $\mathcal{M}_{p'}$ top
  index/length $\gamma_p + \beta$, whereas `M^{p'}_{\gamma_p + 1 + \zeta} = N_\zeta` gives top
  index $\gamma_p + 1 + \beta \ne \gamma_p + \beta$ for all $\beta < \omega$
  (`alphaTowerExtension_len_ne_add_of_lt_omega0`).
* **Ambient tower universe (`main.tex:248, 250`)**: `alphaTowerExtension` takes an `IsAlphaTower`
  over $H(\lambda)$ ($\aleph_1 \le \lambda$) and appends $N_\zeta \cap H(\omega_1) \in
  \mathcal{S}$. See `Papers/arxiv_2409_09697/README.md`.
-/

public section

universe u

open scoped Cardinal Ordinal ZFSet

namespace Papers.arxiv_2409_09697

open FirstOrder FirstOrder.Language

private lemma isSuccLimit_sub_of_lt {a δ : Ordinal.{u}} (hlim : Order.IsSuccLimit δ)
    (ha : a < δ) : Order.IsSuccLimit (δ - a) := by
  have hc : a + (δ - a) = δ := Ordinal.add_sub_cancel_of_le ha.le
  rcases Ordinal.zero_or_succ_or_isSuccLimit (δ - a) with h0 | ⟨θ, hθ⟩ | hsub
  · exact absurd (add_zero a ▸ h0 ▸ hc) ha.ne
  · rw [Order.succ_eq_add_one] at hθ; rw [← hθ, ← add_assoc, ← Order.succ_eq_add_one] at hc
    exact absurd (hc ▸ hlim) (Order.not_isSuccLimit_succ _)
  · exact hsub

private lemma not_add_one_add_le (a b : Ordinal.{u}) : ¬ a + 1 + b ≤ a :=
  not_le_of_gt ((Order.lt_add_one_iff.mpr le_rfl).trans_le le_self_add)

private lemma ord_toZFSet_mem_H {κ : Cardinal.{u}} {η : Ordinal.{u}} (hη : η < κ.ord) :
    η.toZFSet ∈ H_ κ := by
  rw [ZFSet.mem_hereditarilyLt_iff, ZFSet.transitiveClosure_toZFSet, Ordinal.card_toZFSet]
  exact Cardinal.lt_ord.mp hη

private lemma mem_of_pair_mem_of_isTransitive {N x y : ZFSet.{u}} (htr : N.IsTransitive)
    (hp : ZFSet.pair x y ∈ N) : x ∈ N ∧ y ∈ N :=
  ⟨htr.mem_trans (ZFSet.mem_singleton.mpr rfl)
    (htr.mem_trans (ZFSet.mem_insert_iff.mpr (.inl rfl)) hp),
   htr.mem_trans (ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl)))
    (htr.mem_trans (ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl))) hp)⟩

private lemma mem_of_zfTriple_mem_of_isTransitive {N a b c : ZFSet.{u}} (htr : N.IsTransitive)
    (ht : zfTriple a b c ∈ N) : a ∈ N ∧ b ∈ N ∧ c ∈ N :=
  let ⟨ha, hbc⟩ := mem_of_pair_mem_of_isTransitive htr (zfTriple_def a b c ▸ ht)
  ⟨ha, mem_of_pair_mem_of_isTransitive htr hbc⟩

private def fMemE {n : ℕ} (i j : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  setTheory.memSymb.boundedFormula₂ (Term.var (Sum.inr i)) (Term.var (Sum.inr j))

private lemma realize_fMemE_H {κ : Cardinal.{u}} (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i j : Fin n) :
    (fMemE i j).Realize v xs ↔ (xs i).1 ∈ (xs j).1 := by
  simp only [fMemE, BoundedFormula.realize_rel₂]; rfl

private lemma elemSubmodel_union_mem {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ) {N : ZFSet.{u}}
    (hN : ZFSet.IsElemSubmodelIn κ N) {x y : ZFSet.{u}} (hx : x ∈ N) (hy : y ∈ N) :
    x ∪ y ∈ N := by
  have htr := (ZFSet.isTransitive_hereditarilyLt κ).isTransitiveClass
  let φ : Language.setTheory.BoundedFormula Empty (2 + 1) :=
    ∀' (fMemE (Fin.last 3) 2 ⇔ (fMemE (Fin.last 3) 0 ⊔ fMemE (Fin.last 3) 1))
  refine hN.mem_of_unique_formula φ ![x, y] (Fin.cases hx (Fin.cases hy fun i ↦ i.elim0))
    (ZFSet.union_mem_hereditarilyLt hκ (hN.1 hx) (hN.1 hy)) ?_ fun z hz ↦ ?_
  · simp only [φ, BoundedFormula.realize_all, BoundedFormula.realize_iff,
      BoundedFormula.realize_sup, realize_fMemE_H, Fin.snoc_last]
    exact fun _ ↦ ZFSet.mem_union
  · simp only [φ, BoundedFormula.realize_all, BoundedFormula.realize_iff,
      BoundedFormula.realize_sup, realize_fMemE_H, Fin.snoc_last] at hz
    refine Subtype.ext (ZFSet.ext fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩)
    · rw [ZFSet.mem_union]
      exact (hz ⟨w, ZFSet.mem_toSubstructure_iff.mpr
        (htr.mem_of_mem (ZFSet.mem_toSubstructure_iff.mp z.2) hw)⟩).1 hw
    · rw [ZFSet.mem_union] at hw
      exact (hz ⟨w, ZFSet.mem_toSubstructure_iff.mpr
        (hw.elim (fun h ↦ htr.mem_of_mem (hN.1 hx) h)
          (fun h ↦ htr.mem_of_mem (hN.1 hy) h))⟩).2 hw

private lemma zfTriple_mem_elem {N a b c : ZFSet.{u}}
    (hN : ZFSet.IsElemSubmodelIn (Cardinal.aleph 1) N) (ha : a ∈ N) (hb : b ∈ N) (hc : c ∈ N) :
    zfTriple a b c ∈ N :=
  let h0 := Cardinal.aleph0_lt_aleph_one.le
  zfTriple_def a b c ▸ hN.pair_mem h0 ha (hN.pair_mem h0 hb hc)

private noncomputable def concatSeq (γ τ : Ordinal.{u})
    (f g : Ordinal.{u} → ZFSet.{u}) (ξ : Ordinal.{u}) : ZFSet.{u} :=
  if ξ ≤ γ then f ξ else if ξ ≤ γ + 1 + τ then g (ξ - (γ + 1)) else ∅

private lemma split_add_one_add {γ τ θ : Ordinal.{u}} (hθ : θ ≤ γ + 1 + τ) :
    θ ≤ γ ∨ ∃ ν ≤ τ, θ = γ + 1 + ν :=
  (le_or_gt θ γ).elim .inl fun hgt ↦
    let ha := Order.add_one_le_of_lt hgt
    .inr ⟨θ - (γ + 1), (add_le_add_iff_left _).mp ((Ordinal.add_sub_cancel_of_le ha).symm ▸ hθ),
      (Ordinal.add_sub_cancel_of_le ha).symm⟩

private lemma concatSeq_of_le {γ τ : Ordinal.{u}} {f g : Ordinal.{u} → ZFSet.{u}}
    {ξ : Ordinal.{u}} (hξ : ξ ≤ γ) : concatSeq γ τ f g ξ = f ξ :=
  ite_eq_left_iff.mpr fun h ↦ absurd hξ h

private lemma concatSeq_add {γ τ : Ordinal.{u}} {f g : Ordinal.{u} → ZFSet.{u}}
    {η : Ordinal.{u}} (hη : η ≤ τ) : concatSeq γ τ f g (γ + 1 + η) = g η := by
  dsimp [concatSeq]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_add_one_add_le γ η),
    ite_eq_left_iff.mpr fun h ↦ absurd ((add_le_add_iff_left (γ + 1)).mpr hη) h,
    Ordinal.add_sub_cancel]

private lemma concatSeq_gt {γ τ : Ordinal.{u}} {f g : Ordinal.{u} → ZFSet.{u}}
    {ξ : Ordinal.{u}} (hξ : γ + 1 + τ < ξ) : concatSeq γ τ f g ξ = ∅ := by
  dsimp [concatSeq]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h
    (not_le_of_gt (lt_trans (lt_of_lt_of_le (Order.lt_add_one_iff.mpr le_rfl) le_self_add) hξ)),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hξ)]

namespace GeneralAbrahamCond

/-- Propagate transitive-set membership of `p.toZFSet` to the components of `p`. -/
theorem mem_of_toZFSet_mem_of_isTransitive {α : Ordinal.{u}} (p : GeneralAbrahamCond α)
    {M : ZFSet.{u}} (htr : M.IsTransitive) (hp : p.toZFSet ∈ M) :
    p.modelsSet ∈ M ∧ p.sideGraph ∈ M ∧ p.witnessSet ∈ M ∧
      (∀ ξ ≤ p.len, p.models ξ ∈ M) ∧ (∀ ξ ≤ p.len, p.side ξ ∈ M) :=
  let ⟨hM, hF, hW⟩ := mem_of_zfTriple_mem_of_isTransitive htr (p.toZFSet_def ▸ hp)
  ⟨hM, hF, hW, fun ξ hξ ↦ htr.mem_trans (p.mem_modelsSet_iff.mpr ⟨ξ, hξ, rfl⟩) hM, fun ξ hξ ↦
    (mem_of_pair_mem_of_isTransitive htr
      (htr.mem_trans (p.mem_sideGraph_iff.mpr ⟨ξ, hξ, rfl⟩) hF)).2⟩

/-- When `p.modelsSet ⊆ M`, restricting `p` to `M` recovers `p.toZFSet`. -/
theorem restrictZF_eq_toZFSet_of_subset {α : Ordinal.{u}} (p : GeneralAbrahamCond α)
    {M : ZFSet.{u}} (hsub : p.modelsSet ⊆ M) : p.restrictZF M = p.toZFSet := by
  have hM : p.modelsSet ∩ M = p.modelsSet := ZFSet.ext fun z ↦
    ⟨fun hz ↦ (ZFSet.mem_inter.mp hz).1, fun hz ↦ ZFSet.mem_inter.mpr ⟨hz, hsub hz⟩⟩
  have hW : p.witnessSet ∩ M = p.witnessSet := ZFSet.ext fun z ↦
    ⟨fun hz ↦ (ZFSet.mem_inter.mp hz).1,
      fun hz ↦ ZFSet.mem_inter.mpr ⟨hz, hsub (p.witnessSet_subset_modelsSet hz)⟩⟩
  have hF : ZFSet.zfRestrict p.sideGraph (p.modelsSet ∩ M) = p.sideGraph := by
    rw [hM]; exact ZFSet.ext fun z ↦ ZFSet.mem_zfRestrict_iff.trans ⟨fun ⟨hz, _⟩ ↦ hz, fun hz ↦
      let ⟨θ, hθ, h⟩ := p.mem_sideGraph_iff.mp hz
      ⟨hz, p.models θ, p.mem_modelsSet_iff.mpr ⟨θ, hθ, rfl⟩, p.side θ, h.symm⟩⟩
  rw [p.restrictZF_def, hF, hM, hW, p.toZFSet_def]

/-- Concatenated model sequence for `p` followed by a $\tau$-indexed tail `T`. -/
noncomputable def concatModels {α : Ordinal.{u}} (p : GeneralAbrahamCond α) (τ : Ordinal.{u})
    (T : Ordinal.{u} → ZFSet.{u}) (ξ : Ordinal.{u}) : ZFSet.{u} :=
  concatSeq p.len τ p.models T ξ

/-- Concatenated side-condition sequence for `p` followed by a $\tau$-indexed tail `S`. -/
noncomputable def concatSide {α : Ordinal.{u}} (p : GeneralAbrahamCond α) (τ : Ordinal.{u})
    (S : Ordinal.{u} → ZFSet.{u}) (ξ : Ordinal.{u}) : ZFSet.{u} :=
  concatSeq p.len τ p.side S ξ

/-- Concatenated witness index set for `p` followed by shifted indices from `W`. -/
def concatWitness {α : Ordinal.{u}} (p : GeneralAbrahamCond α) (W : Set Ordinal.{u}) :
    Set Ordinal.{u} :=
  {ξ | ξ ∈ p.witness ∨ ∃ η ∈ W, ξ = p.len + 1 + η}

/-- Characterization of membership in `p.concatWitness W`. -/
@[simp, grind =]
theorem mem_concatWitness_iff {α : Ordinal.{u}} {p : GeneralAbrahamCond α}
    {W : Set Ordinal.{u}} {ξ : Ordinal.{u}} :
    ξ ∈ p.concatWitness W ↔ ξ ∈ p.witness ∨ ∃ η ∈ W, ξ = p.len + 1 + η := by rfl

/-- Initial models of `concatModels` agree with `p.models` on $[0, \gamma_p]$. -/
theorem concatModels_of_le {α : Ordinal.{u}} (p : GeneralAbrahamCond α) {τ : Ordinal.{u}}
    {T : Ordinal.{u} → ZFSet.{u}} {ξ : Ordinal.{u}} (hξ : ξ ≤ p.len) :
    p.concatModels τ T ξ = p.models ξ := concatSeq_of_le hξ

/-- Tail models of `concatModels` at $\gamma_p + 1 + \eta$ ($\eta \le \tau$). -/
@[simp, grind =]
theorem concatModels_add {α : Ordinal.{u}} (p : GeneralAbrahamCond α) {τ : Ordinal.{u}}
    {T : Ordinal.{u} → ZFSet.{u}} {η : Ordinal.{u}} (hη : η ≤ τ) :
    p.concatModels τ T (p.len + 1 + η) = T η := concatSeq_add hη

/-- Initial side conditions of `concatSide` agree with `p.side` on $[0, \gamma_p]$. -/
theorem concatSide_of_le {α : Ordinal.{u}} (p : GeneralAbrahamCond α) {τ : Ordinal.{u}}
    {S : Ordinal.{u} → ZFSet.{u}} {ξ : Ordinal.{u}} (hξ : ξ ≤ p.len) :
    p.concatSide τ S ξ = p.side ξ := concatSeq_of_le hξ

/-- Tail side conditions of `concatSide` at $\gamma_p + 1 + \eta$ ($\eta \le \tau$). -/
@[simp, grind =]
theorem concatSide_add {α : Ordinal.{u}} (p : GeneralAbrahamCond α) {τ : Ordinal.{u}}
    {S : Ordinal.{u} → ZFSet.{u}} {η : Ordinal.{u}} (hη : η ≤ τ) :
    p.concatSide τ S (p.len + 1 + η) = S η := concatSeq_add hη

end GeneralAbrahamCond

/-- Rewriting `rawRestrictZF` to a `zfTriple` by matching its three restricted components. -/
theorem rawRestrictZF_eq_zfTriple {γ : Ordinal.{u}} {M S : Ordinal.{u} → ZFSet.{u}}
    {W : Set Ordinal.{u}} {Q M₀ F₀ W₀ : ZFSet.{u}}
    (hM : (ZFSet.range fun θ : Set.Iic γ ↦ M θ.1) ∩ Q = M₀)
    (hF : ZFSet.zfRestrict
      (ZFSet.range fun θ : Set.Iic γ ↦ ZFSet.pair (M θ.1) (S θ.1)) M₀ = F₀)
    (hW : ((ZFSet.range fun θ : Set.Iic γ ↦ M θ.1).sep
      fun z ↦ ∃ θ ∈ W, θ ≤ γ ∧ M θ = z) ∩ Q = W₀) :
    rawRestrictZF γ M S W Q = zfTriple M₀ F₀ W₀ := by
  rw [rawRestrictZF_def, hM, hF, hW]

private lemma concatModels_range_mem {α : Ordinal.{u}} (p : GeneralAbrahamCond α)
    {τ : Ordinal.{u}} (T : Ordinal.{u} → ZFSet.{u}) (z : ZFSet.{u}) :
    z ∈ (ZFSet.range fun θ : Set.Iic (p.len + 1 + τ) ↦ p.concatModels τ T θ.1) ↔
      z ∈ p.modelsSet ∨ ∃ ν ≤ τ, T ν = z := by
  rw [ZFSet.mem_range, p.mem_modelsSet_iff]
  exact ⟨fun ⟨⟨θ, hθ⟩, hz⟩ ↦ (split_add_one_add hθ).elim
      (fun h ↦ .inl ⟨θ, h, (p.concatModels_of_le h).symm.trans hz⟩)
      fun ⟨ν, hν, h⟩ ↦ .inr ⟨ν, hν, (p.concatModels_add (T := T) hν).symm.trans
        ((congrArg (p.concatModels τ T) h.symm).trans hz)⟩,
    fun h ↦ h.elim (fun ⟨θ, hθ, h⟩ ↦ ⟨⟨θ, hθ.trans
        ((Order.lt_add_one_iff.mpr le_rfl).le.trans le_self_add)⟩,
        (p.concatModels_of_le hθ).trans h⟩)
      fun ⟨ν, hν, h⟩ ↦ ⟨⟨p.len + 1 + ν, (add_le_add_iff_left _).mpr hν⟩,
        (p.concatModels_add hν).trans h⟩⟩

private lemma concatSide_pair_mem {α : Ordinal.{u}} (p : GeneralAbrahamCond α)
    {τ : Ordinal.{u}} (T S : Ordinal.{u} → ZFSet.{u}) (z : ZFSet.{u}) :
    z ∈ (ZFSet.range fun θ : Set.Iic (p.len + 1 + τ) ↦
        ZFSet.pair (p.concatModels τ T θ.1) (p.concatSide τ S θ.1)) ↔
      z ∈ p.sideGraph ∨ ∃ ν ≤ τ, ZFSet.pair (T ν) (S ν) = z := by
  rw [ZFSet.mem_range, p.mem_sideGraph_iff]
  exact ⟨fun ⟨⟨θ, hθ⟩, hz⟩ ↦ (split_add_one_add hθ).elim
      (fun h ↦ .inl ⟨θ, h, (congrArg₂ ZFSet.pair (p.concatModels_of_le (T := T) h)
        (p.concatSide_of_le (S := S) h)).symm.trans hz⟩)
      fun ⟨ν, hν, h⟩ ↦ .inr ⟨ν, hν, (congrArg₂ ZFSet.pair (p.concatModels_add (T := T) hν)
        (p.concatSide_add (S := S) hν)).symm.trans ((congrArg (fun ξ ↦
          ZFSet.pair (p.concatModels τ T ξ) (p.concatSide τ S ξ)) h.symm).trans hz)⟩,
    fun h ↦ h.elim (fun ⟨θ, hθ, h⟩ ↦ ⟨⟨θ, hθ.trans
        ((Order.lt_add_one_iff.mpr le_rfl).le.trans le_self_add)⟩,
        (congrArg₂ ZFSet.pair (p.concatModels_of_le hθ) (p.concatSide_of_le hθ)).trans h⟩)
      fun ⟨ν, hν, h⟩ ↦ ⟨⟨p.len + 1 + ν, (add_le_add_iff_left _).mpr hν⟩,
        (congrArg₂ ZFSet.pair (p.concatModels_add hν) (p.concatSide_add hν)).trans h⟩⟩

private lemma concatWitness_mem {α : Ordinal.{u}} (p : GeneralAbrahamCond α)
    {τ : Ordinal.{u}} (T : Ordinal.{u} → ZFSet.{u}) (W : Set Ordinal.{u}) (hW_sub : W ⊆ Set.Iic τ)
    (z : ZFSet.{u}) :
    z ∈ ((ZFSet.range fun θ : Set.Iic (p.len + 1 + τ) ↦ p.concatModels τ T θ.1).sep
      fun z ↦ ∃ θ ∈ p.concatWitness W, θ ≤ p.len + 1 + τ ∧ p.concatModels τ T θ = z) ↔
      z ∈ p.witnessSet ∨ ∃ ν ∈ W, T ν = z := by
  rw [ZFSet.mem_sep, p.mem_witnessSet_iff]
  exact ⟨fun ⟨_, θ, hθw, _, hz⟩ ↦ hθw.elim
      (fun hp' ↦ .inl ⟨θ, hp', (p.concatModels_of_le (p.witness_subset hp')).symm.trans hz⟩)
      fun ⟨ν, hνW, h⟩ ↦ .inr ⟨ν, hνW, (p.concatModels_add (hW_sub hνW)).symm.trans (h ▸ hz)⟩,
    fun h ↦ h.elim (fun ⟨θ, hθp, h⟩ ↦ let hle' := p.witness_subset hθp
      ⟨(concatModels_range_mem p T _).mpr (.inl (p.mem_modelsSet_iff.mpr ⟨θ, hle', h⟩)), θ,
        .inl hθp, hle'.trans ((Order.lt_add_one_iff.mpr le_rfl).le.trans le_self_add),
        (p.concatModels_of_le hle').trans h⟩)
      fun ⟨ν, hνW, h⟩ ↦ ⟨(concatModels_range_mem p T _).mpr (.inr ⟨ν, hW_sub hνW, h⟩),
        p.len + 1 + ν, .inr ⟨ν, hνW, rfl⟩, (add_le_add_iff_left _).mpr (hW_sub hνW),
        (p.concatModels_add (hW_sub hνW)).trans h⟩⟩

/-- ZFC restriction identity for concatenated sequences in terms of three component predicates. -/
theorem rawRestrictZF_concat_eq {α : Ordinal.{u}} (p : GeneralAbrahamCond α)
    {τ : Ordinal.{u}} (T S : Ordinal.{u} → ZFSet.{u}) (W : Set Ordinal.{u})
    (hW_sub : W ⊆ Set.Iic τ) {Q M₀ F₀ W₀ : ZFSet.{u}}
    (hM : ∀ z, ((z ∈ p.modelsSet ∨ ∃ ν ≤ τ, T ν = z) ∧ z ∈ Q) ↔ z ∈ M₀)
    (hF : ∀ z, ((z ∈ p.sideGraph ∨ ∃ ν ≤ τ, ZFSet.pair (T ν) (S ν) = z) ∧
      ∃ x ∈ M₀, ∃ y, z = ZFSet.pair x y) ↔ z ∈ F₀)
    (hW : ∀ z, ((z ∈ p.witnessSet ∨ ∃ ν ∈ W, T ν = z) ∧ z ∈ Q) ↔ z ∈ W₀) :
    rawRestrictZF (p.len + 1 + τ) (p.concatModels τ T) (p.concatSide τ S)
      (p.concatWitness W) Q = zfTriple M₀ F₀ W₀ :=
  rawRestrictZF_eq_zfTriple
    (ZFSet.ext fun z ↦ by rw [ZFSet.mem_inter, concatModels_range_mem, hM z])
    (ZFSet.ext fun z ↦ by rw [ZFSet.mem_zfRestrict_iff, concatSide_pair_mem, hF z])
    (ZFSet.ext fun z ↦ by rw [ZFSet.mem_inter, concatWitness_mem p T W hW_sub, hW z])

private lemma concat_restrict_of_subset {α : Ordinal.{u}} (p : GeneralAbrahamCond α)
    {τ : Ordinal.{u}} (T S : Ordinal.{u} → ZFSet.{u}) (W : Set Ordinal.{u})
    (hW_sub : W ⊆ Set.Iic τ) {Q : ZFSet.{u}} (hT_notin : ∀ ν ≤ τ, T ν ∉ Q) :
    rawRestrictZF (p.len + 1 + τ) (p.concatModels τ T) (p.concatSide τ S)
      (p.concatWitness W) Q = p.restrictZF Q := by
  rw [p.restrictZF_def]; exact rawRestrictZF_concat_eq p T S W hW_sub
    (fun _ ↦ by rw [ZFSet.mem_inter]; exact ⟨fun ⟨h, hQ⟩ ↦ ⟨h.resolve_right
        fun ⟨ν, hν, h'⟩ ↦ hT_notin ν hν (h' ▸ hQ), hQ⟩, fun ⟨h1, h2⟩ ↦ ⟨.inl h1, h2⟩⟩)
    (fun _ ↦ by rw [ZFSet.mem_zfRestrict_iff]; exact and_congr_left fun ⟨_, hx, _, hxy⟩ ↦
      ⟨fun h ↦ h.resolve_right fun ⟨ν, hν, hp⟩ ↦ hT_notin ν hν
        ((ZFSet.pair_injective (hp.trans hxy)).1 ▸ (ZFSet.mem_inter.mp hx).2), fun h ↦ .inl h⟩)
    (fun _ ↦ by rw [ZFSet.mem_inter]; exact ⟨fun ⟨h, hQ⟩ ↦ ⟨h.resolve_right
        fun ⟨ν, hν, h'⟩ ↦ hT_notin ν (hW_sub hν) (h' ▸ hQ), hQ⟩, fun ⟨h1, h2⟩ ↦ ⟨.inl h1, h2⟩⟩)

/-- Base witness membership `rawRestrictZF ... (T 0) ∈ T 0` when `p.toZFSet ∈ T 0` and all tail
models lie outside `T 0`. -/
theorem concat_restrict_base {α : Ordinal.{u}} (p : GeneralAbrahamCond α)
    {τ : Ordinal.{u}} (T S : Ordinal.{u} → ZFSet.{u}) (W : Set Ordinal.{u})
    (hW_sub : W ⊆ Set.Iic τ) (hT0_tr : (T 0).IsTransitive) (hpT0 : p.toZFSet ∈ T 0)
    (hT_notin : ∀ ν ≤ τ, T ν ∉ T 0) :
    rawRestrictZF (p.len + 1 + τ) (p.concatModels τ T) (p.concatSide τ S)
      (p.concatWitness W) (T 0) ∈ T 0 := by
  obtain ⟨_, _, _, hpmod0, _⟩ := p.mem_of_toZFSet_mem_of_isTransitive hT0_tr hpT0
  rw [concat_restrict_of_subset p T S W hW_sub hT_notin, p.restrictZF_eq_toZFSet_of_subset
    fun _ hz ↦ let ⟨θ, hθ, h⟩ := p.mem_modelsSet_iff.mp hz; h ▸ hpmod0 θ hθ]; exact hpT0

/-- Concatenate a condition `p : GeneralAbrahamCond α` with a continuous $\in$-increasing
$\tau$-indexed submodel sequence `T`, finite side conditions `S`, and witness indices `W`. -/
noncomputable def GeneralAbrahamCond.concat {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) (p : GeneralAbrahamCond α) {τ : Ordinal.{u}}
    (hτ : τ < α) (T S : Ordinal.{u} → ZFSet.{u}) (W : Set Ordinal.{u})
    (hT_mem : ∀ η ≤ τ, T η ∈ ZFSet.countableElemSubmodels)
    (hT_strict : ∀ ⦃η ν : Ordinal.{u}⦄, η < ν → ν ≤ τ → T η ∈ T ν)
    (hT_lim : ∀ δ ≤ τ, Order.IsSuccLimit δ → T δ = ⋃ η : Set.Iio δ, T η.1)
    (hpT0 : p.toZFSet ∈ T 0) (hS_fin : ∀ η ≤ τ, (S η : Set ZFSet.{u}).Finite)
    (hS_succ : ∀ η < τ, S η ⊆ T (η + 1)) (hS_top : S τ ⊆ H_ (Cardinal.aleph 1))
    (hW_sub : W ⊆ Set.Iic τ) (hW_rest : ∀ η ∈ W, rawRestrictZF (p.len + 1 + τ)
      (p.concatModels τ T) (p.concatSide τ S) (p.concatWitness W) (T η) ∈ T η) :
    GeneralAbrahamCond α where
  len := p.len + 1 + τ; models := p.concatModels τ T
  side := p.concatSide τ S; witness := p.concatWitness W
  len_lt := hα.add_one_add_lt p.len_lt hτ
  models_mem ξ hξ := (split_add_one_add hξ).elim
    (fun hle ↦ p.concatModels_of_le (T := T) hle ▸ p.models_mem ξ hle)
    fun ⟨ν, hν, h⟩ ↦ h ▸ p.concatModels_add (T := T) hν ▸ hT_mem ν hν
  models_strictMem ξ ζ hlt hζ := by
    obtain ⟨_, _, _, hpmod0, _⟩ := p.mem_of_toZFSet_mem_of_isTransitive
      (ZFSet.isTransitive_of_mem_countableElemSubmodels (hT_mem 0 zero_le)) hpT0
    rcases split_add_one_add hζ with hζle | ⟨ν, hν, rfl⟩
    · rw [p.concatModels_of_le (hlt.le.trans hζle), p.concatModels_of_le hζle]
      exact p.models_strictMem hlt hζle
    · rw [p.concatModels_add hν]
      rcases split_add_one_add (hlt.le.trans hζ) with hξle | ⟨μ, hμ, rfl⟩
      · rw [p.concatModels_of_le hξle]
        exact (eq_or_lt_of_le (zero_le : 0 ≤ ν)).elim (fun h0 ↦ h0 ▸ hpmod0 ξ hξle) fun hpos ↦
          (ZFSet.isTransitive_of_mem_countableElemSubmodels (hT_mem ν hν)).mem_trans
            (hpmod0 ξ hξle) (hT_strict hpos hν)
      · rw [p.concatModels_add hμ]; exact hT_strict ((add_lt_add_iff_left _).mp hlt) hν
  models_continuous δ hδ hlim := by
    have hT0_tr := ZFSet.isTransitive_of_mem_countableElemSubmodels (hT_mem 0 zero_le)
    obtain ⟨_, _, _, hpmod0, _⟩ := p.mem_of_toZFSet_mem_of_isTransitive hT0_tr hpT0
    rcases split_add_one_add hδ with hδle | ⟨η, hη, rfl⟩
    · rw [p.concatModels_of_le hδle, p.models_continuous δ hδle hlim]
      exact congrArg ZFSet.iUnion (funext fun ξ ↦ (p.concatModels_of_le (ξ.2.le.trans hδle)).symm)
    · have hη_pos : 0 < η := pos_iff_ne_zero.mpr fun h0 ↦
        Order.not_isSuccLimit_succ _ (by rwa [h0, add_zero, ← Order.succ_eq_add_one] at hlim)
      have ha_lt : p.len + 1 < p.len + 1 + η := by
        simpa only [add_zero] using (add_lt_add_iff_left (p.len + 1)).mpr hη_pos
      rw [p.concatModels_add hη, hT_lim η hη (Ordinal.add_sub_cancel (p.len + 1) η ▸
        isSuccLimit_sub_of_lt hlim ha_lt)]; ext z; simp only [ZFSet.mem_iUnion]
      refine ⟨fun ⟨⟨θ, hθ⟩, hzθ⟩ ↦ ⟨⟨p.len + 1 + θ, Set.mem_Iio.mpr
          ((add_lt_add_iff_left _).mpr hθ)⟩, by dsimp; rwa [p.concatModels_add (hθ.le.trans hη)]⟩,
        fun ⟨⟨ξ, hξ⟩, hzξ⟩ ↦ ?_⟩
      change z ∈ p.concatModels τ T ξ at hzξ
      rcases split_add_one_add (hξ.le.trans hδ) with hξle | ⟨μ, hμ, rfl⟩
      · rw [p.concatModels_of_le hξle] at hzξ
        exact ⟨⟨0, hη_pos⟩, hT0_tr.mem_trans hzξ (hpmod0 ξ hξle)⟩
      · rw [p.concatModels_add hμ] at hzξ
        exact ⟨⟨μ, Set.mem_Iio.mpr ((add_lt_add_iff_left _).mp hξ)⟩, hzξ⟩
  models_gt _ hξ := concatSeq_gt hξ
  side_finite ξ hξ := (split_add_one_add hξ).elim
    (fun hle ↦ p.concatSide_of_le (S := S) hle ▸ p.side_finite ξ hle)
    fun ⟨ν, hν, h⟩ ↦ h ▸ p.concatSide_add (S := S) hν ▸ hS_fin ν hν
  side_subset_succ ξ hξ := by
    have hT0_tr := ZFSet.isTransitive_of_mem_countableElemSubmodels (hT_mem 0 zero_le)
    obtain ⟨_, _, _, _, hpside0⟩ := p.mem_of_toZFSet_mem_of_isTransitive hT0_tr hpT0
    rcases split_add_one_add hξ.le with hle | ⟨μ, _, rfl⟩
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · rw [p.concatSide_of_le le_rfl, ← add_zero (p.len + 1), p.concatModels_add zero_le]
        exact hT0_tr.subset_of_mem (hpside0 p.len le_rfl)
      · rw [p.concatSide_of_le hlt.le, p.concatModels_of_le (Order.add_one_le_of_lt hlt)]
        exact p.side_subset_succ ξ hlt
    · have hμlt : μ < τ := (add_lt_add_iff_left _).mp hξ
      rw [add_assoc (p.len + 1), p.concatSide_add hμlt.le,
        p.concatModels_add (Order.add_one_le_of_lt hμlt)]
      exact hS_succ μ hμlt
  side_len_subset := p.concatSide_add (S := S) le_rfl ▸ hS_top
  side_gt _ hξ := concatSeq_gt hξ
  witness_subset _ hξ := hξ.elim (fun h ↦ Set.mem_Iic.mpr ((p.witness_subset h).trans
    ((Order.lt_add_one_iff.mpr le_rfl).le.trans le_self_add)))
    fun ⟨_, hη, h⟩ ↦ Set.mem_Iic.mpr (h ▸ (add_le_add_iff_left _).mpr (hW_sub hη))
  witness_restrict_mem ξ hξw := hξw.elim (fun hξp ↦ by
    have hξle := p.witness_subset hξp
    change rawRestrictZF _ _ _ _ (p.concatModels τ T ξ) ∈ p.concatModels τ T ξ
    rw [p.concatModels_of_le hξle]
    obtain ⟨_, _, _, hpmod0, _⟩ := p.mem_of_toZFSet_mem_of_isTransitive
      (ZFSet.isTransitive_of_mem_countableElemSubmodels (hT_mem 0 zero_le)) hpT0
    rw [concat_restrict_of_subset p T S W hW_sub fun ν hν ↦ ZFSet.mem_asymm <|
      (eq_or_lt_of_le (zero_le : 0 ≤ ν)).elim (fun h0 ↦ h0 ▸ hpmod0 ξ hξle) fun hpos ↦
        (ZFSet.isTransitive_of_mem_countableElemSubmodels (hT_mem ν hν)).mem_trans
          (hpmod0 ξ hξle) (hT_strict hpos hν)]
    exact p.restrictZF_mem_of_mem_witness hξp)
    fun ⟨η, hηW, h⟩ ↦ h ▸ p.concatModels_add (T := T) (hW_sub hηW) ▸ hW_rest η hηW

/-- Length of `GeneralAbrahamCond.concat`. -/
@[simp, grind =]
theorem GeneralAbrahamCond.concat_len {α : Ordinal.{u}} (hα : IsInfAddIndecomposableCountable α)
    (p : GeneralAbrahamCond α) {τ : Ordinal.{u}} (hτ : τ < α) (T S : Ordinal.{u} → ZFSet.{u})
    (W : Set Ordinal.{u}) (hT_mem hT_strict hT_lim hpT0 hS_fin hS_succ hS_top hW_sub hW_rest) :
    (p.concat hα hτ T S W hT_mem hT_strict hT_lim hpT0 hS_fin hS_succ hS_top hW_sub
      hW_rest).len = p.len + 1 + τ := by rfl

/-- Models sequence of `GeneralAbrahamCond.concat`. -/
theorem GeneralAbrahamCond.concat_models {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) (p : GeneralAbrahamCond α) {τ : Ordinal.{u}}
    (hτ : τ < α) (T S : Ordinal.{u} → ZFSet.{u}) (W : Set Ordinal.{u})
    (hT_mem hT_strict hT_lim hpT0 hS_fin hS_succ hS_top hW_sub hW_rest) :
    (p.concat hα hτ T S W hT_mem hT_strict hT_lim hpT0 hS_fin hS_succ hS_top hW_sub
      hW_rest).models = p.concatModels τ T := by rfl

/-- Side-condition map of `GeneralAbrahamCond.concat`. -/
theorem GeneralAbrahamCond.concat_side {α : Ordinal.{u}} (hα : IsInfAddIndecomposableCountable α)
    (p : GeneralAbrahamCond α) {τ : Ordinal.{u}} (hτ : τ < α) (T S : Ordinal.{u} → ZFSet.{u})
    (W : Set Ordinal.{u}) (hT_mem hT_strict hT_lim hpT0 hS_fin hS_succ hS_top hW_sub hW_rest) :
    (p.concat hα hτ T S W hT_mem hT_strict hT_lim hpT0 hS_fin hS_succ hS_top hW_sub
      hW_rest).side = p.concatSide τ S := by rfl

/-- Witness index set of `GeneralAbrahamCond.concat`. -/
theorem GeneralAbrahamCond.concat_witness {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) (p : GeneralAbrahamCond α) {τ : Ordinal.{u}}
    (hτ : τ < α) (T S : Ordinal.{u} → ZFSet.{u}) (W : Set Ordinal.{u})
    (hT_mem hT_strict hT_lim hpT0 hS_fin hS_succ hS_top hW_sub hW_rest) :
    (p.concat hα hτ T S W hT_mem hT_strict hT_lim hpT0 hS_fin hS_succ hS_top hW_sub
      hW_rest).witness = p.concatWitness W := by rfl

private lemma towerExtension_restrict_mem {α : Ordinal.{u}} (p : GeneralAbrahamCond α)
    {β : Ordinal.{u}} {M : Ordinal.{u} → ZFSet.{u}} (hM : IsSubmodelTower β M)
    (hp : p.toZFSet ∈ M 0) {ζ : Ordinal.{u}} (hζ : ζ ≤ β) (hnlim : ¬ Order.IsSuccLimit ζ) :
    rawRestrictZF (p.len + 1 + β) (p.concatModels β M)
      (p.concatSide β fun ν ↦ {(ZFSet.ordHeight (M ν) + 1).toZFSet})
      (p.concatWitness {ν | ν ≤ β ∧ ¬ Order.IsSuccLimit ν}) (M ζ) ∈ M ζ := by
  have hM0_tr := ZFSet.isTransitive_of_mem_countableElemSubmodels (hM.mem_submodels 0 zero_le)
  rcases Ordinal.zero_or_succ_or_isSuccLimit ζ with rfl | ⟨η, hηeq⟩ | hlim
  · exact concat_restrict_base p M _ _ (fun _ h ↦ h.1) hM0_tr hp fun ν hν hmem ↦
      ZFSet.mem_irrefl (M ν) (hM.subset_of_le zero_le hν hmem)
  · rw [Order.succ_eq_add_one] at hηeq; subst hηeq
    obtain ⟨hpM0, hpF0, hpW0, hpmod0, _⟩ := p.mem_of_toZFSet_mem_of_isTransitive hM0_tr hp
    have hηlt : η < β := (Order.lt_add_one_iff.mpr le_rfl).trans_le hζ
    have hsub0 := hM.subset_of_le zero_le hζ
    have hMν_iff : ∀ ν ≤ β, M ν ∈ M (η + 1) ↔ ν ≤ η := fun ν hν ↦
      ⟨fun hm ↦ le_of_not_gt fun hgt ↦
          ZFSet.mem_irrefl (M ν) (hM.subset_of_le (Order.add_one_le_of_lt hgt) hν hm),
       fun hle ↦ hM.strictMem (Order.lt_add_one_iff.mpr hle) hζ⟩
    have hMelem := (hM.mem_submodels (η + 1) hζ).2; have h0 := Cardinal.aleph0_lt_aleph_one.le
    let R := ZFSet.range fun ν : Set.Iic η ↦ M ν.1
    obtain ⟨hR, hG, hWnl⟩ := hM.towerPrefix_ranges_mem hηlt
    rw [rawRestrictZF_concat_eq p M (fun ν ↦ {(ZFSet.ordHeight (M ν) + 1).toZFSet})
      {ν | ν ≤ β ∧ ¬ Order.IsSuccLimit ν} (fun _ h ↦ h.1) (M₀ := p.modelsSet ∪ R)
      (F₀ := p.sideGraph ∪ (ZFSet.range fun ν : Set.Iic η ↦
        ZFSet.pair (M ν.1) {(ZFSet.ordHeight (M ν.1) + 1).toZFSet}))
      (W₀ := p.witnessSet ∪ (R.sep fun z ↦ ∃ ν ≤ η, ¬ Order.IsSuccLimit ν ∧ M ν = z))]
    · exact zfTriple_mem_elem hMelem (elemSubmodel_union_mem h0 hMelem (hsub0 hpM0) hR)
        (elemSubmodel_union_mem h0 hMelem (hsub0 hpF0) hG)
        (elemSubmodel_union_mem h0 hMelem (hsub0 hpW0) hWnl)
    · exact fun _ ↦ by
        rw [ZFSet.mem_union, ZFSet.mem_range]
        refine ⟨fun ⟨h, hzM⟩ ↦ h.elim .inl fun ⟨ν, hν, hz⟩ ↦
            .inr ⟨⟨ν, (hMν_iff ν hν).mp (hz ▸ hzM)⟩, hz⟩, fun h ↦ h.elim
          (fun hpz ↦ let ⟨θ, hθ, h⟩ := p.mem_modelsSet_iff.mp hpz
            ⟨.inl hpz, h ▸ hsub0 (hpmod0 θ hθ)⟩)
          fun ⟨⟨ν, hν⟩, h⟩ ↦ ⟨.inr ⟨ν, hν.trans hηlt.le, h⟩,
            h ▸ (hMν_iff ν (hν.trans hηlt.le)).mpr hν⟩⟩
    · exact fun _ ↦ by
        rw [ZFSet.mem_union, ZFSet.mem_range]
        refine ⟨fun ⟨h, x, hx, y, hxy⟩ ↦ h.elim .inl fun ⟨ν, hν, hp'⟩ ↦ ?_, fun h ↦ h.elim
          (fun hpz ↦ let ⟨θ, hθ, h⟩ := p.mem_sideGraph_iff.mp hpz
            ⟨.inl hpz, p.models θ, ZFSet.mem_union.mpr
              (.inl (p.mem_modelsSet_iff.mpr ⟨θ, hθ, rfl⟩)), p.side θ, h.symm⟩)
          fun ⟨⟨ν, hν⟩, h⟩ ↦ ⟨.inr ⟨ν, hν.trans hηlt.le, h⟩, M ν,
            ZFSet.mem_union.mpr (.inr (ZFSet.mem_range.mpr ⟨⟨ν, hν⟩, rfl⟩)), _, h.symm⟩⟩
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective (hp'.trans hxy)
        have hνM : M ν ∈ M (η + 1) := (ZFSet.mem_union.mp hx).elim
          (fun hpz ↦ let ⟨θ, hθ, h⟩ := p.mem_modelsSet_iff.mp hpz; h ▸ hsub0 (hpmod0 θ hθ))
          fun hr ↦ let ⟨⟨μ, hμ⟩, h⟩ := ZFSet.mem_range.mp hr
            h ▸ (hMν_iff μ (hμ.trans hηlt.le)).mpr hμ
        exact .inr ⟨⟨ν, (hMν_iff ν hν).mp hνM⟩, hp'⟩
    · exact fun _ ↦ by
        rw [ZFSet.mem_union, ZFSet.mem_sep, ZFSet.mem_range]
        refine ⟨fun ⟨h, hzM⟩ ↦ h.elim .inl fun ⟨ν, ⟨hν, hnl⟩, hz⟩ ↦
          let hνle := (hMν_iff ν hν).mp (hz ▸ hzM)
          .inr ⟨⟨⟨ν, hνle⟩, hz⟩, ν, hνle, hnl, hz⟩, fun h ↦ h.elim
          (fun hpz ↦ let ⟨θ, hθw, h⟩ := p.mem_witnessSet_iff.mp hpz
            ⟨.inl hpz, h ▸ hsub0 (hpmod0 θ (p.witness_subset hθw))⟩)
          fun ⟨_, ν, hν, hnl, h⟩ ↦ ⟨.inr ⟨ν, ⟨hν.trans hηlt.le, hnl⟩, h⟩,
            h ▸ (hMν_iff ν (hν.trans hηlt.le)).mpr hν⟩⟩
  · exact absurd hlim hnlim

/-- Master condition $p' \in \mathbb{P}[\alpha]$ extending $p \in \mathbb{P}[\alpha] \cap M_0$
along an $\mathcal{S}$-tower $\langle M_\zeta : \zeta \le \beta \rangle$ ($\beta < \alpha$), with
$\mathcal{M}_{p'} = \mathcal{M}_p \cup \{M_\zeta : \zeta \le \beta\}$, singleton side conditions
$f_{p'}(M_\zeta) = \{(\delta_{M_\zeta} + 1).\text{toZFSet}\}$, and non-limit witnesses. -/
noncomputable def towerExtension {α : Ordinal.{u}} (hα : IsInfAddIndecomposableCountable α)
    (p : GeneralAbrahamCond α) {β : Ordinal.{u}} (hβ : β < α) {M : Ordinal.{u} → ZFSet.{u}}
    (hM : IsSubmodelTower β M) (hp : p.toZFSet ∈ M 0) : GeneralAbrahamCond α :=
  p.concat hα hβ M (fun ζ ↦ {(ZFSet.ordHeight (M ζ) + 1).toZFSet})
    {ζ | ζ ≤ β ∧ ¬ Order.IsSuccLimit ζ} hM.mem_submodels
    (fun _ _ hlt hν ↦ hM.strictMem hlt hν) hM.limit_eq hp
    (fun _ _ ↦ by rw [ZFSet.coe_singleton]; exact Set.finite_singleton _)
    (fun ζ hζ _ hz ↦ by
      have h1 := Order.add_one_le_of_lt hζ; have hMζ1 := hM.mem_submodels (ζ + 1) h1
      exact ZFSet.mem_singleton.mp hz ▸
        (ZFSet.lt_ordHeight_iff_of_mem_countableElemSubmodels hMζ1).mp
          ((ZFSet.isSuccLimit_ordHeight_of_mem_countableElemSubmodels hMζ1).add_one_lt
            (hM.ordHeight_strictMono (Order.lt_add_one_iff.mpr le_rfl) h1)))
    (fun _ hz ↦ ZFSet.mem_singleton.mp hz ▸ ord_toZFSet_mem_H
      ((Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_aleph_one.le).add_one_lt
        (ZFSet.ordHeight_lt_omega_one (hM.mem_submodels β le_rfl))))
    (fun _ h ↦ h.1) fun _ ⟨hζ, hnlim⟩ ↦ towerExtension_restrict_mem p hM hp hζ hnlim

/-- Top index of `towerExtension`: $\gamma_{p'} = \gamma_p + 1 + \beta$. -/
@[simp, grind =]
theorem towerExtension_len {α : Ordinal.{u}} (hα : IsInfAddIndecomposableCountable α)
    (p : GeneralAbrahamCond α) {β : Ordinal.{u}} (hβ : β < α) {M : Ordinal.{u} → ZFSet.{u}}
    (hM : IsSubmodelTower β M) (hp : p.toZFSet ∈ M 0) :
    (towerExtension hα p hβ hM hp).len = p.len + 1 + β := by rfl

/-- Initial models of `towerExtension` agree with `p.models` on $[0, \gamma_p]$. -/
theorem towerExtension_models_of_le {α : Ordinal.{u}} (hα : IsInfAddIndecomposableCountable α)
    (p : GeneralAbrahamCond α) {β : Ordinal.{u}} (hβ : β < α) {M : Ordinal.{u} → ZFSet.{u}}
    (hM : IsSubmodelTower β M) (hp : p.toZFSet ∈ M 0) {ξ : Ordinal.{u}} (hξ : ξ ≤ p.len) :
    (towerExtension hα p hβ hM hp).models ξ = p.models ξ := p.concatModels_of_le hξ

/-- Tower models of `towerExtension` at $\gamma_p + 1 + \zeta$ ($\zeta \le \beta$). -/
@[simp, grind =]
theorem towerExtension_models_add {α : Ordinal.{u}} (hα : IsInfAddIndecomposableCountable α)
    (p : GeneralAbrahamCond α) {β : Ordinal.{u}} (hβ : β < α) {M : Ordinal.{u} → ZFSet.{u}}
    (hM : IsSubmodelTower β M) (hp : p.toZFSet ∈ M 0) {ζ : Ordinal.{u}} (hζ : ζ ≤ β) :
    (towerExtension hα p hβ hM hp).models (p.len + 1 + ζ) = M ζ := p.concatModels_add hζ

/-- Initial side conditions of `towerExtension` agree with `p.side` on $[0, \gamma_p]$. -/
theorem towerExtension_side_of_le {α : Ordinal.{u}} (hα : IsInfAddIndecomposableCountable α)
    (p : GeneralAbrahamCond α) {β : Ordinal.{u}} (hβ : β < α) {M : Ordinal.{u} → ZFSet.{u}}
    (hM : IsSubmodelTower β M) (hp : p.toZFSet ∈ M 0) {ξ : Ordinal.{u}} (hξ : ξ ≤ p.len) :
    (towerExtension hα p hβ hM hp).side ξ = p.side ξ :=
  p.concatSide_of_le (S := fun ζ ↦ {(ZFSet.ordHeight (M ζ) + 1).toZFSet}) hξ

/-- Tower side conditions of `towerExtension` at $\gamma_p + 1 + \zeta$ ($\zeta \le \beta$). -/
@[simp, grind =]
theorem towerExtension_side_add {α : Ordinal.{u}} (hα : IsInfAddIndecomposableCountable α)
    (p : GeneralAbrahamCond α) {β : Ordinal.{u}} (hβ : β < α) {M : Ordinal.{u} → ZFSet.{u}}
    (hM : IsSubmodelTower β M) (hp : p.toZFSet ∈ M 0) {ζ : Ordinal.{u}} (hζ : ζ ≤ β) :
    (towerExtension hα p hβ hM hp).side (p.len + 1 + ζ) =
      {(ZFSet.ordHeight (M ζ) + 1).toZFSet} :=
  p.concatSide_add (S := fun ζ ↦ {(ZFSet.ordHeight (M ζ) + 1).toZFSet}) hζ

/-- Characterization of witness indices of `towerExtension`. -/
@[simp, grind =]
theorem mem_towerExtension_witness_iff {α : Ordinal.{u}} (hα : IsInfAddIndecomposableCountable α)
    (p : GeneralAbrahamCond α) {β : Ordinal.{u}} (hβ : β < α) {M : Ordinal.{u} → ZFSet.{u}}
    (hM : IsSubmodelTower β M) (hp : p.toZFSet ∈ M 0) {ξ : Ordinal.{u}} :
    ξ ∈ (towerExtension hα p hβ hM hp).witness ↔
      ξ ∈ p.witness ∨ ∃ ζ ≤ β, ¬ Order.IsSuccLimit ζ ∧ ξ = p.len + 1 + ζ :=
  ⟨fun h ↦ h.elim .inl fun ⟨ζ, ⟨hζ, hnl⟩, hξ⟩ ↦ .inr ⟨ζ, hζ, hnl, hξ⟩,
   fun h ↦ h.elim .inl fun ⟨ζ, hζ, hnl, hξ⟩ ↦ .inr ⟨ζ, ⟨hζ, hnl⟩, hξ⟩⟩

/-- `towerExtension hα p hβ hM hp` extends `p` in `GeneralAbrahamCond α`. -/
theorem towerExtension_le {α : Ordinal.{u}} (hα : IsInfAddIndecomposableCountable α)
    (p : GeneralAbrahamCond α) {β : Ordinal.{u}} (hβ : β < α) {M : Ordinal.{u} → ZFSet.{u}}
    (hM : IsSubmodelTower β M) (hp : p.toZFSet ∈ M 0) :
    towerExtension hα p hβ hM hp ≤ p :=
  GeneralAbrahamCond.le_of_initial ((Order.lt_add_one_iff.mpr le_rfl).le.trans le_self_add)
    (fun _ hξ ↦ towerExtension_models_of_le hα p hβ hM hp hξ)
    (fun _ hξ ↦ by rw [towerExtension_side_of_le hα p hβ hM hp hξ]) fun _ hξ ↦ .inl hξ

/-- Every non-limit stage $M_\zeta$ ($\zeta \le \beta$) lies in the witness set of
`towerExtension`. -/
theorem mem_towerExtension_witnessSet_of_not_isSuccLimit {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) (p : GeneralAbrahamCond α) {β : Ordinal.{u}}
    (hβ : β < α) {M : Ordinal.{u} → ZFSet.{u}} (hM : IsSubmodelTower β M)
    (hp : p.toZFSet ∈ M 0) {ζ : Ordinal.{u}} (hζ : ζ ≤ β) (hnlim : ¬ Order.IsSuccLimit ζ) :
    M ζ ∈ (towerExtension hα p hβ hM hp).witnessSet :=
  GeneralAbrahamCond.mem_witnessSet_iff.mpr
    ⟨p.len + 1 + ζ, (mem_towerExtension_witness_iff hα p hβ hM hp).mpr (.inr ⟨ζ, hζ, hnlim, rfl⟩),
      towerExtension_models_add hα p hβ hM hp hζ⟩

/-- Master condition $p' \in \mathbb{P}[\alpha]$ extending $p \in \mathbb{P}[\alpha] \cap N_0$
along an `IsAlphaTower lam wo β N` ($\aleph_1 \le \lambda$, $\beta < \alpha$). -/
noncomputable def alphaTowerExtension {α : Ordinal.{u}} (hα : IsInfAddIndecomposableCountable α)
    {lam : Cardinal.{u}} (hlam : Cardinal.aleph 1 ≤ lam) {wo : ↥(H_ lam) → ↥(H_ lam) → Prop}
    {β : Ordinal.{u}} (hβ : β < α) {N : Ordinal.{u} → ZFSet.{u}}
    (hN : ZFSet.IsAlphaTower lam wo β N) (p : GeneralAbrahamCond α) (hp : p.toZFSet ∈ N 0) :
    GeneralAbrahamCond α :=
  towerExtension hα p hβ (isSubmodelTower_inter_of_isAlphaTower hlam hN)
    (ZFSet.mem_inter.mpr ⟨hp, p.toZFSet_mem_hereditarilyLt_aleph_one⟩)

/-- Definitional unfolding of `alphaTowerExtension` in terms of `towerExtension`. -/
theorem alphaTowerExtension_def {α : Ordinal.{u}} (hα : IsInfAddIndecomposableCountable α)
    {lam : Cardinal.{u}} (hlam : Cardinal.aleph 1 ≤ lam) {wo : ↥(H_ lam) → ↥(H_ lam) → Prop}
    {β : Ordinal.{u}} (hβ : β < α) {N : Ordinal.{u} → ZFSet.{u}}
    (hN : ZFSet.IsAlphaTower lam wo β N) (p : GeneralAbrahamCond α) (hp : p.toZFSet ∈ N 0) :
    alphaTowerExtension hα hlam hβ hN p hp =
      towerExtension hα p hβ (isSubmodelTower_inter_of_isAlphaTower hlam hN)
        (ZFSet.mem_inter.mpr ⟨hp, p.toZFSet_mem_hereditarilyLt_aleph_one⟩) := by rfl

/-- `alphaTowerExtension hα hlam hβ hN p hp` extends `p` in `GeneralAbrahamCond α`. -/
theorem alphaTowerExtension_le {α : Ordinal.{u}} (hα : IsInfAddIndecomposableCountable α)
    {lam : Cardinal.{u}} (hlam : Cardinal.aleph 1 ≤ lam) {wo : ↥(H_ lam) → ↥(H_ lam) → Prop}
    {β : Ordinal.{u}} (hβ : β < α) {N : Ordinal.{u} → ZFSet.{u}}
    (hN : ZFSet.IsAlphaTower lam wo β N) (p : GeneralAbrahamCond α) (hp : p.toZFSet ∈ N 0) :
    alphaTowerExtension hα hlam hβ hN p hp ≤ p := towerExtension_le hα p hβ _ _

/-! ### Formalization-Note Counterexamples (Infinite Side Conditions and Concatenation Length) -/

/-- For every $M \in \mathcal{S}$, the ordinal $\delta_M + 1$ is an infinite set under the von
Neumann encoding (unlike the singleton $\{(\delta_M + 1).\mathrm{toZFSet}\}$ used as a finite
side condition). -/
theorem not_finite_ordHeight_add_one_of_mem_countableElemSubmodels {M : ZFSet.{u}}
    (hM : M ∈ ZFSet.countableElemSubmodels) :
    ¬ (((ZFSet.ordHeight M + 1).toZFSet : Set ZFSet.{u}).Finite) := by
  refine Set.Infinite.not_finite (Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ (n : Ordinal.{u}).toZFSet)
    (fun _ _ h ↦ Nat.cast_injective (Ordinal.toZFSet_injective h)) fun n ↦ ?_)
  change (n : Ordinal.{u}).toZFSet ∈ (ZFSet.ordHeight M + 1).toZFSet
  rw [Ordinal.toZFSet_mem_toZFSet_iff]
  exact (Ordinal.natCast_lt_omega0 n).trans_le (le_trans
    (ZFSet.omega0_le_ordHeight_of_mem_countableElemSubmodels hM) le_self_add)

/-- Along any `ZFSet.IsAlphaTower lam wo β N` ($\aleph_1 \le \lambda$), every stage
$\zeta \le \beta$ has infinite $(\delta_{N_\zeta} + 1).\mathrm{toZFSet}$. -/
theorem not_finite_ordHeight_add_one_of_isAlphaTower {lam : Cardinal.{u}}
    (hlam : Cardinal.aleph 1 ≤ lam) {wo : ↥(H_ lam) → ↥(H_ lam) → Prop}
    {β : Ordinal.{u}} {N : Ordinal.{u} → ZFSet.{u}} (hN : ZFSet.IsAlphaTower lam wo β N)
    {ζ : Ordinal.{u}} (hζ : ζ ≤ β) :
    ¬ (((ZFSet.ordHeight (N ζ) + 1).toZFSet : Set ZFSet.{u}).Finite) := by
  rw [← ZFSet.ordHeight_inter_hereditarilyLt_aleph_one (N ζ)]
  exact not_finite_ordHeight_add_one_of_mem_countableElemSubmodels
    (hN.inter_mem_countableElemSubmodels hlam hζ)

/-- For every finite $\beta < \omega$ and ordinal $\gamma$, $\gamma + 1 + \beta \ne \gamma + \beta$.
-/
theorem add_one_add_ne_add_of_lt_omega0 (γ : Ordinal.{u}) {β : Ordinal.{u}}
    (hβ : β < Ordinal.omega0) : γ + 1 + β ≠ γ + β := by
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ
  refine ne_of_gt ?_
  rw [add_assoc, add_lt_add_iff_left, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_lt]
  omega

/-- For all ordinals $\gamma$ and $\beta$, $\gamma + 1 + \beta + 1 \ne \gamma + \beta$. -/
theorem add_one_add_add_one_ne_add (γ β : Ordinal.{u}) : γ + 1 + β + 1 ≠ γ + β :=
  ne_of_gt ((add_le_add (le_self_add : γ ≤ γ + 1) (le_rfl : β ≤ β)).trans_lt
    (Order.lt_add_one_iff.mpr le_rfl))

/-- For any finite $\beta < \omega$ with $\beta < \alpha$, the top index
`(alphaTowerExtension hα hlam hβ hN p hp).len` differs from `p.len + β`. -/
theorem alphaTowerExtension_len_ne_add_of_lt_omega0 {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) {lam : Cardinal.{u}}
    (hlam : Cardinal.aleph 1 ≤ lam) {wo : ↥(H_ lam) → ↥(H_ lam) → Prop}
    {β : Ordinal.{u}} (hβ_lt : β < Ordinal.omega0) (hβ : β < α)
    {N : Ordinal.{u} → ZFSet.{u}} (hN : ZFSet.IsAlphaTower lam wo β N)
    (p : GeneralAbrahamCond α) (hp : p.toZFSet ∈ N 0) :
    (alphaTowerExtension hα hlam hβ hN p hp).len ≠ p.len + β := by
  rw [alphaTowerExtension_def, towerExtension_len]
  exact add_one_add_ne_add_of_lt_omega0 p.len hβ_lt

end Papers.arxiv_2409_09697
