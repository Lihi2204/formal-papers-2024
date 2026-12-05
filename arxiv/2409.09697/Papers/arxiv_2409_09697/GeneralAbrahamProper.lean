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

public import Papers.arxiv_2409_09697.GeneralAbrahamExtension
public import Papers.arxiv_2409_09697.GeneralAbrahamImproper

import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# $<\alpha$-Properness and Main Separation Theorem for $\mathbb{P}[\alpha]$

This module completes the formalization of Section 3 of Mohammad Golshani and Rouholah Hoseini
Naveh, *"Adding Abraham clubs and $\alpha$-properness"* (`arXiv:2409.09697v1`), under standard
Lean axioms:

1. **Restriction and amalgamation**: truncating any $q \le p'$ at a non-limit witness stage
   $M_\zeta = M^q_{\gamma_0 + 1}$ yields
   $q{\restriction}_{N_\zeta} \in \mathbb{P}[\alpha] \cap N_\zeta$
   (`exists_restrict_mem_of_le_alphaTowerExtension`), and any $r \le q{\restriction}_{N_\zeta}$
   in $\mathbb{P}[\alpha] \cap N_\zeta$ amalgamates with $q$ (`amalgamateSubmodel`).
2. **Strong genericity at non-limit stages and $(\ast)^{\beta, \mathcal{N}}_{p'}$**:
   `isZFStrongGeneric_alphaTowerExtension_of_not_isSuccLimit` proves strong
   $(N_\zeta, \mathbb{P}[\alpha])$-genericity for every non-limit $\zeta \le \beta$, and
   limit-step preservation yields `isZFTowerGeneric_alphaTowerExtension` and
   `exists_star_extension_generalAbraham`.
3. **$<\alpha$-properness, strong properness, and main separation theorem**:
   `isZFLtAlphaProper_generalAbraham`, `isZFStrongProper_generalAbraham`,
   `isZFProper_generalAbraham`, `isProper_generalAbrahamCond`, and
   `generalAbraham_lt_alpha_proper_and_not_alpha_proper`
   (`IsZFLtAlphaProper ∧ ¬ IsZFAlphaProper`).
4. **Formalization-note counterexamples**: finite additively indecomposable cases $\alpha = 0, 1$
   and non-membership of $\mathbb{P}[\alpha]$ in $\mathcal{S}$.

## Source correspondence

* `main.tex`, Section 3.

## Formalization notes

* **Infinite additively indecomposable ordinals (`main.tex:82, 96, 99, 205–207, 219, 231–232,
  315`)**: Section 3 requires $\omega \le \alpha$ (`IsInfAddIndecomposableCountable α`). For
  $\alpha = 0$ and $\alpha = 1$ (`Ordinal.IsPrincipal (· + ·)` holds),
  `generalAbrahamPoset 0 = ∅` is `0`-proper and `generalAbrahamPoset 1` fails height extension
  yet is strongly proper and `1`-proper.
* **Extension construction notes (`main.tex:248, 250, 252, 261`)**: `alphaTowerExtension` uses
  singleton side conditions, length $\gamma_p + 1 + \beta$, and $H(\omega_1)$ projections of
  $H(\lambda)$-towers (see `GeneralAbrahamExtension.lean`,
  `generalAbrahamPoset_notMem_of_mem_countableElemSubmodels`, and
  `Papers/arxiv_2409_09697/README.md`).
-/

public section

universe u

open scoped Cardinal Ordinal ZFSet

namespace Papers.arxiv_2409_09697

open FirstOrder FirstOrder.Language

private lemma isSuccLimit_add (a : Ordinal.{u}) {η : Ordinal.{u}} (hlim : Order.IsSuccLimit η) :
    Order.IsSuccLimit (a + η) := by
  have halt : a < a + η :=
    by simpa only [add_zero] using (add_lt_add_iff_left a).mpr (pos_iff_ne_zero.mpr hlim.ne_bot)
  refine Order.isSuccLimit_iff_of_orderBot.mpr ⟨(zero_le.trans_lt halt).ne',
    Order.isSuccPrelimit_of_succ_lt fun β hβ ↦ ?_⟩
  rw [Order.succ_eq_add_one]
  exact (lt_or_ge β a).elim (fun hlt ↦ (Order.add_one_le_of_lt hlt).trans_lt halt) fun hge ↦ by
    rw [← Ordinal.add_sub_cancel_of_le hge, add_assoc]
    exact (add_lt_add_iff_left a).mpr (hlim.add_one_lt
      ((add_lt_add_iff_left a).mp ((Ordinal.add_sub_cancel_of_le hge).symm ▸ hβ)))

private lemma not_add_one_add_le (a b : Ordinal.{u}) : ¬ a + 1 + b ≤ a :=
  not_le_of_gt ((Order.lt_add_one_iff.mpr le_rfl).trans_le le_self_add)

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

private def fMemP {n : ℕ} (i j : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  setTheory.memSymb.boundedFormula₂ (Term.var (Sum.inr i)) (Term.var (Sum.inr j))

private lemma realize_fMemP_H {κ : Cardinal.{u}} (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i j : Fin n) :
    (fMemP i j).Realize v xs ↔ (xs i).1 ∈ (xs j).1 := by
  simp only [fMemP, BoundedFormula.realize_rel₂]; rfl

private lemma elemSubmodel_union_mem {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ) {N : ZFSet.{u}}
    (hN : ZFSet.IsElemSubmodelIn κ N) {x y : ZFSet.{u}} (hx : x ∈ N) (hy : y ∈ N) :
    x ∪ y ∈ N := by
  have htr := (ZFSet.isTransitive_hereditarilyLt κ).isTransitiveClass
  let φ : Language.setTheory.BoundedFormula Empty (2 + 1) :=
    ∀' (fMemP (Fin.last 3) 2 ⇔ (fMemP (Fin.last 3) 0 ⊔ fMemP (Fin.last 3) 1))
  refine hN.mem_of_unique_formula φ ![x, y] (Fin.cases hx (Fin.cases hy fun i ↦ i.elim0))
    (ZFSet.union_mem_hereditarilyLt hκ (hN.1 hx) (hN.1 hy)) ?_ fun z hz ↦ ?_
  · simp only [φ, BoundedFormula.realize_all, BoundedFormula.realize_iff,
      BoundedFormula.realize_sup, realize_fMemP_H, Fin.snoc_last]
    exact fun _ ↦ ZFSet.mem_union
  · simp only [φ, BoundedFormula.realize_all, BoundedFormula.realize_iff,
      BoundedFormula.realize_sup, realize_fMemP_H, Fin.snoc_last] at hz
    refine Subtype.ext (ZFSet.ext fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩)
    · rw [ZFSet.mem_union]
      exact (hz ⟨w, ZFSet.mem_toSubstructure_iff.mpr
        (htr.mem_of_mem (ZFSet.mem_toSubstructure_iff.mp z.2) hw)⟩).1 hw
    · rw [ZFSet.mem_union] at hw
      exact (hz ⟨w, ZFSet.mem_toSubstructure_iff.mpr
        (hw.elim (fun h ↦ htr.mem_of_mem (hN.1 hx) h)
          (fun h ↦ htr.mem_of_mem (hN.1 hy) h))⟩).2 hw

private lemma elemSubmodel_sdiff_mem {N : ZFSet.{u}}
    (hN : ZFSet.IsElemSubmodelIn (Cardinal.aleph 1) N) {x y : ZFSet.{u}}
    (hx : x ∈ N) (hy : y ∈ N) : x \ y ∈ N := by
  have htr := (ZFSet.isTransitive_hereditarilyLt (Cardinal.aleph 1)).isTransitiveClass
  let φ : Language.setTheory.BoundedFormula Empty (2 + 1) :=
    ∀' (fMemP (Fin.last 3) 2 ⇔ (fMemP (Fin.last 3) 0 ⊓ ∼(fMemP (Fin.last 3) 1)))
  refine hN.mem_of_unique_formula φ ![x, y] (Fin.cases hx (Fin.cases hy fun i ↦ i.elim0))
    (ZFSet.sdiff_mem_hereditarilyLt (hN.1 hx)) ?_ fun z hz ↦ ?_
  · simp only [φ, BoundedFormula.realize_all, BoundedFormula.realize_iff,
      BoundedFormula.realize_inf, BoundedFormula.realize_not, realize_fMemP_H, Fin.snoc_last]
    exact fun _ ↦ ZFSet.mem_sdiff
  · simp only [φ, BoundedFormula.realize_all, BoundedFormula.realize_iff,
      BoundedFormula.realize_inf, BoundedFormula.realize_not, realize_fMemP_H, Fin.snoc_last] at hz
    refine Subtype.ext (ZFSet.ext fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩)
    · rw [ZFSet.mem_sdiff]
      exact (hz ⟨w, ZFSet.mem_toSubstructure_iff.mpr
        (htr.mem_of_mem (ZFSet.mem_toSubstructure_iff.mp z.2) hw)⟩).1 hw
    · rw [ZFSet.mem_sdiff] at hw
      exact (hz ⟨w, ZFSet.mem_toSubstructure_iff.mpr (htr.mem_of_mem (hN.1 hx) hw.1)⟩).2 hw

private lemma zfTriple_mem_elem {N a b c : ZFSet.{u}}
    (hN : ZFSet.IsElemSubmodelIn (Cardinal.aleph 1) N) (ha : a ∈ N) (hb : b ∈ N) (hc : c ∈ N) :
    zfTriple a b c ∈ N :=
  let h0 := Cardinal.aleph0_lt_aleph_one.le
  zfTriple_def a b c ▸ hN.pair_mem h0 ha (hN.pair_mem h0 hb hc)

private lemma witness_index_eq_add_one {α : Ordinal.{u}} (q : GeneralAbrahamCond α)
    {ξ : Ordinal.{u}} (hξw : ξ ∈ q.witness) (h0 : q.models 0 ∈ q.models ξ) :
    ∃ γ₀, ξ = γ₀ + 1 := by
  have hξle := q.witness_subset hξw
  rcases Ordinal.zero_or_succ_or_isSuccLimit ξ with rfl | ⟨γ₀, hγ₀⟩ | hlim
  · exact (ZFSet.mem_irrefl _ h0).elim
  · exact ⟨γ₀, hγ₀.symm.trans (Order.succ_eq_add_one γ₀)⟩
  · have hq_in := q.restrictZF_def _ ▸ q.restrictZF_mem_of_mem_witness hξw
    have hmod_un : q.modelsSet ∩ q.models ξ ∈ ⋃ θ : Set.Iio ξ, q.models θ.1 :=
      q.models_continuous ξ hξle hlim ▸ (mem_of_zfTriple_mem_of_isTransitive
        (ZFSet.isTransitive_of_mem_countableElemSubmodels (q.models_mem ξ hξle)) hq_in).1
    obtain ⟨⟨θ, hθ⟩, hmod_θ⟩ := ZFSet.mem_iUnion.mp hmod_un
    exact (ZFSet.mem_irrefl _ ((ZFSet.isTransitive_of_mem_countableElemSubmodels
      (q.models_mem θ (hθ.le.trans hξle))).mem_trans (ZFSet.mem_inter.mpr
        ⟨q.mem_modelsSet_iff.mpr ⟨θ, hθ.le.trans hξle, rfl⟩, q.models_strictMem hθ hξle⟩)
      hmod_θ)).elim

private noncomputable def truncSeq (γ₀ : Ordinal.{u}) (f : Ordinal.{u} → ZFSet.{u})
    (ξ : Ordinal.{u}) : ZFSet.{u} := if ξ ≤ γ₀ then f ξ else ∅

private lemma truncSeq_of_le {γ₀ : Ordinal.{u}} {f : Ordinal.{u} → ZFSet.{u}} {ξ : Ordinal.{u}}
    (hξ : ξ ≤ γ₀) : truncSeq γ₀ f ξ = f ξ := ite_eq_left_iff.mpr fun h ↦ absurd hξ h

private lemma truncSeq_gt {γ₀ : Ordinal.{u}} {f : Ordinal.{u} → ZFSet.{u}} {ξ : Ordinal.{u}}
    (hξ : γ₀ < ξ) : truncSeq γ₀ f ξ = ∅ := ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hξ)

private lemma truncSeq_restrict_eq {α : Ordinal.{u}} (q : GeneralAbrahamCond α) {γ₀ : Ordinal.{u}}
    (hγ₀ : γ₀ + 1 ≤ q.len) {Q : ZFSet.{u}} (hQ : ∀ θ ≤ q.len, q.models θ ∈ Q → θ ≤ γ₀) :
    rawRestrictZF γ₀ (truncSeq γ₀ q.models) (truncSeq γ₀ q.side) {ξ ∈ q.witness | ξ ≤ γ₀} Q =
      q.restrictZF Q := by
  have hγ₀q := (Order.lt_add_one_iff.mpr le_rfl).le.trans hγ₀
  have hM : (ZFSet.range fun ν : Set.Iic γ₀ ↦ truncSeq γ₀ q.models ν.1) ∩ Q = q.modelsSet ∩ Q :=
    ZFSet.ext fun _ ↦ by
      rw [ZFSet.mem_inter, ZFSet.mem_inter, ZFSet.mem_range, q.mem_modelsSet_iff]
      exact and_congr_left fun hzQ ↦
        ⟨fun ⟨⟨ν, hν⟩, hz⟩ ↦ ⟨ν, hν.trans hγ₀q, (truncSeq_of_le hν).symm.trans hz⟩,
         fun ⟨ν, hν, hz⟩ ↦ let h := hQ ν hν (hz ▸ hzQ); ⟨⟨ν, h⟩, (truncSeq_of_le h).trans hz⟩⟩
  rw [q.restrictZF_def]; refine rawRestrictZF_eq_zfTriple hM ?_ ?_
  · refine ZFSet.ext fun _ ↦ ?_
    rw [ZFSet.mem_zfRestrict_iff, ZFSet.mem_zfRestrict_iff, ZFSet.mem_range, q.mem_sideGraph_iff]
    refine and_congr_left fun ⟨_, hx, _, hxy⟩ ↦ ⟨fun ⟨⟨ν, hν⟩, hz⟩ ↦
      ⟨ν, hν.trans hγ₀q, (congrArg₂ ZFSet.pair (truncSeq_of_le hν)
        (truncSeq_of_le hν)).symm.trans hz⟩, fun ⟨ν, hν, hz⟩ ↦ ?_⟩
    have hνle := hQ ν hν ((ZFSet.pair_injective (hz.trans hxy)).1 ▸ (ZFSet.mem_inter.mp hx).2)
    exact ⟨⟨ν, hνle⟩, (congrArg₂ ZFSet.pair (truncSeq_of_le hνle) (truncSeq_of_le hνle)).trans hz⟩
  · refine ZFSet.ext fun _ ↦ ?_
    rw [ZFSet.mem_inter, ZFSet.mem_inter, ZFSet.mem_sep, q.mem_witnessSet_iff]
    exact and_congr_left fun hzQ ↦
      ⟨fun ⟨_, ν, ⟨hνw, hνle⟩, _, hz⟩ ↦ ⟨ν, hνw, (truncSeq_of_le hνle).symm.trans hz⟩,
       fun ⟨ν, hνw, hz⟩ ↦ let h := hQ ν (q.witness_subset hνw) (hz ▸ hzQ)
        ⟨ZFSet.mem_range.mpr ⟨⟨ν, h⟩, (truncSeq_of_le h).trans hz⟩,
          ν, ⟨hνw, h⟩, h, (truncSeq_of_le h).trans hz⟩⟩

/-- Truncation $q{\restriction}_{M^q_{\gamma_0 + 1}} \in \mathbb{P}[\alpha]$ below a successor
index $\gamma_0 + 1 \le \gamma_q$. -/
noncomputable def GeneralAbrahamCond.truncate {α : Ordinal.{u}} (q : GeneralAbrahamCond α)
    {γ₀ : Ordinal.{u}} (hγ₀ : γ₀ + 1 ≤ q.len) : GeneralAbrahamCond α :=
  have hγ₀q := (Order.lt_add_one_iff.mpr le_rfl).le.trans hγ₀
  { len := γ₀, models := truncSeq γ₀ q.models, side := truncSeq γ₀ q.side
    witness := {ξ ∈ q.witness | ξ ≤ γ₀}
    len_lt := lt_trans ((Order.lt_add_one_iff.mpr le_rfl).trans_le hγ₀) q.len_lt
    models_mem := fun ξ hξ ↦ truncSeq_of_le (f := q.models) hξ ▸ q.models_mem ξ (hξ.trans hγ₀q)
    models_strictMem := fun ξ ζ hlt hζ ↦ by
      rw [truncSeq_of_le (hlt.le.trans hζ), truncSeq_of_le hζ]
      exact q.models_strictMem hlt (hζ.trans hγ₀q)
    models_continuous := fun δ hδ hlim ↦ by
      rw [truncSeq_of_le hδ, q.models_continuous δ (hδ.trans hγ₀q) hlim]
      exact congrArg ZFSet.iUnion (funext fun ξ ↦ (truncSeq_of_le (ξ.2.le.trans hδ)).symm)
    models_gt := fun _ hξ ↦ truncSeq_gt hξ
    side_finite := fun ξ hξ ↦ truncSeq_of_le (f := q.side) hξ ▸ q.side_finite ξ (hξ.trans hγ₀q)
    side_subset_succ := fun ξ hξ ↦ by
      rw [truncSeq_of_le hξ.le, truncSeq_of_le (Order.add_one_le_of_lt hξ)]
      exact q.side_subset_succ ξ (hξ.trans_le hγ₀q)
    side_len_subset := truncSeq_of_le (f := q.side) le_rfl ▸
      (q.side_subset_succ γ₀ ((Order.lt_add_one_iff.mpr le_rfl).trans_le hγ₀)).trans
        (q.models_mem (γ₀ + 1) hγ₀).2.1
    side_gt := fun _ hξ ↦ truncSeq_gt hξ, witness_subset := fun _ h ↦ h.2
    witness_restrict_mem := fun ξ hξ ↦ by
      rw [truncSeq_of_le hξ.2, truncSeq_restrict_eq q hγ₀ fun θ hθ hm ↦
        ((q.models_mem_models_iff hθ (hξ.2.trans hγ₀q)).mp hm).le.trans hξ.2]
      exact q.restrictZF_mem_of_mem_witness hξ.1 }

/-- `q` extends `q.truncate hγ₀` and its ZFC encoding equals
$q{\restriction}_{M^q_{\gamma_0 + 1}}$. -/
theorem GeneralAbrahamCond.truncate_spec {α : Ordinal.{u}} (q : GeneralAbrahamCond α)
    {γ₀ : Ordinal.{u}} (hγ₀ : γ₀ + 1 ≤ q.len) :
    q ≤ q.truncate hγ₀ ∧ (q.truncate hγ₀).toZFSet = q.restrictZF (q.models (γ₀ + 1)) := by
  have hγ₀q := (Order.lt_add_one_iff.mpr le_rfl).le.trans hγ₀
  refine ⟨q.le_of_initial hγ₀q (fun _ hξ ↦ (truncSeq_of_le hξ).symm)
    (fun _ hξ ↦ by have : (q.truncate hγ₀).side _ = q.side _ := truncSeq_of_le hξ; rw [this])
    (fun _ h ↦ h.1), ?_⟩
  have hmem_M : ∀ θ ≤ q.len, q.models θ ∈ q.models (γ₀ + 1) ↔ θ ≤ γ₀ := fun θ hθ ↦
    (q.models_mem_models_iff hθ hγ₀).trans Order.lt_add_one_iff
  rw [← (q.truncate hγ₀).restrictZF_eq_toZFSet_of_subset fun z hz ↦ by
    obtain ⟨ξ, hξ, rfl⟩ := (q.truncate hγ₀).mem_modelsSet_iff.mp hz
    have hξle : ξ ≤ γ₀ := hξ; change truncSeq γ₀ q.models ξ ∈ _; rw [truncSeq_of_le hξle]
    exact (hmem_M ξ (hξle.trans hγ₀q)).mpr hξle, (q.truncate hγ₀).restrictZF_eq_rawRestrictZF]
  exact truncSeq_restrict_eq q hγ₀ fun θ hθ ↦ (hmem_M θ hθ).mp

/-- Because `q : GeneralAbrahamCond α` lies in $H(\omega_1)$,
$q{\restriction}_{N \cap H(\omega_1)} = q{\restriction}_N$. -/
theorem GeneralAbrahamCond.restrictZF_inter_hereditarilyLt_aleph_one {α : Ordinal.{u}}
    (q : GeneralAbrahamCond α) (N : ZFSet.{u}) :
    q.restrictZF (N ∩ H_ (Cardinal.aleph 1)) = q.restrictZF N := by
  have hsub : q.modelsSet ⊆ H_ (Cardinal.aleph 1) := fun _ hz ↦
    let ⟨ξ, hξ, h⟩ := q.mem_modelsSet_iff.mp hz
    h ▸ ZFSet.mem_hereditarilyLt_aleph_one_of_mem_countableElemSubmodels (q.models_mem ξ hξ)
  have hinter : ∀ {X : ZFSet.{u}}, X ⊆ q.modelsSet →
      X ∩ (N ∩ H_ (Cardinal.aleph 1)) = X ∩ N := fun {X} hX ↦ ZFSet.ext fun _ ↦ by
    simp only [ZFSet.mem_inter]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, hsub (hX h1)⟩⟩
  rw [q.restrictZF_def, q.restrictZF_def, hinter fun _ h ↦ h,
    hinter q.witnessSet_subset_modelsSet]

/-- If $q \le p'$ for `towerExtension` and $\zeta \le \beta$ is non-limit, then
$q{\restriction}_{M_\zeta} \in \mathbb{P}[\alpha] \cap M_\zeta$ via `q.truncate hγ₀`. -/
theorem exists_restrict_mem_of_le_towerExtension {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) (p : GeneralAbrahamCond α) {β : Ordinal.{u}}
    (hβ : β < α) {M : Ordinal.{u} → ZFSet.{u}} (hM : IsSubmodelTower β M) (hp : p.toZFSet ∈ M 0)
    {q : GeneralAbrahamCond α} (hq : q ≤ towerExtension hα p hβ hM hp) {ζ : Ordinal.{u}}
    (hζ : ζ ≤ β) (hnlim : ¬ Order.IsSuccLimit ζ) :
    ∃ γ₀ : Ordinal.{u}, ∃ hγ₀ : γ₀ + 1 ≤ q.len, γ₀ + 1 ∈ q.witness ∧ q.models (γ₀ + 1) = M ζ ∧
      (q.truncate hγ₀).toZFSet = q.restrictZF (M ζ) ∧
      q.restrictZF (M ζ) ∈ generalAbrahamPoset α ∩ M ζ := by
  obtain ⟨ξ, hξw, hξM⟩ := q.mem_witnessSet_iff.mp
    (hq.2.2 (mem_towerExtension_witnessSet_of_not_isSuccLimit hα p hβ hM hp hζ hnlim))
  obtain ⟨_, _, _, hpmod0, _⟩ := p.mem_of_toZFSet_mem_of_isTransitive
    (ZFSet.isTransitive_of_mem_countableElemSubmodels (hM.mem_submodels 0 zero_le)) hp
  obtain ⟨ν, hν, hν0⟩ := q.mem_modelsSet_iff.mp (hq.1 (GeneralAbrahamCond.mem_modelsSet_iff.mpr
    ⟨0, zero_le, towerExtension_models_of_le hα p hβ hM hp zero_le⟩))
  have hp0_Mζ := hM.subset_of_le zero_le hζ (hpmod0 0 zero_le)
  have hq0_Mζ : q.models 0 ∈ M ζ := (eq_or_lt_of_le (zero_le : 0 ≤ ν)).elim
    (fun h0 ↦ h0 ▸ hν0 ▸ hp0_Mζ) fun h0ν ↦
      (ZFSet.isTransitive_of_mem_countableElemSubmodels (hM.mem_submodels ζ hζ)).mem_trans
        (hν0 ▸ q.models_strictMem h0ν hν) hp0_Mζ
  obtain ⟨γ₀, rfl⟩ := witness_index_eq_add_one q hξw (hξM.symm ▸ hq0_Mζ)
  have hγ₀ := q.witness_subset hξw
  obtain ⟨_, htrunc_eq⟩ := q.truncate_spec hγ₀; rw [hξM] at htrunc_eq
  exact ⟨γ₀, hγ₀, hξw, hξM, htrunc_eq, ZFSet.mem_inter.mpr
    ⟨mem_generalAbrahamPoset_iff.mpr ⟨q.truncate hγ₀, htrunc_eq⟩,
      hξM ▸ q.restrictZF_mem_of_mem_witness hξw⟩⟩

/-- If $q \le p'$ for `alphaTowerExtension` and $\zeta \le \beta$ is non-limit, then
$q{\restriction}_{N_\zeta} \in \mathbb{P}[\alpha] \cap N_\zeta$. -/
theorem exists_restrict_mem_of_le_alphaTowerExtension {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) {lam : Cardinal.{u}} (hlam : Cardinal.aleph 1 ≤ lam)
    {wo : ↥(H_ lam) → ↥(H_ lam) → Prop} {β : Ordinal.{u}} (hβ : β < α)
    {N : Ordinal.{u} → ZFSet.{u}} (hN : ZFSet.IsAlphaTower lam wo β N) (p : GeneralAbrahamCond α)
    (hp : p.toZFSet ∈ N 0) {q : GeneralAbrahamCond α}
    (hq : q ≤ alphaTowerExtension hα hlam hβ hN p hp) {ζ : Ordinal.{u}} (hζ : ζ ≤ β)
    (hnlim : ¬ Order.IsSuccLimit ζ) :
    q.restrictZF (N ζ) ∈ generalAbrahamPoset α ∩ N ζ := by
  rw [alphaTowerExtension_def] at hq
  obtain ⟨_, _, _, _, _, hmem⟩ := exists_restrict_mem_of_le_towerExtension hα p hβ
    (isSubmodelTower_inter_of_isAlphaTower hlam hN)
    (ZFSet.mem_inter.mpr ⟨hp, p.toZFSet_mem_hereditarilyLt_aleph_one⟩) hq hζ hnlim
  rw [q.restrictZF_inter_hereditarilyLt_aleph_one] at hmem
  exact ZFSet.mem_inter.mpr ⟨(ZFSet.mem_inter.mp hmem).1,
    (ZFSet.mem_inter.mp (ZFSet.mem_inter.mp hmem).2).1⟩

private lemma amalgamate_restrict_mem {α : Ordinal.{u}} (q : GeneralAbrahamCond α)
    {γ₀ : Ordinal.{u}} (hγ₀ : γ₀ + 1 ≤ q.len) (hγ₀w : γ₀ + 1 ∈ q.witness)
    (r : GeneralAbrahamCond α) (hrM : r.toZFSet ∈ q.models (γ₀ + 1)) (hrq : r ≤ q.truncate hγ₀)
    {η : Ordinal.{u}} (hη : η ≤ q.len - (γ₀ + 1)) (hbw : (γ₀ + 1) + η ∈ q.witness) :
    rawRestrictZF (r.len + 1 + (q.len - (γ₀ + 1))) (r.concatModels (q.len - (γ₀ + 1))
        fun ν ↦ q.models ((γ₀ + 1) + ν))
      (r.concatSide (q.len - (γ₀ + 1)) fun ν ↦ q.side ((γ₀ + 1) + ν))
      (r.concatWitness {ν | ν ≤ q.len - (γ₀ + 1) ∧ (γ₀ + 1) + ν ∈ q.witness})
      (q.models ((γ₀ + 1) + η)) ∈ q.models ((γ₀ + 1) + η) := by
  let b := γ₀ + 1; let τ := q.len - b
  have hbτ : b + τ = q.len := Ordinal.add_sub_cancel_of_le hγ₀
  have hle_q : ∀ {ν}, ν ≤ τ → b + ν ≤ q.len := fun hν ↦ hbτ ▸ (add_le_add_iff_left b).mpr hν
  have hM_tr := ZFSet.isTransitive_of_mem_countableElemSubmodels (q.models_mem b hγ₀)
  rcases eq_or_lt_of_le (zero_le : 0 ≤ η) with rfl | _
  · exact concat_restrict_base r (fun ν ↦ q.models (b + ν)) (fun ν ↦ q.side (b + ν))
      {ν | ν ≤ τ ∧ b + ν ∈ q.witness} (fun _ h ↦ h.1) (by simpa only [add_zero] using hM_tr)
      (by simpa only [add_zero] using hrM) fun ν hν hmem ↦ ZFSet.mem_irrefl (q.models (b + ν))
        (q.models_subset_of_le le_self_add (hle_q hν) (by simpa only [add_zero] using hmem))
  · obtain ⟨hrM_set, hrF_set, hrW_set, hrmod, _⟩ := r.mem_of_toZFSet_mem_of_isTransitive hM_tr hrM
    let Q := q.models (b + η); have hbη := hle_q hη
    have hsubQ := q.models_subset_of_le le_self_add hbη
    have hQ_elem := (q.models_mem (b + η) hbη).2
    obtain ⟨hqM_Q, hqF_Q, hqW_Q⟩ := mem_of_zfTriple_mem_of_isTransitive
      (ZFSet.isTransitive_of_mem_countableElemSubmodels (q.models_mem (b + η) hbη))
      (q.restrictZF_def _ ▸ q.restrictZF_mem_of_mem_witness hbw)
    obtain ⟨_, htruncF_M, _⟩ := (q.truncate hγ₀).mem_of_toZFSet_mem_of_isTransitive hM_tr
      ((q.truncate_spec hγ₀).2 ▸ q.restrictZF_mem_of_mem_witness hγ₀w)
    have h0 := Cardinal.aleph0_lt_aleph_one.le
    rw [rawRestrictZF_concat_eq r (fun ν ↦ q.models (b + ν)) (fun ν ↦ q.side (b + ν))
      {ν | ν ≤ τ ∧ b + ν ∈ q.witness} (fun _ h ↦ h.1) (M₀ := r.modelsSet ∪ (q.modelsSet ∩ Q))
      (F₀ := r.sideGraph ∪
        (ZFSet.zfRestrict q.sideGraph (q.modelsSet ∩ Q) \ (q.truncate hγ₀).sideGraph))
      (W₀ := r.witnessSet ∪ (q.witnessSet ∩ Q))]
    · exact zfTriple_mem_elem hQ_elem (elemSubmodel_union_mem h0 hQ_elem (hsubQ hrM_set) hqM_Q)
        (elemSubmodel_union_mem h0 hQ_elem (hsubQ hrF_set)
          (elemSubmodel_sdiff_mem hQ_elem hqF_Q (hsubQ htruncF_M)))
        (elemSubmodel_union_mem h0 hQ_elem (hsubQ hrW_set) hqW_Q)
    · exact fun _ ↦ by
        rw [ZFSet.mem_union, ZFSet.mem_inter, q.mem_modelsSet_iff]
        refine ⟨fun ⟨h, hzQ⟩ ↦ h.elim .inl fun ⟨ν, hν, hz⟩ ↦ .inr ⟨⟨b + ν, hle_q hν, hz⟩, hzQ⟩,
          fun h ↦ h.elim (fun hrz ↦ let ⟨ν, hν, h⟩ := r.mem_modelsSet_iff.mp hrz
            ⟨.inl hrz, h ▸ hsubQ (hrmod ν hν)⟩) fun ⟨⟨θ, hθ, h⟩, hzQ⟩ ↦ ?_⟩
        rcases le_or_gt θ γ₀ with hθle | hθgt
        · exact ⟨.inl (hrq.1 <| (q.truncate hγ₀).mem_modelsSet_iff.mpr
            ⟨θ, hθle, h ▸ truncSeq_of_le hθle⟩), hzQ⟩
        · have hθ_eq := (Ordinal.add_sub_cancel_of_le (Order.add_one_le_of_lt hθgt)).symm
          exact ⟨.inr ⟨θ - b, (add_le_add_iff_left b).mp (hθ_eq ▸ hbτ ▸ hθ),
            (congrArg q.models hθ_eq.symm).trans h⟩, hzQ⟩
    · exact fun _ ↦ by
        rw [ZFSet.mem_union, ZFSet.mem_sdiff, ZFSet.mem_zfRestrict_iff, q.mem_sideGraph_iff]
        refine ⟨fun ⟨h, x, hx, y, hxy⟩ ↦ h.elim .inl fun ⟨ν, hν, hp'⟩ ↦ ?_, ?_⟩
        · obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective (hp'.trans hxy)
          have hνQ : q.models (b + ν) ∈ Q := (ZFSet.mem_union.mp hx).elim
            (fun hrz ↦ let ⟨μ, hμ, h⟩ := r.mem_modelsSet_iff.mp hrz; h ▸ hsubQ (hrmod μ hμ))
            fun hqz ↦ (ZFSet.mem_inter.mp hqz).2
          refine .inr ⟨⟨⟨b + ν, hle_q hν, hp'⟩, q.models (b + ν), ZFSet.mem_inter.mpr
            ⟨q.mem_modelsSet_iff.mpr ⟨b + ν, hle_q hν, rfl⟩, hνQ⟩, _, hp'.symm⟩,
            fun htr_mem ↦ ?_⟩
          obtain ⟨θ, hθ, hp_eq⟩ := (q.truncate hγ₀).mem_sideGraph_iff.mp htr_mem
          have hθ' : θ ≤ γ₀ := hθ; change ZFSet.pair (truncSeq γ₀ q.models θ) _ = _ at hp_eq
          rw [truncSeq_of_le hθ'] at hp_eq
          exact not_add_one_add_le γ₀ ν ((q.models_inj_of_le
            (hθ'.trans ((Order.lt_add_one_iff.mpr le_rfl).le.trans hγ₀)) (hle_q hν)
            (ZFSet.pair_injective (hp_eq.trans hp'.symm)).1) ▸ hθ')
        · rintro (hrz | ⟨⟨⟨θ, hθ, rfl⟩, x, hx, y, hxy⟩, hnot_tr⟩)
          · obtain ⟨ν, hν, rfl⟩ := r.mem_sideGraph_iff.mp hrz
            exact ⟨.inl hrz, r.models ν, ZFSet.mem_union.mpr
              (.inl (r.mem_modelsSet_iff.mpr ⟨ν, hν, rfl⟩)), r.side ν, rfl⟩
          · obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hxy
            have hθgt : γ₀ < θ := lt_of_not_ge fun hθle ↦ hnot_tr <|
              (q.truncate hγ₀).mem_sideGraph_iff.mpr ⟨θ, hθle,
                congrArg₂ ZFSet.pair (truncSeq_of_le hθle) (truncSeq_of_le hθle)⟩
            have hθ_eq := (Ordinal.add_sub_cancel_of_le (Order.add_one_le_of_lt hθgt)).symm
            exact ⟨.inr ⟨θ - b, (add_le_add_iff_left b).mp (hθ_eq ▸ hbτ ▸ hθ), by rw [← hθ_eq]⟩,
              q.models θ, ZFSet.mem_union.mpr (.inr hx), q.side θ, rfl⟩
    · exact fun _ ↦ by
        rw [ZFSet.mem_union, ZFSet.mem_inter, q.mem_witnessSet_iff]
        refine ⟨fun ⟨h, hzQ⟩ ↦ h.elim .inl fun ⟨ν, ⟨_, hbw'⟩, hz⟩ ↦
            .inr ⟨⟨b + ν, hbw', hz⟩, hzQ⟩,
          fun h ↦ h.elim (fun hrz ↦ let ⟨ν, hνw, h⟩ := r.mem_witnessSet_iff.mp hrz
            ⟨.inl hrz, h ▸ hsubQ (hrmod ν (r.witness_subset hνw))⟩)
            fun ⟨⟨θ, hθw, h⟩, hzQ⟩ ↦ ?_⟩
        rcases le_or_gt θ γ₀ with hθle | hθgt
        · exact ⟨.inl (hrq.2.2 <| (q.truncate hγ₀).mem_witnessSet_iff.mpr
            ⟨θ, ⟨hθw, hθle⟩, h ▸ truncSeq_of_le hθle⟩), hzQ⟩
        · have hθ_eq := (Ordinal.add_sub_cancel_of_le (Order.add_one_le_of_lt hθgt)).symm
          exact ⟨.inr ⟨θ - b, ⟨(add_le_add_iff_left b).mp
            (hθ_eq ▸ hbτ ▸ q.witness_subset hθw), hθ_eq ▸ hθw⟩,
            (congrArg q.models hθ_eq.symm).trans h⟩, hzQ⟩

/-- Amalgamated condition $s \in \mathbb{P}[\alpha]$ combining $r \in \mathbb{P}[\alpha] \cap
M^q_{\gamma_0 + 1}$ ($r \le q{\restriction}_{M^q_{\gamma_0+1}}$) with $q$. -/
noncomputable def amalgamateSubmodel {α : Ordinal.{u}} (hα : IsInfAddIndecomposableCountable α)
    (q : GeneralAbrahamCond α) {γ₀ : Ordinal.{u}} (hγ₀ : γ₀ + 1 ≤ q.len)
    (hγ₀w : γ₀ + 1 ∈ q.witness) (r : GeneralAbrahamCond α) (hrM : r.toZFSet ∈ q.models (γ₀ + 1))
    (hrq : r ≤ q.truncate hγ₀) : GeneralAbrahamCond α :=
  r.concat hα ((Ordinal.sub_le.mpr (le_add_self : q.len ≤ (γ₀ + 1) + q.len)).trans_lt q.len_lt)
    (fun η ↦ q.models ((γ₀ + 1) + η)) (fun η ↦ q.side ((γ₀ + 1) + η))
    {η | η ≤ q.len - (γ₀ + 1) ∧ (γ₀ + 1) + η ∈ q.witness}
    (fun _ hη ↦ q.models_mem _
      ((Ordinal.add_sub_cancel_of_le hγ₀) ▸ (add_le_add_iff_left _).mpr hη))
    (fun _ _ hlt hν ↦ q.models_strictMem ((add_lt_add_iff_left _).mpr hlt)
      ((Ordinal.add_sub_cancel_of_le hγ₀) ▸ (add_le_add_iff_left _).mpr hν))
    (fun δ hδ hlim ↦ by
      rw [q.models_continuous ((γ₀ + 1) + δ) ((Ordinal.add_sub_cancel_of_le hγ₀) ▸
        (add_le_add_iff_left _).mpr hδ) (isSuccLimit_add (γ₀ + 1) hlim)]
      ext z; simp only [ZFSet.mem_iUnion]
      refine ⟨fun ⟨⟨θ, hθ⟩, hzθ⟩ ↦ ?_, fun ⟨⟨η, hη⟩, hzη⟩ ↦
        ⟨⟨(γ₀ + 1) + η, Set.mem_Iio.mpr ((add_lt_add_iff_left _).mpr hη)⟩, hzη⟩⟩
      rcases lt_or_ge θ (γ₀ + 1) with hθlt | hθge
      · exact ⟨⟨0, pos_iff_ne_zero.mpr hlim.ne_bot⟩, by
          dsimp; rw [add_zero]; exact (ZFSet.isTransitive_of_mem_countableElemSubmodels
            (q.models_mem _ hγ₀)).mem_trans hzθ (q.models_strictMem hθlt hγ₀)⟩
      · have hθ_eq := (Ordinal.add_sub_cancel_of_le hθge).symm
        exact ⟨⟨θ - (γ₀ + 1), (add_lt_add_iff_left _).mp (hθ_eq ▸ (Set.mem_Iio.mp hθ))⟩,
          by dsimp; change z ∈ q.models θ at hzθ; rwa [← hθ_eq]⟩)
    (by simpa only [add_zero] using hrM)
    (fun _ hη ↦ q.side_finite _
      ((Ordinal.add_sub_cancel_of_le hγ₀) ▸ (add_le_add_iff_left _).mpr hη))
    (fun _ hη ↦ add_assoc (γ₀ + 1) _ 1 ▸ q.side_subset_succ _
      ((Ordinal.add_sub_cancel_of_le hγ₀) ▸ (add_lt_add_iff_left _).mpr hη))
    (by rw [Ordinal.add_sub_cancel_of_le hγ₀]; exact q.side_len_subset)
    (fun _ h ↦ h.1) fun _ ⟨hη, hbw⟩ ↦ amalgamate_restrict_mem q hγ₀ hγ₀w r hrM hrq hη hbw

/-- `amalgamateSubmodel` extends both $r$ and $q$. -/
theorem amalgamateSubmodel_le {α : Ordinal.{u}} (hα : IsInfAddIndecomposableCountable α)
    (q : GeneralAbrahamCond α) {γ₀ : Ordinal.{u}} (hγ₀ : γ₀ + 1 ≤ q.len)
    (hγ₀w : γ₀ + 1 ∈ q.witness) (r : GeneralAbrahamCond α) (hrM : r.toZFSet ∈ q.models (γ₀ + 1))
    (hrq : r ≤ q.truncate hγ₀) :
    amalgamateSubmodel hα q hγ₀ hγ₀w r hrM hrq ≤ r ∧
    amalgamateSubmodel hα q hγ₀ hγ₀w r hrM hrq ≤ q := by
  let s := amalgamateSubmodel hα q hγ₀ hγ₀w r hrM hrq
  let a := r.len + 1; let b := γ₀ + 1; let τ := q.len - b
  have hbτ : b + τ = q.len := Ordinal.add_sub_cancel_of_le hγ₀
  have hslen : s.len = a + τ := r.concat_len _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hsmod : s.models = r.concatModels τ fun ν ↦ q.models (b + ν) :=
    r.concat_models _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hsside : s.side = r.concatSide τ fun ν ↦ q.side (b + ν) :=
    r.concat_side _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hswit : s.witness = r.concatWitness {η | η ≤ τ ∧ b + η ∈ q.witness} :=
    r.concat_witness _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hm_le : ∀ ξ ≤ r.len, s.models ξ = r.models ξ :=
    fun _ h ↦ hsmod ▸ r.concatModels_of_le h
  have hs_le : ∀ ξ ≤ r.len, s.side ξ = r.side ξ :=
    fun _ h ↦ hsside ▸ r.concatSide_of_le h
  have hs_r : s ≤ r := GeneralAbrahamCond.le_of_initial
    (hslen ▸ ((Order.lt_add_one_iff.mpr le_rfl).le.trans le_self_add)) hm_le
    (fun ξ hξ ↦ by rw [hs_le ξ hξ]) fun _ h ↦ hswit ▸ r.mem_concatWitness_iff.mpr (.inl h)
  have hmap : ∀ ξ ≤ q.len, ∃ ζ ≤ s.len,
      s.models ζ = q.models ξ ∧ q.side ξ ⊆ s.side ζ ∧ (ξ ∈ q.witness → ζ ∈ s.witness) :=
    fun ξ hξ ↦ (le_or_gt ξ γ₀).elim (fun hξle ↦ by
      have htr_m : (q.truncate hγ₀).models ξ = q.models ξ := truncSeq_of_le hξle
      have htr_s : (q.truncate hγ₀).side ξ = q.side ξ := truncSeq_of_le hξle
      obtain ⟨ν, hν, hνeq⟩ := r.mem_modelsSet_iff.mp
        (hrq.1 ((q.truncate hγ₀).mem_modelsSet_iff.mpr ⟨ξ, hξle, htr_m⟩))
      refine ⟨ν, hν.trans (hslen ▸ ((Order.lt_add_one_iff.mpr le_rfl).le.trans le_self_add)),
        (hm_le ν hν).trans hνeq, ?_, fun hξw ↦ hswit ▸ r.mem_concatWitness_iff.mpr (.inl ?_)⟩
      · rw [hs_le ν hν, ← htr_s]; exact hrq.2.1 ξ hξle ν hν (hνeq.trans htr_m.symm)
      · obtain ⟨μ, hμw, hμeq⟩ := r.mem_witnessSet_iff.mp (hrq.2.2 <|
          (q.truncate hγ₀).mem_witnessSet_iff.mpr ⟨ξ, ⟨hξw, hξle⟩, htr_m⟩)
        exact r.models_inj_of_le hν (r.witness_subset hμw) (hνeq.trans hμeq.symm) ▸ hμw)
      fun hξgt ↦ by
        have hξ_eq := (Ordinal.add_sub_cancel_of_le (Order.add_one_le_of_lt hξgt)).symm
        have hη : ξ - b ≤ τ := (add_le_add_iff_left b).mp (hξ_eq ▸ hbτ ▸ hξ)
        have hs' : s.side (a + (ξ - b)) = q.side (b + (ξ - b)) :=
          hsside ▸ r.concatSide_add (S := fun ν ↦ q.side (b + ν)) hη
        exact ⟨a + (ξ - b), hslen ▸ (add_le_add_iff_left a).mpr hη,
          (hsmod ▸ r.concatModels_add (T := fun ν ↦ q.models (b + ν)) hη).trans
            (congrArg q.models hξ_eq.symm),
          by rw [hs', ← hξ_eq], fun hξw ↦ hswit ▸
            r.mem_concatWitness_iff.mpr (.inr ⟨ξ - b, ⟨hη, hξ_eq ▸ hξw⟩, rfl⟩)⟩
  refine ⟨hs_r, fun z hz ↦ ?_, fun ξ hξ ζ hζ heq ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨ξ, hξ, rfl⟩ := q.mem_modelsSet_iff.mp hz
    obtain ⟨ζ, hζ, hζeq, _⟩ := hmap ξ hξ; exact s.mem_modelsSet_iff.mpr ⟨ζ, hζ, hζeq⟩
  · obtain ⟨ν, hν, hνeq, hsub, _⟩ := hmap ξ hξ
    exact s.models_inj_of_le hζ hν (heq.trans hνeq.symm) ▸ hsub
  · obtain ⟨ξ, hξw, rfl⟩ := q.mem_witnessSet_iff.mp hz
    obtain ⟨ζ, _, hζeq, _, hζw⟩ := hmap ξ (q.witness_subset hξw)
    exact s.mem_witnessSet_iff.mpr ⟨ζ, hζw hξw, hζeq⟩

/-- Strong $(N, \mathbb{P}[\alpha])$-genericity depends only on $N \cap H(\omega_1)$. -/
theorem isZFStrongGeneric_generalAbraham_inter_iff {α : Ordinal.{u}} {N q : ZFSet.{u}} :
    ZFSet.IsZFStrongGeneric (generalAbrahamPoset α) (generalAbrahamLe α) N q ↔
      ZFSet.IsZFStrongGeneric (generalAbrahamPoset α) (generalAbrahamLe α)
        (N ∩ H_ (Cardinal.aleph 1)) q := by
  have hsub := generalAbrahamPoset_subset_hereditarilyLt_aleph_one α
  have hP : generalAbrahamPoset α ∩ (N ∩ H_ (Cardinal.aleph 1)) = generalAbrahamPoset α ∩ N :=
    ZFSet.ext fun _ ↦ by
      simp only [ZFSet.mem_inter]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, hsub h1⟩⟩
  have hL : generalAbrahamLe α ∩ ((N ∩ H_ (Cardinal.aleph 1)).prod (N ∩ H_ (Cardinal.aleph 1))) =
      generalAbrahamLe α ∩ (N.prod N) := ZFSet.ext fun z ↦ by
    simp only [ZFSet.mem_inter]; refine and_congr_right fun h1 ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · obtain ⟨_, ha, _, hb, rfl⟩ := ZFSet.mem_prod.mp hz
      exact ZFSet.pair_mem_prod.mpr ⟨(ZFSet.mem_inter.mp ha).1, (ZFSet.mem_inter.mp hb).1⟩
    · obtain ⟨_, ha, _, hb, rfl⟩ := ZFSet.mem_prod.mp hz
      obtain ⟨haP, hbP⟩ := ZFSet.pair_mem_prod.mp ((isZFPreorder_generalAbraham α).1 h1)
      exact ZFSet.pair_mem_prod.mpr
        ⟨ZFSet.mem_inter.mpr ⟨ha, hsub haP⟩, ZFSet.mem_inter.mpr ⟨hb, hsub hbP⟩⟩
  simp only [ZFSet.isZFStrongGeneric_iff, hP, hL]

/-- `towerExtension` is strongly $(M_\zeta, \mathbb{P}[\alpha])$-generic for non-limit
$\zeta \le \beta$. -/
theorem isZFStrongGeneric_towerExtension_of_not_isSuccLimit {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) (p : GeneralAbrahamCond α) {β : Ordinal.{u}}
    (hβ : β < α) {M : Ordinal.{u} → ZFSet.{u}} (hM : IsSubmodelTower β M) (hp : p.toZFSet ∈ M 0)
    {ζ : Ordinal.{u}} (hζ : ζ ≤ β) (hnlim : ¬ Order.IsSuccLimit ζ) :
    ZFSet.IsZFStrongGeneric (generalAbrahamPoset α) (generalAbrahamLe α) (M ζ)
      (towerExtension hα p hβ hM hp).toZFSet := by
  let p' := towerExtension hα p hβ hM hp
  refine ⟨mem_generalAbrahamPoset_iff.mpr ⟨p', rfl⟩, fun D hD qZF _ hqp' ↦ ?_⟩
  obtain ⟨q, p'', hqle, rfl, hp''eq⟩ := pair_mem_generalAbrahamLe_iff.mp hqp'
  obtain rfl := GeneralAbrahamCond.toZFSet_injective hp''eq
  obtain ⟨γ₀, hγ₀, hγ₀w, hMζ_eq, htrunc_eq, hrest_mem⟩ :=
    exists_restrict_mem_of_le_towerExtension hα p hβ hM hp hqle hζ hnlim
  obtain ⟨rZF, hrD, hr_le⟩ := hD.2.1 (q.restrictZF (M ζ)) hrest_mem
  obtain ⟨hrP, hrM⟩ := ZFSet.mem_inter.mp (hD.1 hrD)
  obtain ⟨r, q_tr, hrq_le, rfl, hq_tr_eq⟩ :=
    pair_mem_generalAbrahamLe_iff.mp (ZFSet.mem_inter.mp hr_le).1
  obtain rfl : q_tr = q.truncate hγ₀ :=
    GeneralAbrahamCond.toZFSet_injective (hq_tr_eq.trans htrunc_eq.symm)
  let s := amalgamateSubmodel hα q hγ₀ hγ₀w r (hMζ_eq.symm ▸ hrM) hrq_le
  obtain ⟨hsr, hsq⟩ := amalgamateSubmodel_le hα q hγ₀ hγ₀w r (hMζ_eq.symm ▸ hrM) hrq_le
  exact ⟨r.toZFSet, hrD, hrP, s.toZFSet, mem_generalAbrahamPoset_iff.mpr ⟨s, rfl⟩,
    pair_mem_generalAbrahamLe_iff.mpr ⟨s, q, hsq, rfl, rfl⟩,
    pair_mem_generalAbrahamLe_iff.mpr ⟨s, r, hsr, rfl, rfl⟩⟩

/-- `alphaTowerExtension` is strongly $(N_\zeta, \mathbb{P}[\alpha])$-generic for non-limit
$\zeta \le \beta$. -/
theorem isZFStrongGeneric_alphaTowerExtension_of_not_isSuccLimit {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) {lam : Cardinal.{u}} (hlam : Cardinal.aleph 1 ≤ lam)
    {wo : ↥(H_ lam) → ↥(H_ lam) → Prop} {β : Ordinal.{u}} (hβ : β < α)
    {N : Ordinal.{u} → ZFSet.{u}} (hN : ZFSet.IsAlphaTower lam wo β N) (p : GeneralAbrahamCond α)
    (hp : p.toZFSet ∈ N 0) {ζ : Ordinal.{u}} (hζ : ζ ≤ β) (hnlim : ¬ Order.IsSuccLimit ζ) :
    ZFSet.IsZFStrongGeneric (generalAbrahamPoset α) (generalAbrahamLe α) (N ζ)
      (alphaTowerExtension hα hlam hβ hN p hp).toZFSet := by
  rw [alphaTowerExtension_def, isZFStrongGeneric_generalAbraham_inter_iff]
  exact isZFStrongGeneric_towerExtension_of_not_isSuccLimit hα p hβ
    (isSubmodelTower_inter_of_isAlphaTower hlam hN) _ hζ hnlim

/-- Inductive genericity of `alphaTowerExtension` across all $\zeta \le \beta$. -/
theorem isZFTowerGeneric_alphaTowerExtension {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) {lam : Cardinal.{u}} (hlam : Cardinal.aleph 1 ≤ lam)
    {wo : ↥(H_ lam) → ↥(H_ lam) → Prop} {β : Ordinal.{u}} (hβ : β < α)
    {N : Ordinal.{u} → ZFSet.{u}} (hN : ZFSet.IsAlphaTower lam wo β N)
    (hpSet : generalAbrahamPoset α ∈ N 0) (hleSet : generalAbrahamLe α ∈ N 0)
    (p : GeneralAbrahamCond α) (hp : p.toZFSet ∈ N 0) :
    ZFSet.IsZFTowerGeneric (generalAbrahamPoset α) (generalAbrahamLe α) β N
      (alphaTowerExtension hα hlam hβ hN p hp).toZFSet := by
  let p' := alphaTowerExtension hα hlam hβ hN p hp
  have hp'P : p'.toZFSet ∈ generalAbrahamPoset α := mem_generalAbrahamPoset_iff.mpr ⟨p', rfl⟩
  refine ⟨hp'P, fun ζ hζ ↦ ?_⟩
  induction ζ using WellFoundedLT.induction with
  | ind ζ ih =>
    exact (em (Order.IsSuccLimit ζ)).elim
      (fun hlim ↦ hN.isZFGenericCond_of_isSuccLimit hζ hlim hp'P fun η hη ↦
        ih η hη (hη.le.trans hζ))
      fun hnl ↦ (isZFStrongGeneric_alphaTowerExtension_of_not_isSuccLimit hα hlam hβ hN p hp hζ
        hnl).isZFGenericCond hN.reg (hN.isElemSubmodelIn hζ)
        (hN.subset_of_le hlam zero_le hζ hpSet) (hN.subset_of_le hlam zero_le hζ hleSet)

/-- Property $(\ast)^{\beta, \mathcal{N}}_{p'}$ for $\beta < \alpha$: every
$p \in \mathbb{P}[\alpha] \cap N_0$ has an extension $p' \le p$ that is strongly
$(N_\zeta, \mathbb{P}[\alpha])$-generic at every non-limit $\zeta \le \beta$ and tower-generic
along $\mathcal{N}$. -/
theorem exists_star_extension_generalAbraham {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) {lam : Cardinal.{u}} (hlam : Cardinal.aleph 1 ≤ lam)
    {wo : ↥(H_ lam) → ↥(H_ lam) → Prop} {β : Ordinal.{u}} (hβ : β < α)
    {N : Ordinal.{u} → ZFSet.{u}} (hN : ZFSet.IsAlphaTower lam wo β N)
    (hpSet : generalAbrahamPoset α ∈ N 0) (hleSet : generalAbrahamLe α ∈ N 0)
    {pZF : ZFSet.{u}} (hpP : pZF ∈ generalAbrahamPoset α) (hpN : pZF ∈ N 0) :
    ∃ p'ZF : ZFSet.{u}, ZFSet.pair p'ZF pZF ∈ generalAbrahamLe α ∧
      (∀ ζ ≤ β, ¬ Order.IsSuccLimit ζ →
        ZFSet.IsZFStrongGeneric (generalAbrahamPoset α) (generalAbrahamLe α) (N ζ) p'ZF) ∧
      ZFSet.IsZFTowerGeneric (generalAbrahamPoset α) (generalAbrahamLe α) β N p'ZF := by
  obtain ⟨p, rfl⟩ := mem_generalAbrahamPoset_iff.mp hpP
  let p' := alphaTowerExtension hα hlam hβ hN p hpN
  exact ⟨p'.toZFSet, pair_mem_generalAbrahamLe_iff.mpr
      ⟨p', p, alphaTowerExtension_le hα hlam hβ hN p hpN, rfl, rfl⟩,
    fun _ hζ hnlim ↦
      isZFStrongGeneric_alphaTowerExtension_of_not_isSuccLimit hα hlam hβ hN p hpN hζ hnlim,
    isZFTowerGeneric_alphaTowerExtension hα hlam hβ hN hpSet hleSet p hpN⟩

/-- Any large enough regular cardinal $\lambda$ for `generalAbrahamPoset α` ($0 < \alpha$)
satisfies $\aleph_1 < \lambda$. -/
theorem aleph_one_lt_of_isLargeEnoughRegCard_generalAbraham {α : Ordinal.{u}} (hα : 0 < α)
    {lam : Cardinal.{u}} (hlam : ZFSet.IsLargeEnoughRegCard (generalAbrahamPoset α) lam) :
    Cardinal.aleph 1 < lam :=
  hlam.aleph_one_lt (Cardinal.aleph0_lt_aleph_one.le.trans (not_lt.mp
    (mt ZFSet.mem_hereditarilyLt_iff.mpr
      (not_generalAbrahamPoset_mem_hereditarilyLt_aleph_one hα))))

/-- $\mathbb{P}[\alpha]$ is $\beta$-proper for every $\beta < \alpha$. -/
theorem isZFAlphaProper_generalAbraham_of_lt {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) {β : Ordinal.{u}} (hβ : β < α) :
    ZFSet.IsZFAlphaProper (generalAbrahamPoset α) (generalAbrahamLe α) β :=
  ⟨hβ.trans hα.lt_omega_one, fun _ _ _ hlam _ hN hpSet hleSet _ hpP hpN ↦
    let ⟨p'ZF, hle, _, htg⟩ := exists_star_extension_generalAbraham hα
      (aleph_one_lt_of_isLargeEnoughRegCard_generalAbraham hα.pos hlam).le
      hβ hN hpSet hleSet hpP hpN
    ⟨p'ZF, hle, htg⟩⟩

/-- $\mathbb{P}[\alpha]$ is $<\alpha$-proper. -/
theorem isZFLtAlphaProper_generalAbraham {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) :
    ZFSet.IsZFLtAlphaProper (generalAbrahamPoset α) (generalAbrahamLe α) α :=
  fun _ hβ ↦ isZFAlphaProper_generalAbraham_of_lt hα hβ

/-- Strong properness (`ZFSet.IsZFStrongProper`) of $\mathbb{P}[\alpha]$. -/
theorem isZFStrongProper_generalAbraham {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) :
    ZFSet.IsZFStrongProper (generalAbrahamPoset α) (generalAbrahamLe α) := fun lam wo hlam ↦ by
  have h1 := (aleph_one_lt_of_isLargeEnoughRegCard_generalAbraham hα.pos hlam).le
  obtain ⟨𝒞, h𝒞_club, h𝒞⟩ := ZFSet.exists_club_countable_isWOElemSubmodelIn_mem₂ hlam.1.pos wo
    hlam.mem_hereditarilyLt (hlam.prod_mem_hereditarilyLt (isZFPreorder_generalAbraham α).1)
  refine ⟨𝒞, h𝒞_club, fun Z hZ ↦ ?_⟩; obtain ⟨hN_cnt, hN_wo, hpSet, hleSet, _⟩ := h𝒞 Z hZ
  refine ⟨hN_wo, hpSet, hleSet, fun pZF hpP hpN ↦ ?_⟩
  have hT : ZFSet.IsAlphaTower lam wo 0 (fun _ ↦ ZFSet.range fun x : Z ↦ x.1.val) :=
    { reg := hlam.1
      lt_omega_one := (Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_aleph_one.le).bot_lt
      countable := fun _ _ ↦ hN_cnt, elem := fun _ _ ↦ hN_wo
      alpha_mem := Ordinal.toZFSet_zero ▸ hN_wo.isElemSubmodelIn.empty_mem hlam.1.pos
      succ_mem := fun _ hζ ↦ (not_lt_zero hζ).elim, prefix_mem := fun _ hξ ↦ (not_lt_zero hξ).elim
      limit_eq := fun δ hδ hlim ↦ absurd (le_zero_iff.mp hδ ▸ hlim) Ordinal.not_isSuccLimit_zero }
  obtain ⟨p, rfl⟩ := mem_generalAbrahamPoset_iff.mp hpP
  let p' := alphaTowerExtension hα h1 hα.pos hT p hpN
  exact ⟨p'.toZFSet, pair_mem_generalAbrahamLe_iff.mpr
      ⟨p', p, alphaTowerExtension_le hα h1 hα.pos hT p hpN, rfl, rfl⟩,
    isZFStrongGeneric_alphaTowerExtension_of_not_isSuccLimit hα h1 hα.pos hT p hpN le_rfl
      Ordinal.not_isSuccLimit_zero⟩

/-- Set-theoretic properness (`ZFSet.IsZFProper`) of $\mathbb{P}[\alpha]$. -/
theorem isZFProper_generalAbraham {α : Ordinal.{u}} (hα : IsInfAddIndecomposableCountable α) :
    ZFSet.IsZFProper (generalAbrahamPoset α) (generalAbrahamLe α) :=
  (isZFStrongProper_generalAbraham hα).isZFProper

/-- Ambient forcing properness (`Forcing.IsProper`) of `GeneralAbrahamCond α`. -/
theorem isProper_generalAbrahamCond {α : Ordinal.{u}} (hα : IsInfAddIndecomposableCountable α) :
    Forcing.IsProper (GeneralAbrahamCond α) :=
  (Forcing.isDenseEmbedding_of_orderIso (generalAbrahamOrderIso α)).isProper_iff.mpr
    (isZFProper_generalAbraham hα).isProper

/-- For every infinite additively indecomposable countable ordinal $\alpha$, the forcing
$\mathbb{P}[\alpha]$ is $<\alpha$-proper (`ZFSet.IsZFLtAlphaProper`) and not $\alpha$-proper
(`¬ ZFSet.IsZFAlphaProper`). -/
theorem generalAbraham_lt_alpha_proper_and_not_alpha_proper {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) :
    ZFSet.IsZFLtAlphaProper (generalAbrahamPoset α) (generalAbrahamLe α) α ∧
      ¬ ZFSet.IsZFAlphaProper (generalAbrahamPoset α) (generalAbrahamLe α) α :=
  ⟨isZFLtAlphaProper_generalAbraham hα, not_isZFAlphaProper_generalAbraham hα⟩

/-! ### Formalization-Note Counterexamples (Finite $\alpha = 0, 1$ and $\mathcal{S}$-Membership) -/

/-- Every $M \in \mathcal{S}$ lies in $H(\omega_1)$ and therefore cannot contain
`generalAbrahamPoset α` ($\alpha > 0$) as an element. -/
theorem generalAbrahamPoset_notMem_of_mem_countableElemSubmodels {α : Ordinal.{u}} (hα : 0 < α)
    {M : ZFSet.{u}} (hM : M ∈ ZFSet.countableElemSubmodels) : generalAbrahamPoset α ∉ M :=
  fun hmem ↦ not_generalAbrahamPoset_mem_hereditarilyLt_aleph_one hα (hM.2.1 hmem)

/-- For $\alpha > 0$, no `ZFSet.IsAlphaTower lam wo β N` ($\aleph_1 \le \lambda$) with
`generalAbrahamPoset α ∈ N 0` consists of elements of $\mathcal{S}$. -/
theorem alphaTower_notMem_countableElemSubmodels_of_generalAbrahamPoset_mem {α : Ordinal.{u}}
    (hα : 0 < α) {lam : Cardinal.{u}} (hlam : Cardinal.aleph 1 ≤ lam)
    {wo : ↥(H_ lam) → ↥(H_ lam) → Prop} {β : Ordinal.{u}} {N : Ordinal.{u} → ZFSet.{u}}
    (hN : ZFSet.IsAlphaTower lam wo β N) (hpSet : generalAbrahamPoset α ∈ N 0)
    {ζ : Ordinal.{u}} (hζ : ζ ≤ β) : N ζ ∉ ZFSet.countableElemSubmodels :=
  fun hS ↦ generalAbrahamPoset_notMem_of_mem_countableElemSubmodels hα hS
    (hN.subset_of_le hlam bot_le hζ hpSet)

/-- $0$ is additively indecomposable (`Ordinal.IsPrincipal (· + ·) 0`). -/
theorem isPrincipal_add_zero : Ordinal.IsPrincipal (· + ·) (0 : Ordinal.{u}) :=
  fun _ _ ha _ ↦ (not_lt_zero ha).elim

/-- $1$ is additively indecomposable (`Ordinal.IsPrincipal (· + ·) 1`). -/
theorem isPrincipal_add_one : Ordinal.IsPrincipal (· + ·) (1 : Ordinal.{u}) :=
  fun _ _ ha hb ↦ by
    have ha0 : _ = (0 : Ordinal.{u}) :=
      le_zero_iff.mp (Order.lt_add_one_iff.mp ((zero_add (1 : Ordinal.{u})).symm ▸ ha))
    have hb0 : _ = (0 : Ordinal.{u}) :=
      le_zero_iff.mp (Order.lt_add_one_iff.mp ((zero_add (1 : Ordinal.{u})).symm ▸ hb))
    simp only [ha0, hb0, add_zero]
    exact zero_lt_one

/-- No conditions exist in `GeneralAbrahamCond 0`. -/
theorem isEmpty_generalAbrahamCond_zero : IsEmpty (GeneralAbrahamCond (0 : Ordinal.{u})) :=
  ⟨fun p ↦ (not_lt_zero p.len_lt).elim⟩

/-- `generalAbrahamPoset 0` is empty. -/
theorem generalAbrahamPoset_zero_eq_empty : generalAbrahamPoset (0 : Ordinal.{u}) = ∅ :=
  ZFSet.ext fun z ↦ by
    simp only [mem_generalAbrahamPoset_iff, ZFSet.notMem_empty, iff_false]
    rintro ⟨p, _⟩
    exact isEmpty_generalAbrahamCond_zero.false p

/-- `generalAbrahamPoset 0` is vacuously $0$-proper. -/
theorem isZFAlphaProper_generalAbraham_zero :
    ZFSet.IsZFAlphaProper (generalAbrahamPoset (0 : Ordinal.{u}))
      (generalAbrahamLe (0 : Ordinal.{u})) 0 :=
  ⟨(Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_aleph_one.le).bot_lt,
    fun _ _ _ _ _ _ _ _ _ hpP _ ↦ absurd (generalAbrahamPoset_zero_eq_empty ▸ hpP)
      (ZFSet.notMem_empty _)⟩

/-- Every condition in `GeneralAbrahamCond 1` has top index `len = 0`. -/
theorem generalAbrahamCond_one_len_eq_zero (p : GeneralAbrahamCond (1 : Ordinal.{u})) :
    p.len = 0 :=
  le_zero_iff.mp (Order.lt_add_one_iff.mp ((zero_add (1 : Ordinal.{u})).symm ▸ p.len_lt))

/-- Extending a condition in `GeneralAbrahamCond 1` leaves its unique model `models 0`
unchanged. -/
theorem generalAbrahamCond_one_models_zero_eq_of_le
    {q p : GeneralAbrahamCond (1 : Ordinal.{u})} (hqp : q ≤ p) : q.models 0 = p.models 0 := by
  obtain ⟨ξ, hξ, hξeq⟩ := q.mem_modelsSet_iff.mp
    (hqp.1 (p.mem_modelsSet_iff.mpr ⟨0, zero_le, rfl⟩))
  have hξ0 : ξ = 0 := le_zero_iff.mp (generalAbrahamCond_one_len_eq_zero q ▸ hξ)
  rw [hξ0] at hξeq
  exact hξeq

/-- `GeneralAbrahamCond 1` does not admit arbitrarily high model-height extensions below
$\omega_1$. -/
theorem not_exists_extension_gt_ordHeight_generalAbraham_one :
    ∃ (p : GeneralAbrahamCond (1 : Ordinal.{u})) (γ : Ordinal.{u}),
      γ < (Cardinal.aleph 1).ord ∧
      ¬ ∃ q : GeneralAbrahamCond (1 : Ordinal.{u}),
        q ≤ p ∧ ∃ ξ ≤ q.len, γ < ZFSet.ordHeight (q.models ξ) := by
  obtain ⟨p⟩ := GeneralAbrahamCond.nonempty_of_pos (α := (1 : Ordinal.{u})) zero_lt_one
  refine ⟨p, ZFSet.ordHeight (p.models 0),
    ZFSet.ordHeight_lt_omega_one (p.models_mem 0 zero_le), ?_⟩
  rintro ⟨q, hqp, ξ, hξ, hlt⟩
  have hξ0 : ξ = 0 := le_zero_iff.mp (generalAbrahamCond_one_len_eq_zero q ▸ hξ)
  rw [hξ0, generalAbrahamCond_one_models_zero_eq_of_le hqp] at hlt
  exact (lt_irrefl _) hlt

/-- `abrahamUnboundedZFDense 1 γ` fails to be dense open for large enough $\gamma < \omega_1$. -/
theorem not_isZFDenseOpen_abrahamUnboundedZFDense_one :
    ∃ γ : Ordinal.{u}, γ < (Cardinal.aleph 1).ord ∧
      ¬ ZFSet.IsZFDenseOpen (generalAbrahamPoset (1 : Ordinal.{u}))
        (generalAbrahamLe (1 : Ordinal.{u})) (abrahamUnboundedZFDense 1 γ) := by
  obtain ⟨p, γ, hγ, hno⟩ := not_exists_extension_gt_ordHeight_generalAbraham_one
  refine ⟨γ + 1, (Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_aleph_one.le).add_one_lt hγ, ?_⟩
  intro hden
  obtain ⟨qZF, hqD, hqp⟩ := hden.2.1 p.toZFSet (mem_generalAbrahamPoset_iff.mpr ⟨p, rfl⟩)
  obtain ⟨q, hqeq, ξ, hξ, hγ1_le⟩ := mem_abrahamUnboundedZFDense_iff.mp hqD
  have hle : q ≤ p := by
    obtain ⟨q', p', hq'p', hq'eq, hp'eq⟩ :=
      (pair_mem_generalAbrahamLe_iff (α := (1 : Ordinal.{u}))).mp hqp
    obtain rfl := GeneralAbrahamCond.toZFSet_injective (hq'eq.trans hqeq.symm)
    obtain rfl := GeneralAbrahamCond.toZFSet_injective hp'eq
    exact hq'p'
  exact hno ⟨q, hle, ξ, hξ, (Order.lt_add_one_iff.mpr le_rfl).trans_le hγ1_le⟩

private lemma exists_common_extension_generalAbraham_one
    {q r : GeneralAbrahamCond (1 : Ordinal.{u})} (hmod : q.models 0 = r.models 0) :
    ∃ s : GeneralAbrahamCond (1 : Ordinal.{u}), s ≤ q ∧ s ≤ r := by
  have h1 : Cardinal.aleph0 ≤ Cardinal.aleph 1 := Cardinal.aleph0_lt_aleph_one.le
  let s : GeneralAbrahamCond (1 : Ordinal.{u}) :=
    { len := 0
      models := fun ξ ↦ if ξ = 0 then q.models 0 else ∅
      side := fun ξ ↦ if ξ = 0 then q.side 0 ∪ r.side 0 else ∅
      witness := q.witness ∪ r.witness
      len_lt := zero_lt_one
      models_mem := fun ξ hξ ↦ by rw [le_zero_iff.mp hξ]; simpa using q.models_mem 0 zero_le
      models_strictMem := fun _ _ hlt hζ ↦ absurd (hlt.trans_le hζ) (not_lt_of_ge zero_le)
      models_continuous := fun δ hδ hlim ↦
        absurd (le_zero_iff.mp hδ ▸ hlim) Ordinal.not_isSuccLimit_zero
      models_gt := fun ξ hξ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hξ.ne'
      side_finite := fun ξ _ ↦ by
        split_ifs with h
        · rw [ZFSet.coe_union]; exact (q.side_finite 0 zero_le).union (r.side_finite 0 zero_le)
        · rw [ZFSet.coe_empty]; exact Set.finite_empty
      side_subset_succ := fun _ hξ ↦ absurd hξ (not_lt_of_ge zero_le)
      side_len_subset := fun _ hz ↦ by
        simp only [↓reduceIte, ZFSet.mem_union] at hz
        exact hz.elim (fun h ↦ (generalAbrahamCond_one_len_eq_zero q ▸ q.side_len_subset) h)
          (fun h ↦ (generalAbrahamCond_one_len_eq_zero r ▸ r.side_len_subset) h)
      side_gt := fun ξ hξ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hξ.ne'
      witness_subset := fun ξ hξ ↦ hξ.elim
        (fun hq ↦ Set.mem_Iic.mpr (generalAbrahamCond_one_len_eq_zero q ▸ q.witness_subset hq))
        (fun hr ↦ Set.mem_Iic.mpr (generalAbrahamCond_one_len_eq_zero r ▸ r.witness_subset hr))
      witness_restrict_mem := fun ξ hξ ↦ by
        have hξ0 : ξ = 0 := le_zero_iff.mp (hξ.elim
          (fun hq ↦ generalAbrahamCond_one_len_eq_zero q ▸ q.witness_subset hq)
          (fun hr ↦ generalAbrahamCond_one_len_eq_zero r ▸ r.witness_subset hr))
        rw [hξ0]; simp only [↓reduceIte]
        have hA : (ZFSet.range fun ξ : Set.Iic (0 : Ordinal.{u}) ↦
            if ξ.1 = 0 then q.models 0 else ∅) ∩ q.models 0 = ∅ := by
          ext z; simp only [ZFSet.mem_inter, ZFSet.mem_range, ZFSet.notMem_empty,
            iff_false, not_and]
          rintro ⟨⟨θ, hθ⟩, rfl⟩
          have hθ0 : θ = 0 := le_zero_iff.mp (Set.mem_Iic.mp hθ)
          simp only [hθ0, ↓reduceIte]
          exact ZFSet.mem_irrefl (q.models 0)
        have hB : ZFSet.zfRestrict
            (ZFSet.range fun ξ : Set.Iic (0 : Ordinal.{u}) ↦
              ZFSet.pair (if ξ.1 = 0 then q.models 0 else ∅)
                (if ξ.1 = 0 then q.side 0 ∪ r.side 0 else ∅)) ∅ = ∅ := by
          ext z; simp [ZFSet.mem_zfRestrict_iff]
        have hC : ((ZFSet.range fun ξ : Set.Iic (0 : Ordinal.{u}) ↦
              if ξ.1 = 0 then q.models 0 else ∅).sep
            fun z ↦ ∃ ξ ∈ q.witness ∪ r.witness, ξ ≤ 0 ∧
              (if ξ = 0 then q.models 0 else ∅) = z) ∩ q.models 0 = ∅ := by
          ext z; simp only [ZFSet.mem_inter, ZFSet.mem_sep, ZFSet.notMem_empty,
            iff_false, not_and]
          rintro ⟨_, θ, _, hθle, rfl⟩
          rw [le_zero_iff.mp hθle]
          simp only [↓reduceIte]
          exact ZFSet.mem_irrefl (q.models 0)
        rw [rawRestrictZF_def, hA, hB, hC, zfTriple_def]
        have hM0 := (q.models_mem 0 zero_le).2
        have hempty := hM0.empty_mem (Cardinal.aleph_pos 1)
        exact hM0.pair_mem h1 hempty (hM0.pair_mem h1 hempty hempty) }
  refine ⟨s, GeneralAbrahamCond.le_of_initial (generalAbrahamCond_one_len_eq_zero q ▸ le_rfl)
      (fun ξ hξ ↦ by
        have hξ0 : ξ = 0 := le_zero_iff.mp (generalAbrahamCond_one_len_eq_zero q ▸ hξ)
        rw [hξ0]; simp [s])
      (fun ξ hξ ↦ by
        have hξ0 : ξ = 0 := le_zero_iff.mp (generalAbrahamCond_one_len_eq_zero q ▸ hξ)
        rw [hξ0]; exact fun _ h ↦ by simp only [s, ZFSet.mem_union, ↓reduceIte]; exact .inl h)
      (fun _ h ↦ .inl h),
    GeneralAbrahamCond.le_of_initial (generalAbrahamCond_one_len_eq_zero r ▸ le_rfl)
      (fun ξ hξ ↦ by
        have hξ0 : ξ = 0 := le_zero_iff.mp (generalAbrahamCond_one_len_eq_zero r ▸ hξ)
        rw [hξ0]; simp [s, hmod])
      (fun ξ hξ ↦ by
        have hξ0 : ξ = 0 := le_zero_iff.mp (generalAbrahamCond_one_len_eq_zero r ▸ hξ)
        rw [hξ0]; exact fun _ h ↦ by simp only [s, ZFSet.mem_union, ↓reduceIte]; exact .inr h)
      (fun _ h ↦ .inr h)⟩

/-- Every condition `pZF ∈ generalAbrahamPoset 1 ∩ N` is already strongly `(N, P[1])`-generic
because all extensions of `p` share `models 0` and are pairwise compatible. -/
theorem isZFStrongGeneric_generalAbraham_one (N : ZFSet.{u}) {pZF : ZFSet.{u}}
    (hpP : pZF ∈ generalAbrahamPoset (1 : Ordinal.{u})) (hpN : pZF ∈ N) :
    ZFSet.IsZFStrongGeneric (generalAbrahamPoset (1 : Ordinal.{u}))
      (generalAbrahamLe (1 : Ordinal.{u})) N pZF := by
  refine ⟨hpP, fun D hD rZF hrP hrp ↦ ?_⟩
  obtain ⟨rD, hrD_mem, hrD_le⟩ := hD.2.1 pZF (ZFSet.mem_inter.mpr ⟨hpP, hpN⟩)
  have hrD_P := (ZFSet.mem_inter.mp (hD.1 hrD_mem)).1
  obtain ⟨p, rfl⟩ := mem_generalAbrahamPoset_iff.mp hpP
  obtain ⟨r, rfl⟩ := mem_generalAbrahamPoset_iff.mp hrP
  obtain ⟨d, rfl⟩ := mem_generalAbrahamPoset_iff.mp hrD_P
  obtain ⟨r', p', hr'p', hr_eq, hp_eq⟩ :=
    (pair_mem_generalAbrahamLe_iff (α := (1 : Ordinal.{u}))).mp hrp
  have hrp_cond : r ≤ p := by
    obtain rfl := GeneralAbrahamCond.toZFSet_injective hr_eq
    obtain rfl := GeneralAbrahamCond.toZFSet_injective hp_eq
    exact hr'p'
  obtain ⟨d', p'', hd'p'', hd_eq, hp_eq'⟩ :=
    (pair_mem_generalAbrahamLe_iff (α := (1 : Ordinal.{u}))).mp (ZFSet.mem_inter.mp hrD_le).1
  have hdp_cond : d ≤ p := by
    obtain rfl := GeneralAbrahamCond.toZFSet_injective hd_eq
    obtain rfl := GeneralAbrahamCond.toZFSet_injective hp_eq'
    exact hd'p''
  obtain ⟨s, hsr, hsd⟩ := exists_common_extension_generalAbraham_one
    ((generalAbrahamCond_one_models_zero_eq_of_le hrp_cond).trans
      (generalAbrahamCond_one_models_zero_eq_of_le hdp_cond).symm)
  exact ⟨d.toZFSet, hrD_mem, hrD_P, s.toZFSet, mem_generalAbrahamPoset_iff.mpr ⟨s, rfl⟩,
    (pair_mem_generalAbrahamLe_iff (α := (1 : Ordinal.{u}))).mpr ⟨s, r, hsr, rfl, rfl⟩,
    (pair_mem_generalAbrahamLe_iff (α := (1 : Ordinal.{u}))).mpr ⟨s, d, hsd, rfl, rfl⟩⟩

/-- `generalAbrahamPoset 1` is `β`-proper for every `β < ω₁` (in particular `1`-proper). -/
theorem isZFAlphaProper_generalAbraham_one {β : Ordinal.{u}} (hβ : β < (Cardinal.aleph 1).ord) :
    ZFSet.IsZFAlphaProper (generalAbrahamPoset (1 : Ordinal.{u}))
      (generalAbrahamLe (1 : Ordinal.{u})) β := by
  refine ⟨hβ, fun lam wo _ hlam N hN hpSet hleSet pZF hpP hpN ↦ ?_⟩
  have hlam1 := (aleph_one_lt_of_isLargeEnoughRegCard_generalAbraham zero_lt_one hlam).le
  refine ⟨pZF, (isZFPreorder_generalAbraham 1).2.1 pZF hpP, hpP, fun ζ hζ ↦ ?_⟩
  exact (isZFStrongGeneric_generalAbraham_one (N ζ) hpP
    (hN.subset_of_le hlam1 zero_le hζ hpN)).isZFGenericCond hN.reg (hN.isElemSubmodelIn hζ)
    (hN.subset_of_le hlam1 zero_le hζ hpSet) (hN.subset_of_le hlam1 zero_le hζ hleSet)

end Papers.arxiv_2409_09697
