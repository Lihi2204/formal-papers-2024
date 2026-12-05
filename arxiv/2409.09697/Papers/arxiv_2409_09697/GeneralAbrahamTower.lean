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

/-!
# $\mathcal{S}$-Towers and $H(\omega_1)$ Tower Projections

This module extracts the $H(\omega_1)$ elementary-submodel tower infrastructure needed for
General Abraham Forcing (`arXiv:2409.09697v1`):

1. **`IsSubmodelTower`**: continuous $\in$-increasing $\beta$-towers of countable elementary
   submodels of $H(\omega_1)$ ($\beta < \omega_1$) with prefix membership.
2. **Projection and existence**: projecting any `ZFSet.IsAlphaTower lam wo β N`
   ($\aleph_1 \le \lambda$) via $N_\zeta \mapsto N_\zeta \cap H(\omega_1)$ yields an
   `IsSubmodelTower` (`isSubmodelTower_inter_of_isAlphaTower`), and `exists_isSubmodelTower`
   constructs towers above arbitrary countable subsets of $H(\omega_1)$.
3. **First-order prefix definability and limit preservation**:
   `IsSubmodelTower.towerPrefix_ranges_mem` establishes membership of tower ranges, height-successor
   graphs, and non-limit submodel slices in $M_{\eta + 1}$, and
   `IsSubmodelTower.isZFGenericCond_of_isSuccLimit` transfers genericity across limit stages.

## Source correspondence

* `main.tex`, Section 3 (master condition $p'$ construction and
  limit-step preservation).

## Formalization notes

* **Ambient tower universe (`main.tex:248, 250`)**: Section 3 invokes a $\beta$-tower of elements
  of $\mathcal{S}$ containing $\mathbb{P}[\alpha] \in N_0$. Since $M \subseteq H(\omega_1)$ for
  every $M \in \mathcal{S}$ while $\mathbb{P}[\alpha] \notin H(\omega_1)$ for $\alpha > 0$, this
  module provides `isSubmodelTower_inter_of_isAlphaTower`, projecting an $H(\lambda)$-tower
  ($\aleph_1 \le \lambda$) to an $\mathcal{S}$-tower $N_\zeta \cap H(\omega_1)$. See
  `Papers/arxiv_2409_09697/README.md`.
-/

public section

universe u

open scoped Cardinal Ordinal ZFSet

namespace Papers.arxiv_2409_09697

open FirstOrder FirstOrder.Language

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

private abbrev mkH {κ : Cardinal.{u}} {x : ZFSet.{u}} (hx : x ∈ H_ κ) :
    ↥((H_ κ).toSubstructure) := ⟨x, ZFSet.mem_toSubstructure_iff.mpr hx⟩

private lemma mem_H {κ : Cardinal.{u}} (x : ↥((H_ κ).toSubstructure)) : x.1 ∈ H_ κ :=
  ZFSet.mem_toSubstructure_iff.mp x.2

private lemma ord_toZFSet_mem_H {κ : Cardinal.{u}} {η : Ordinal.{u}} (hη : η < κ.ord) :
    η.toZFSet ∈ H_ κ := by
  rw [ZFSet.mem_hereditarilyLt_iff, ZFSet.transitiveClosure_toZFSet, Ordinal.card_toZFSet]
  exact Cardinal.lt_ord.mp hη

private abbrev cs₂ {n : ℕ} (i : Fin n) : Fin (n + 2) := i.castSucc.castSucc
private abbrev cs₃ {n : ℕ} (i : Fin n) : Fin (n + 3) := (cs₂ i).castSucc
private abbrev cs₄ {n : ℕ} (i : Fin n) : Fin (n + 4) := (cs₃ i).castSucc

private def fMem {n : ℕ} (i j : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  setTheory.memSymb.boundedFormula₂ (Term.var (Sum.inr i)) (Term.var (Sum.inr j))

private def fEq {n : ℕ} (i j : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  (Term.var (Sum.inr i)).bdEqual (Term.var (Sum.inr j))

private lemma realize_fMem_H {κ : Cardinal.{u}} (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i j : Fin n) :
    (fMem i j).Realize v xs ↔ (xs i).1 ∈ (xs j).1 := by
  simp only [fMem, BoundedFormula.realize_rel₂]; rfl

private lemma realize_fEq_H {κ : Cardinal.{u}} (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i j : Fin n) :
    (fEq i j).Realize v xs ↔ (xs i).1 = (xs j).1 := by
  simp only [fEq, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr, Subtype.ext_iff]

private def fIsUpair {n : ℕ} (i j k : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  ∀' ((fMem (Fin.last n) k.castSucc) ⇔
    (fEq (Fin.last n) i.castSucc ⊔ fEq (Fin.last n) j.castSucc))

private lemma realize_fIsUpair {κ : Cardinal.{u}} (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i j k : Fin n) :
    (fIsUpair i j k).Realize v xs ↔ (xs k).1 = {(xs i).1, (xs j).1} := by
  have := (ZFSet.isTransitive_hereditarilyLt κ).isTransitiveClass
  simp only [fIsUpair, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, realize_fMem_H, realize_fEq_H, Fin.snoc_last, Fin.snoc_castSucc,
    ← ZFSet.IsTransitiveClass.forall_mem_iff_eq_or_eq_iff_eq_pair (M := (H_ κ : Set ZFSet.{u}))
      (mem_H (xs i)) (mem_H (xs j)) (mem_H (xs k))]
  exact ⟨fun h w hw ↦ h (mkH hw), fun h w ↦ h w.1 (mem_H w)⟩

private def fIsPair {n : ℕ} (i j k : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  ∃' ∃' ((fIsUpair (cs₂ i) (cs₂ i) (Fin.last n).castSucc) ⊓
    (fIsUpair (cs₂ i) (cs₂ j) (Fin.last (n + 1))) ⊓
    (fIsUpair (Fin.last n).castSucc (Fin.last (n + 1)) (cs₂ k)))

private lemma realize_fIsPair {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (v : Empty → ↥((H_ κ).toSubstructure)) {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure))
    (i j k : Fin n) : (fIsPair i j k).Realize v xs ↔ (xs k).1 = ZFSet.pair (xs i).1 (xs j).1 := by
  simp only [fIsPair, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_fIsUpair,
    Fin.snoc_castSucc, Fin.snoc_last]
  exact ⟨fun ⟨_, _, ⟨ha, hb⟩, hk⟩ ↦ by rw [hk, ha, hb, ZFSet.pair_eq_singleton]; rfl, fun hk ↦
    ⟨mkH (ZFSet.singleton_mem_hereditarilyLt hκ (mem_H (xs i))),
      mkH (ZFSet.upair_mem_hereditarilyLt hκ (mem_H (xs i)) (mem_H (xs j))),
      ⟨by simp [ZFSet.pair_eq_singleton], rfl⟩, by simp [hk, ZFSet.pair]⟩⟩

private def fIsSucc {n : ℕ} (i k : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  ∀' ((fMem (Fin.last n) k.castSucc) ⇔
    (fEq (Fin.last n) i.castSucc ⊔ fMem (Fin.last n) i.castSucc))

private lemma realize_fIsSucc {κ : Cardinal.{u}} (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i k : Fin n) :
    (fIsSucc i k).Realize v xs ↔ (xs k).1 = insert (xs i).1 (xs i).1 := by
  have htr := (ZFSet.isTransitive_hereditarilyLt κ).isTransitiveClass
  simp only [fIsSucc, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, realize_fEq_H, realize_fMem_H, Fin.snoc_last, Fin.snoc_castSucc]
  refine ⟨fun h ↦ ZFSet.ext fun z ↦ ⟨fun hz ↦ ZFSet.mem_insert_iff.mpr
      ((h (mkH (htr.mem_of_mem (mem_H (xs k)) hz))).1 hz),
    fun h' ↦ (ZFSet.mem_insert_iff.mp h').elim (fun heq ↦ heq ▸ (h (xs i)).2 (.inl rfl))
      fun hz ↦ (h (mkH (htr.mem_of_mem (mem_H (xs i)) hz))).2 (.inr hz)⟩,
    fun hk w ↦ by rw [hk, ZFSet.mem_insert_iff]⟩

private def fIsTrans {n : ℕ} (i : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  ∀' ((fMem (Fin.last n) i.castSucc) ⟹ ∀' ((fMem (Fin.last (n + 1)) (Fin.last n).castSucc) ⟹
    fMem (Fin.last (n + 1)) (cs₂ i)))

private lemma realize_fIsTrans {κ : Cardinal.{u}} (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i : Fin n) :
    (fIsTrans i).Realize v xs ↔ (xs i).1.IsTransitive := by
  have := (ZFSet.isTransitive_hereditarilyLt κ).isTransitiveClass
  simp only [fIsTrans, BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_fMem_H,
    Fin.snoc_last, Fin.snoc_castSucc,
    ← ZFSet.IsTransitiveClass.forall_mem_imp_forall_mem_iff_isTransitive
      (M := (H_ κ : Set ZFSet.{u})) (mem_H (xs i))]
  exact ⟨fun H y hy hyx w hw hwy ↦ H (mkH hy) hyx (mkH hw) hwy,
    fun H y hyx w hwy ↦ H y.1 (mem_H y) hyx w.1 (mem_H w) hwy⟩

private def fIsOrdinal {n : ℕ} (i : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  fIsTrans i ⊓ ∀' ((fMem (Fin.last n) i.castSucc) ⟹
    ∀' ((fMem (Fin.last (n + 1)) (cs₂ i)) ⟹ ∀' ((fMem (Fin.last (n + 2)) (cs₃ i)) ⟹
      (fMem (cs₂ (Fin.last n)) (Fin.last (n + 1)).castSucc ⟹
        fMem (Fin.last (n + 1)).castSucc (Fin.last (n + 2)) ⟹
        fMem (cs₂ (Fin.last n)) (Fin.last (n + 2))))))

private lemma realize_fIsOrdinal {κ : Cardinal.{u}} (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i : Fin n) :
    (fIsOrdinal i).Realize v xs ↔ (xs i).1.IsOrdinal := by
  have := (ZFSet.isTransitive_hereditarilyLt κ).isTransitiveClass
  have h1 := ZFSet.IsTransitiveClass.relativized_isOrdinal_iff_isOrdinal
    (M := (H_ κ : Set ZFSet.{u})) (mem_H (xs i))
  rw [ZFSet.IsTransitiveClass.forall_mem_imp_forall_mem_iff_isTransitive
    (M := (H_ κ : Set ZFSet.{u})) (mem_H (xs i))] at h1
  simp only [fIsOrdinal, BoundedFormula.realize_inf, realize_fIsTrans, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_fMem_H, Fin.snoc_last, Fin.snoc_castSucc, ← h1]
  exact and_congr Iff.rfl
    ⟨fun H a ha hax b hb hbx c hc hcx ↦ H (mkH ha) hax (mkH hb) hbx (mkH hc) hcx,
     fun H a hax b hbx c hcx ↦ H a.1 (mem_H a) hax b.1 (mem_H b) hbx c.1 (mem_H c) hcx⟩

private lemma elemSubmodel_mem_of_char {κ : Cardinal.{u}} {N : ZFSet.{u}}
    (hN : ZFSet.IsElemSubmodelIn κ N) {m : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty (m + 1))
    (ps : Fin m → ZFSet.{u}) (hps : ∀ i, ps i ∈ N) {S : ZFSet.{u}} (hSH : S ∈ H_ κ)
    (hchar : ∀ y : ↥((H_ κ).toSubstructure),
      φ.Realize Empty.elim (Fin.snoc (fun i ↦ mkH (hN.1 (hps i))) y) ↔
      ∀ z : ↥((H_ κ).toSubstructure), z.1 ∈ y.1 ↔ z.1 ∈ S) : S ∈ N :=
  let htr := (ZFSet.isTransitive_hereditarilyLt κ).isTransitiveClass
  hN.mem_of_unique_formula φ ps hps hSH ((hchar _).mpr fun _ ↦ Iff.rfl) fun y hy ↦
    Subtype.ext <| ZFSet.ext fun _ ↦
      ⟨fun hzy ↦ ((hchar y).mp hy (mkH (htr.mem_of_mem (mem_H y) hzy))).mp hzy,
       fun hzS ↦ ((hchar y).mp hy (mkH (htr.mem_of_mem hSH hzS))).mpr hzS⟩

/-- A $\beta$-tower $\langle M_\zeta : \zeta \le \beta \rangle$ of elements of $\mathcal{S}$
(`ZFSet.countableElemSubmodels`). -/
structure IsSubmodelTower (β : Ordinal.{u}) (M : Ordinal.{u} → ZFSet.{u}) : Prop where
  /-- Length bound $\beta < \omega_1$. -/
  lt_omega_one : β < (Cardinal.aleph 1).ord
  /-- Every stage $M_\zeta$ ($\zeta \le \beta$) belongs to $\mathcal{S}$. -/
  mem_submodels : ∀ ζ ≤ β, M ζ ∈ ZFSet.countableElemSubmodels
  /-- Successor membership $M_\zeta \in M_{\zeta + 1}$ for $\zeta < \beta$. -/
  succ_mem : ∀ ζ < β, M ζ ∈ M (ζ + 1)
  /-- Continuity $M_\delta = \bigcup_{\xi < \delta} M_\xi$ at limit stages $\delta \le \beta$. -/
  limit_eq : ∀ δ ≤ β, Order.IsSuccLimit δ → M δ = ⋃ ξ : Set.Iio δ, M ξ.1
  /-- Initial-prefix membership $\langle M_\eta : \eta \le \zeta \rangle \in M_{\zeta + 1}$. -/
  prefix_mem : ∀ ζ < β, ZFSet.towerPrefix M ζ ∈ M (ζ + 1)

/-- Characterization of `IsSubmodelTower`. -/
@[simp, grind =]
theorem isSubmodelTower_iff {β : Ordinal.{u}} {M : Ordinal.{u} → ZFSet.{u}} :
    IsSubmodelTower β M ↔
      β < (Cardinal.aleph 1).ord ∧ (∀ ζ ≤ β, M ζ ∈ ZFSet.countableElemSubmodels) ∧
      (∀ ζ < β, M ζ ∈ M (ζ + 1)) ∧ (∀ δ ≤ β, Order.IsSuccLimit δ → M δ = ⋃ ξ : Set.Iio δ, M ξ.1) ∧
      (∀ ζ < β, ZFSet.towerPrefix M ζ ∈ M (ζ + 1)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

namespace IsSubmodelTower

/-- Subset monotonicity $M_\xi \subseteq M_\zeta$ along an $\mathcal{S}$-tower. -/
theorem subset_of_le {β : Ordinal.{u}} {M : Ordinal.{u} → ZFSet.{u}} (hM : IsSubmodelTower β M)
    {ξ ζ : Ordinal.{u}} (hξζ : ξ ≤ ζ) (hζ : ζ ≤ β) : M ξ ⊆ M ζ := by
  induction ζ using WellFoundedLT.induction generalizing ξ with
  | ind ζ ih =>
    rcases eq_or_lt_of_le hξζ with rfl | hlt
    · exact fun _ hx ↦ hx
    · rcases Ordinal.zero_or_succ_or_isSuccLimit ζ with rfl | ⟨γ, rfl⟩ | hlim
      · exact (not_lt_zero hlt).elim
      · have hγlt : γ < γ + 1 := Order.lt_add_one_iff.mpr le_rfl
        exact (ih γ hγlt (Order.lt_add_one_iff.mp hlt) (hγlt.le.trans hζ)).trans
          ((ZFSet.isTransitive_of_mem_countableElemSubmodels
            (hM.mem_submodels (γ + 1) hζ)).subset_of_mem (hM.succ_mem γ (hγlt.trans_le hζ)))
      · exact hM.limit_eq ζ hζ hlim ▸ ZFSet.subset_iUnion (fun η : Set.Iio ζ ↦ M η.1) ⟨ξ, hlt⟩

/-- Strict membership monotonicity $M_\xi \in M_\zeta$ for $\xi < \zeta \le \beta$. -/
theorem strictMem {β : Ordinal.{u}} {M : Ordinal.{u} → ZFSet.{u}} (hM : IsSubmodelTower β M)
    {ξ ζ : Ordinal.{u}} (hξζ : ξ < ζ) (hζ : ζ ≤ β) : M ξ ∈ M ζ :=
  hM.subset_of_le (Order.add_one_le_of_lt hξζ) hζ (hM.succ_mem ξ (hξζ.trans_le hζ))

/-- Strict monotonicity of ordinal heights $\delta_{M_\xi} < \delta_{M_\zeta}$. -/
theorem ordHeight_strictMono {β : Ordinal.{u}} {M : Ordinal.{u} → ZFSet.{u}}
    (hM : IsSubmodelTower β M) {ξ ζ : Ordinal.{u}} (hξζ : ξ < ζ) (hζ : ζ ≤ β) :
    ZFSet.ordHeight (M ξ) < ZFSet.ordHeight (M ζ) :=
  ZFSet.ordHeight_lt_of_mem_countableElemSubmodels (hM.mem_submodels ξ (hξζ.le.trans hζ))
    (hM.mem_submodels ζ hζ) (hM.strictMem hξζ hζ)

/-- Injectivity of `M` on $[0, \beta]$. -/
theorem inj_of_le {β : Ordinal.{u}} {M : Ordinal.{u} → ZFSet.{u}} (hM : IsSubmodelTower β M)
    {ξ ζ : Ordinal.{u}} (hξ : ξ ≤ β) (hζ : ζ ≤ β) (heq : M ξ = M ζ) : ξ = ζ := by
  rcases lt_trichotomy ξ ζ with hlt | rfl | hgt
  · exact absurd (heq ▸ hM.ordHeight_strictMono hlt hζ) (lt_irrefl _)
  · rfl
  · exact absurd (heq ▸ hM.ordHeight_strictMono hgt hξ) (lt_irrefl _)

end IsSubmodelTower

private lemma countable_Iic_of_lt_omega_one {η : Ordinal.{u}} (hη : η < (Cardinal.aleph 1).ord) :
    Countable (Set.Iic η) :=
  ((Cardinal.countable_Iio_of_lt_omega_one (Cardinal.ord_aleph 1 ▸
    ((Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_aleph_one.le).add_one_lt hη))).mono
    fun _ h ↦ Set.mem_Iio.mpr (Order.lt_add_one_iff.mpr h)).to_subtype

private def fInHCWithOmega {n : ℕ} (i x : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  ∃' (fIsTrans (Fin.last n) ⊓ fMem x.castSucc (Fin.last n) ⊓
    ∃' ((∀' (fMem (Fin.last (n + 2)) (cs₂ (Fin.last n)) ⟹
          ∃' (fMem (Fin.last (n + 3)) (cs₄ i) ⊓
            ∃' (fIsPair (Fin.last (n + 3)).castSucc (cs₂ (Fin.last (n + 2))) (Fin.last (n + 4)) ⊓
              fMem (Fin.last (n + 4)) (cs₃ (Fin.last (n + 1))))))) ⊓
        (∀' (fMem (Fin.last (n + 2)) (cs₃ i) ⟹
          ∀' (fMem (Fin.last (n + 3)) (cs₃ (Fin.last n)) ⟹
            ∀' (fMem (Fin.last (n + 4)) (cs₄ (Fin.last n)) ⟹
              (∃' (fIsPair (cs₃ (Fin.last (n + 2))) (cs₂ (Fin.last (n + 3))) (Fin.last (n + 5)) ⊓
                fMem (Fin.last (n + 5)) (cs₄ (Fin.last (n + 1))))) ⟹
              (∃' (fIsPair (cs₃ (Fin.last (n + 2))) (Fin.last (n + 4)).castSucc
                  (Fin.last (n + 5)) ⊓
                fMem (Fin.last (n + 5)) (cs₄ (Fin.last (n + 1))))) ⟹
              fEq (Fin.last (n + 3)).castSucc (Fin.last (n + 4))))))))

private lemma realize_fInHCWithOmega {κ : Cardinal.{u}} (hκ : Cardinal.aleph 1 ≤ κ)
    (v : Empty → ↥((H_ κ).toSubstructure)) {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure))
    (i x : Fin n) (hω : (xs i).1 = Ordinal.omega0.toZFSet) :
    (fInHCWithOmega i x).Realize v xs ↔ (xs x).1 ∈ H_ (Cardinal.aleph 1) := by
  have h0 := Cardinal.aleph0_lt_aleph_one.le.trans hκ
  have htr := (ZFSet.isTransitive_hereditarilyLt κ).isTransitiveClass
  simp only [fInHCWithOmega, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_fIsTrans, realize_fMem_H,
    realize_fIsPair h0, realize_fEq_H, Fin.snoc_last, Fin.snoc_castSucc]
  refine ⟨fun ⟨T, ⟨hTtr, hxT⟩, g, hsurj, huniq⟩ ↦ ?_, fun hx ↦ ?_⟩
  · have hex : ∀ b : ↥(T.1 : Set ZFSet.{u}), ∃ m : ℕ, ZFSet.pair (m : Ordinal.{u}).toZFSet b.1 ∈
        g.1 := fun b ↦ by
      obtain ⟨a, haω, p, hpeq, hpg⟩ := hsurj (mkH (htr.mem_of_mem (mem_H T) b.2)) b.2
      obtain ⟨α, hα, hαeq⟩ := Ordinal.mem_toZFSet_iff.mp (hω ▸ haω)
      obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp hα; exact ⟨m, (hαeq ▸ hpeq) ▸ hpg⟩
    choose f hf using hex
    have hT_cnt : (T.1 : Set ZFSet.{u}).Countable :=
      Set.countable_coe_iff.mp (Function.Injective.countable (f := f) fun b₁ b₂ hfeq ↦ by
        let a₀ : ZFSet.{u} := (f b₁ : Ordinal.{u}).toZFSet
        have ha₀ω : a₀ ∈ (xs i).1 :=
          hω ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 _)
        have ha₀H := htr.mem_of_mem (mem_H (xs i)) ha₀ω
        have hb₁H := htr.mem_of_mem (mem_H T) b₁.2; have hb₂H := htr.mem_of_mem (mem_H T) b₂.2
        exact Subtype.ext (huniq (mkH ha₀H) ha₀ω (mkH hb₁H) b₁.2 (mkH hb₂H) b₂.2
          ⟨mkH (ZFSet.kuratowskiPair_mem_hereditarilyLt h0 ha₀H hb₁H), rfl, hf b₁⟩
          ⟨mkH (ZFSet.kuratowskiPair_mem_hereditarilyLt h0 ha₀H hb₂H), rfl,
            by dsimp [a₀]; rw [hfeq]; exact hf b₂⟩))
    exact ZFSet.mem_hereditarilyLt_iff.mpr ((ZFSet.card_mono
      ((ZFSet.transitiveClosure_subset_iff hTtr).mpr (hTtr.subset_of_mem hxT))).trans_lt
      ((card_le_aleph0_iff_countable.mpr hT_cnt).trans_lt Cardinal.aleph0_lt_aleph_one))
  · let T : ZFSet.{u} := ({(xs x).1} : ZFSet.{u}).transitiveClosure
    have hT_card : T.card < Cardinal.aleph 1 := ZFSet.mem_hereditarilyLt_iff.mp
      (ZFSet.singleton_mem_hereditarilyLt Cardinal.aleph0_lt_aleph_one.le hx)
    have hTH1 : T ∈ H_ (Cardinal.aleph 1) := by
      rw [ZFSet.mem_hereditarilyLt_iff,
        (ZFSet.isTransitive_transitiveClosure _).transitiveClosure_eq]; exact hT_card
    have hxT : (xs x).1 ∈ T := ZFSet.mem_transitiveClosure_of_mem (ZFSet.mem_singleton.mpr rfl)
    obtain ⟨e, he⟩ := (card_le_aleph0_iff_countable.mp
      (Order.lt_succ_iff.mp (Cardinal.succ_aleph0 ▸ hT_card))).exists_eq_range ⟨(xs x).1, hxT⟩
    let g := ZFSet.range
      fun m : ULift.{u} ℕ ↦ ZFSet.pair (m.down : Ordinal.{u}).toZFSet (e m.down)
    have hω1 : Ordinal.omega0.toZFSet ∈ H_ (Cardinal.aleph 1) := ord_toZFSet_mem_H
      (Cardinal.lt_ord.mpr <| by rw [Ordinal.card_omega0]; exact Cardinal.aleph0_lt_aleph_one)
    have hgκ : g ∈ H_ κ := ZFSet.hereditarilyLt_mono hκ (ZFSet.mem_hereditarilyLt_of_subset
      (fun _ hz ↦ let ⟨⟨m⟩, h⟩ := ZFSet.mem_range.mp hz; h ▸ ZFSet.pair_mem_prod.mpr
        ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 m),
          show e m ∈ (T : Set ZFSet.{u}) from he ▸ Set.mem_range_self m⟩)
      (ZFSet.prod_mem_hereditarilyLt Cardinal.aleph0_lt_aleph_one.le hω1 hTH1))
    refine ⟨mkH (ZFSet.hereditarilyLt_mono hκ hTH1),
      ⟨ZFSet.isTransitive_transitiveClosure _, hxT⟩, mkH hgκ, fun b hb ↦ ?_,
      fun _ _ _ _ _ _ ⟨_, hp₁eq, hp₁g⟩ ⟨_, hp₂eq, hp₂g⟩ ↦ ?_⟩
    · obtain ⟨m, hm⟩ : b.1 ∈ Set.range e := he ▸ hb
      have haω := hω ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 m)
      have haκ := htr.mem_of_mem (mem_H (xs i)) haω
      exact ⟨mkH haκ, haω, ⟨mkH (ZFSet.kuratowskiPair_mem_hereditarilyLt h0 haκ (mem_H b)),
        rfl, ZFSet.mem_range.mpr ⟨⟨m⟩, by simp [hm]⟩⟩⟩
    · obtain ⟨⟨m₁⟩, hm₁⟩ := ZFSet.mem_range.mp hp₁g; obtain ⟨⟨m₂⟩, hm₂⟩ := ZFSet.mem_range.mp hp₂g
      obtain ⟨ha₁, hb₁⟩ := ZFSet.pair_injective (hm₁.trans hp₁eq)
      obtain ⟨ha₂, hb₂⟩ := ZFSet.pair_injective (hm₂.trans hp₂eq)
      exact (Nat.cast_injective (Ordinal.toZFSet_injective (ha₁.trans ha₂.symm)) ▸ hb₁).symm.trans
        hb₂

/-- Projecting `ZFSet.IsAlphaTower lam wo β N` ($\aleph_1 \le \lambda$) via
$N'_\zeta = N_\zeta \cap H(\omega_1)$ yields an `IsSubmodelTower`. -/
theorem isSubmodelTower_inter_of_isAlphaTower {lam : Cardinal.{u}} (hlam : Cardinal.aleph 1 ≤ lam)
    {wo : ↥(H_ lam) → ↥(H_ lam) → Prop} {β : Ordinal.{u}} {N : Ordinal.{u} → ZFSet.{u}}
    (hN : ZFSet.IsAlphaTower lam wo β N) :
    IsSubmodelTower β (fun ζ ↦ N ζ ∩ H_ (Cardinal.aleph 1)) where
  lt_omega_one := hN.lt_omega_one
  mem_submodels _ hζ := hN.inter_mem_countableElemSubmodels hlam hζ
  succ_mem _ hζ := hN.inter_strictMem hlam (Order.lt_add_one_iff.mpr le_rfl)
    (Order.add_one_le_of_lt hζ)
  limit_eq _ hδ hlim := hN.inter_limit_eq hδ hlim
  prefix_mem ζ hζ := by
    let M : Ordinal.{u} → ZFSet.{u} := fun η ↦ N η ∩ H_ (Cardinal.aleph 1)
    have hζ_ω1 := lt_trans hζ hN.lt_omega_one
    have hPM_H1 : ZFSet.towerPrefix M ζ ∈ H_ (Cardinal.aleph 1) :=
      ZFSet.towerPrefix_mem_hereditarilyLt Cardinal.isRegular_aleph_one le_rfl hζ_ω1 fun η hη ↦
        ZFSet.mem_hereditarilyLt_aleph_one_of_mem_countableElemSubmodels
          (hN.inter_mem_countableElemSubmodels hlam (hη.trans hζ.le))
    have hsub := hN.isElemSubmodelIn (Order.add_one_le_of_lt hζ)
    have h0 := Cardinal.aleph0_lt_aleph_one.le.trans hlam
    have htr := (ZFSet.isTransitive_hereditarilyLt lam).isTransitiveClass
    let p0 : Fin 8 := cs₃ (cs₃ (0 : Fin 2)); let p1 : Fin 8 := cs₃ (cs₃ (1 : Fin 2))
    let φ : Language.setTheory.BoundedFormula Empty (2 + 1) :=
      ∀' (fMem (Fin.last 3) (Fin.last 2).castSucc ⇔ ∃' ∃' ∃'
        (∃' (fIsPair (cs₃ (Fin.last 4)) (cs₂ (Fin.last 5)) (Fin.last 7) ⊓ fMem (Fin.last 7) p1) ⊓
          (∀' (fMem (Fin.last 7) (Fin.last 6).castSucc ⇔
            (fMem (Fin.last 7) (cs₂ (Fin.last 5)) ⊓ fInHCWithOmega p0 (Fin.last 7)))) ⊓
          fIsPair (cs₂ (Fin.last 4)) (Fin.last 6) (cs₃ (Fin.last 3))))
    refine ZFSet.mem_inter.mpr ⟨elemSubmodel_mem_of_char hsub φ
      ![Ordinal.omega0.toZFSet, ZFSet.towerPrefix N ζ]
      (Fin.cases (hsub.omega_mem (Cardinal.aleph0_lt_aleph_one.trans_le hlam))
        (Fin.cases (hN.prefix_mem ζ hζ) fun i ↦ i.elim0))
      (ZFSet.hereditarilyLt_mono hlam hPM_H1) fun _ ↦ ?_, hPM_H1⟩
    simp only [φ, p0, p1, BoundedFormula.realize_all, BoundedFormula.realize_iff,
      BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_fMem_H,
      realize_fIsPair h0, Fin.snoc_last, Fin.snoc_castSucc]
    refine forall_congr' fun _ ↦ iff_congr Iff.rfl ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨a, A, B, ⟨⟨_, hpeq, hpN⟩, hB⟩, hzeq⟩
      obtain ⟨η, hη, hpN'⟩ := ZFSet.mem_towerPrefix_iff.mp (hpeq ▸ hpN)
      obtain ⟨ha_eq, hA_eq⟩ := ZFSet.pair_injective hpN'
      have hBM : B.1 = M η := ZFSet.ext fun w ↦ ⟨fun hw ↦ by
        have hw' := (hB (mkH (htr.mem_of_mem (mem_H B) hw))).1 hw
        rw [realize_fInHCWithOmega hlam _ _ _ (Fin.last 7) (by simp), Fin.snoc_last] at hw'
        exact ZFSet.mem_inter.mpr ⟨hA_eq ▸ hw'.1, hw'.2⟩, fun hw ↦ by
        obtain ⟨hwN, hwH1⟩ := ZFSet.mem_inter.mp hw
        refine (hB (mkH (ZFSet.hereditarilyLt_mono hlam hwH1))).2 ⟨hA_eq.symm ▸ hwN, ?_⟩
        rw [realize_fInHCWithOmega hlam _ _ _ (Fin.last 7) (by simp), Fin.snoc_last]; exact hwH1⟩
      rw [hzeq, ← ha_eq, hBM]; exact ZFSet.mem_towerPrefix_iff.mpr ⟨η, hη, rfl⟩
    · obtain ⟨η, hη, hz_eq⟩ := ZFSet.mem_towerPrefix_iff.mp hz
      have hηH := ZFSet.hereditarilyLt_mono hlam (ord_toZFSet_mem_H (hη.trans_lt hζ_ω1))
      have hAH := hN.mem_hereditarilyLt hlam (hη.trans hζ.le)
      exact ⟨mkH hηH, mkH hAH, mkH (ZFSet.hereditarilyLt_mono hlam
          (ZFSet.mem_hereditarilyLt_aleph_one_of_mem_countableElemSubmodels
            (hN.inter_mem_countableElemSubmodels hlam (hη.trans hζ.le)))),
        ⟨⟨mkH (ZFSet.kuratowskiPair_mem_hereditarilyLt h0 hηH hAH), rfl,
          ZFSet.mem_towerPrefix_iff.mpr ⟨η, hη, rfl⟩⟩, fun _ ↦ by
        rw [realize_fInHCWithOmega hlam _ _ _ (Fin.last 7) (by simp), Fin.snoc_last]
        exact ZFSet.mem_inter⟩, hz_eq.symm⟩

/-- Existence of an `IsSubmodelTower` of any countable length $\beta < \omega_1$ extending any
countable subset $S \subseteq H(\omega_1)$. -/
theorem exists_isSubmodelTower {β : Ordinal.{u}} (hβ : β < (Cardinal.aleph 1).ord)
    {S : Set ZFSet.{u}} (hS_cnt : S.Countable) (hS_sub : S ⊆ H_ (Cardinal.aleph 1)) :
    ∃ M : Ordinal.{u} → ZFSet.{u}, IsSubmodelTower β M ∧ S ⊆ M 0 :=
  let ⟨N, hN, hSN⟩ := ZFSet.exists_isAlphaTower Cardinal.isRegular_aleph_one le_rfl
    (fun _ _ ↦ False) hβ hS_cnt hS_sub
  ⟨fun ζ ↦ N ζ ∩ H_ (Cardinal.aleph 1), isSubmodelTower_inter_of_isAlphaTower le_rfl hN,
    fun _ hx ↦ ZFSet.mem_inter.mpr ⟨hSN hx, hS_sub hx⟩⟩

private lemma not_isSuccLimit_iff_toZFSet {η : Ordinal.{u}} :
    ¬ Order.IsSuccLimit η ↔ (∀ u : ZFSet.{u}, u ∉ η.toZFSet) ∨
      ∃ b : ZFSet.{u}, b ∈ η.toZFSet ∧ ∀ u : ZFSet.{u}, u ∈ η.toZFSet → u = b ∨ u ∈ b := by
  refine ⟨fun hnlim ↦ ?_, ?_⟩
  · rcases Ordinal.zero_or_succ_or_isSuccLimit η with rfl | ⟨θ, hθ⟩ | hlim
    · exact .inl (Ordinal.toZFSet_zero ▸ ZFSet.notMem_empty)
    · rw [Order.succ_eq_add_one] at hθ; subst hθ
      exact .inr ⟨θ.toZFSet,
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_add_one_iff.mpr le_rfl),
        fun u hu ↦ by rwa [Ordinal.toZFSet_add_one, ZFSet.mem_insert_iff] at hu⟩
    · exact absurd hlim hnlim
  · rintro (hempty | ⟨b, hb, hmax⟩)
    · exact (eq_or_ne η 0).elim (fun h ↦ h ▸ Ordinal.not_isSuccLimit_zero) fun hne ↦
        absurd (Ordinal.toZFSet_mem_toZFSet_iff.mpr (pos_iff_ne_zero.mpr hne)) (hempty _)
    · obtain ⟨θ, hθlt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
      have hηeq : η = θ + 1 := le_antisymm (le_of_not_gt fun hgt ↦
        (hmax (θ + 1).toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt)).elim
          (fun heq ↦ (Order.lt_add_one_iff.mpr le_rfl).ne' (Ordinal.toZFSet_injective heq))
          fun hm ↦ ((Order.lt_add_one_iff.mpr le_rfl).trans
            (Ordinal.toZFSet_mem_toZFSet_iff.mp hm)).false) (Order.add_one_le_of_lt hθlt)
      rw [hηeq, ← Order.succ_eq_add_one]; exact Order.not_isSuccLimit_succ θ

/-- For any $\eta < \beta$ in an `IsSubmodelTower`, the initial tower range, its singleton
height-successor graph, and its non-limit submodel subset all belong to $M_{\eta + 1}$. -/
theorem IsSubmodelTower.towerPrefix_ranges_mem {β : Ordinal.{u}} {M : Ordinal.{u} → ZFSet.{u}}
    (hM : IsSubmodelTower β M) {η : Ordinal.{u}} (hη : η < β) :
    (ZFSet.range fun ν : Set.Iic η ↦ M ν.1) ∈ M (η + 1) ∧
    (ZFSet.range fun ν : Set.Iic η ↦
      ZFSet.pair (M ν.1) {(ZFSet.ordHeight (M ν.1) + 1).toZFSet}) ∈ M (η + 1) ∧
    ((ZFSet.range fun ν : Set.Iic η ↦ M ν.1).sep
      fun z ↦ ∃ ν ≤ η, ¬ Order.IsSuccLimit ν ∧ M ν = z) ∈ M (η + 1) := by
  have : Countable (Set.Iic η) := countable_Iic_of_lt_omega_one (lt_trans hη hM.lt_omega_one)
  have h0 := Cardinal.aleph0_lt_aleph_one.le
  have hsub := (hM.mem_submodels (η + 1) (Order.add_one_le_of_lt hη)).2
  have htr := (ZFSet.isTransitive_hereditarilyLt (Cardinal.aleph 1)).isTransitiveClass
  have hRH1 : (ZFSet.range fun ν : Set.Iic η ↦ M ν.1) ∈ H_ (Cardinal.aleph 1) :=
    mem_hereditarilyLt_aleph_one_of_countable_subset
      (by rw [ZFSet.coe_range]; exact Set.countable_range _) fun _ hz ↦
        let ⟨ν, h⟩ := ZFSet.mem_range.mp hz
        h ▸ ZFSet.mem_hereditarilyLt_aleph_one_of_mem_countableElemSubmodels
          (hM.mem_submodels ν.1 (ν.2.trans hη.le))
  have hR : (ZFSet.range fun ν : Set.Iic η ↦ M ν.1) ∈ M (η + 1) := by
    refine elemSubmodel_mem_of_char hsub (∀' (fMem (Fin.last 2) (Fin.last 1).castSucc ⇔
      ∃' ∃' (fIsPair (Fin.last 3).castSucc (cs₂ (Fin.last 2)) (Fin.last 4) ⊓
        fMem (Fin.last 4) (cs₄ (0 : Fin 1))))) ![ZFSet.towerPrefix M η]
      (Fin.cases (hM.prefix_mem η hη) fun i ↦ i.elim0) hRH1 fun _ ↦ ?_
    simp only [BoundedFormula.realize_all, BoundedFormula.realize_iff, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, realize_fMem_H, realize_fIsPair h0, Fin.snoc_last,
      Fin.snoc_castSucc]
    refine forall_congr' fun z ↦ iff_congr Iff.rfl ⟨fun ⟨_, _, hpeq, hpP⟩ ↦ ?_, fun hz ↦ ?_⟩
    · obtain ⟨ν, hν, hp'⟩ := ZFSet.mem_towerPrefix_iff.mp (hpeq ▸ hpP)
      exact ZFSet.mem_range.mpr ⟨⟨ν, hν⟩, (ZFSet.pair_injective hp').2⟩
    · obtain ⟨ν, hνeq⟩ := ZFSet.mem_range.mp hz
      have hνH1 := ord_toZFSet_mem_H (ν.2.trans_lt (lt_trans hη hM.lt_omega_one))
      exact ⟨mkH hνH1, mkH (ZFSet.kuratowskiPair_mem_hereditarilyLt h0 hνH1 (mem_H z)), rfl,
        ZFSet.mem_towerPrefix_iff.mpr ⟨ν.1, ν.2, congrArg (ZFSet.pair _) hνeq⟩⟩
  refine ⟨hR, ?_, ?_⟩
  · have hsH1 : ∀ X ∈ ZFSet.countableElemSubmodels,
        (ZFSet.ordHeight X).toZFSet ∈ H_ (Cardinal.aleph 1) ∧
        (ZFSet.ordHeight X + 1).toZFSet ∈ H_ (Cardinal.aleph 1) ∧
        ({(ZFSet.ordHeight X + 1).toZFSet} : ZFSet.{u}) ∈ H_ (Cardinal.aleph 1) := fun _ hX ↦
      let hδ := ZFSet.ordHeight_lt_omega_one hX
      let h2 := ord_toZFSet_mem_H ((Cardinal.isSuccLimit_ord h0).add_one_lt hδ)
      ⟨ord_toZFSet_mem_H hδ, h2, ZFSet.singleton_mem_hereditarilyLt h0 h2⟩
    have hGH1 : (ZFSet.range fun ν : Set.Iic η ↦
        ZFSet.pair (M ν.1) {(ZFSet.ordHeight (M ν.1) + 1).toZFSet}) ∈ H_ (Cardinal.aleph 1) :=
      mem_hereditarilyLt_aleph_one_of_countable_subset
        (by rw [ZFSet.coe_range]; exact Set.countable_range _) fun _ hz ↦
          let ⟨ν, h⟩ := ZFSet.mem_range.mp hz; let hX := hM.mem_submodels ν.1 (ν.2.trans hη.le)
          h ▸ ZFSet.kuratowskiPair_mem_hereditarilyLt h0
            (ZFSet.mem_hereditarilyLt_aleph_one_of_mem_countableElemSubmodels hX) (hsH1 _ hX).2.2
    refine elemSubmodel_mem_of_char hsub
      (∀' (fMem (Fin.last 2) (Fin.last 1).castSucc ⇔ ∃' (fMem (Fin.last 3) (cs₃ (0 : Fin 1)) ⊓
        ∃' ((∀' (fMem (Fin.last 5) (Fin.last 4).castSucc ⇔
              (fMem (Fin.last 5) (cs₂ (Fin.last 3)) ⊓ fIsOrdinal (Fin.last 5)))) ⊓
          ∃' (fIsSucc (Fin.last 4).castSucc (Fin.last 5) ⊓
            ∃' (fIsUpair (Fin.last 5).castSucc (Fin.last 5).castSucc (Fin.last 6) ⊓
              fIsPair (cs₃ (Fin.last 3)) (Fin.last 6) (cs₄ (Fin.last 2))))))))
      ![ZFSet.range fun ν : Set.Iic η ↦ M ν.1] (Fin.cases hR fun i ↦ i.elim0) hGH1 fun _ ↦ ?_
    simp only [BoundedFormula.realize_all, BoundedFormula.realize_iff, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, realize_fMem_H, realize_fIsOrdinal, realize_fIsSucc,
      realize_fIsUpair, realize_fIsPair h0, Fin.snoc_last, Fin.snoc_castSucc]
    refine forall_congr' fun _ ↦ iff_congr Iff.rfl ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨X, hXR, d, hd, s, hseq, u, hueq, hzeq⟩
      obtain ⟨ν, hνX⟩ := ZFSet.mem_range.mp hXR
      have hX := hνX ▸ hM.mem_submodels ν.1 (ν.2.trans hη.le)
      have hd_eq : d.1 = (ZFSet.ordHeight X.1).toZFSet := ZFSet.ext fun _ ↦ ⟨fun hw ↦ by
        obtain ⟨hwX, ho⟩ := (hd (mkH (htr.mem_of_mem (mem_H d) hw))).1 hw
        obtain ⟨γ, rfl⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.mp ho
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
          ((ZFSet.lt_ordHeight_iff_of_mem_countableElemSubmodels hX).mpr hwX), fun hw ↦ by
        obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hw
        have hγX := (ZFSet.lt_ordHeight_iff_of_mem_countableElemSubmodels hX).mp hγ
        exact (hd (mkH (hX.2.1 hγX))).2 ⟨hγX, ZFSet.isOrdinal_toZFSet γ⟩⟩
      rw [hzeq, hueq, ZFSet.pair_eq_singleton, hseq, hd_eq, ← Ordinal.toZFSet_add_one, ← hνX]
      exact ZFSet.mem_range.mpr ⟨ν, rfl⟩
    · obtain ⟨ν, hzeq⟩ := ZFSet.mem_range.mp hz
      have hX := hM.mem_submodels ν.1 (ν.2.trans hη.le); obtain ⟨hd1, hs1, hu1⟩ := hsH1 _ hX
      refine ⟨mkH (ZFSet.mem_hereditarilyLt_aleph_one_of_mem_countableElemSubmodels hX),
        ZFSet.mem_range.mpr ⟨ν, rfl⟩, mkH hd1, fun _ ↦ ⟨fun hw ↦ ?_, fun ⟨hwX, ho⟩ ↦ ?_⟩,
        mkH hs1, Ordinal.toZFSet_add_one _, mkH hu1, by simp [ZFSet.pair_eq_singleton], hzeq.symm⟩
      · obtain ⟨γ, hγ, h⟩ := Ordinal.mem_toZFSet_iff.mp hw
        exact ⟨h ▸ (ZFSet.lt_ordHeight_iff_of_mem_countableElemSubmodels hX).mp hγ,
          h ▸ ZFSet.isOrdinal_toZFSet γ⟩
      · obtain ⟨γ, h⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.mp ho; rw [← h] at hwX ⊢
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
          ((ZFSet.lt_ordHeight_iff_of_mem_countableElemSubmodels hX).mpr hwX)
  · let fNonLim : Language.setTheory.BoundedFormula Empty 4 :=
      (∀' (∼(fMem (Fin.last 4) (Fin.last 3).castSucc))) ⊔
      (∃' (fMem (Fin.last 4) (Fin.last 3).castSucc ⊓
        ∀' (fMem (Fin.last 5) (cs₂ (Fin.last 3)) ⟹
          (fEq (Fin.last 5) (Fin.last 4).castSucc ⊔ fMem (Fin.last 5) (Fin.last 4).castSucc))))
    have hreal_nonLim : ∀ (xs : Fin 4 → ↥((H_ (Cardinal.aleph 1)).toSubstructure))
        {ν : Ordinal.{u}}, (xs (Fin.last 3)).1 = ν.toZFSet →
        (fNonLim.Realize Empty.elim xs ↔ ¬ Order.IsSuccLimit ν) := fun xs {ν} hνeq ↦ by
      simp only [fNonLim, BoundedFormula.realize_sup, BoundedFormula.realize_all,
        BoundedFormula.realize_not, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
        BoundedFormula.realize_imp, realize_fMem_H, realize_fEq_H, Fin.snoc_last,
        Fin.snoc_castSucc, hνeq, not_isSuccLimit_iff_toZFSet]
      have hνH1 : ν.toZFSet ∈ H_ (Cardinal.aleph 1) := hνeq ▸ mem_H (xs _)
      exact or_congr ⟨fun h _ hu ↦ h (mkH (htr.mem_of_mem hνH1 hu)) hu, fun h u ↦ h u.1⟩
        ⟨fun ⟨b, hb, hmax⟩ ↦ ⟨b.1, hb, fun _ hu ↦ hmax (mkH (htr.mem_of_mem hνH1 hu)) hu⟩,
         fun ⟨b, hb, hmax⟩ ↦ ⟨mkH (htr.mem_of_mem hνH1 hb), hb, fun u hu ↦ hmax u.1 hu⟩⟩
    refine elemSubmodel_mem_of_char hsub (∀' (fMem (Fin.last 2) (Fin.last 1).castSucc ⇔
      ∃' ((∃' (fIsPair (Fin.last 3).castSucc (cs₂ (Fin.last 2)) (Fin.last 4) ⊓
        fMem (Fin.last 4) (cs₄ (0 : Fin 1)))) ⊓ fNonLim)))
      ![ZFSet.towerPrefix M η] (Fin.cases (hM.prefix_mem η hη) fun i ↦ i.elim0)
      (ZFSet.mem_hereditarilyLt_of_subset ZFSet.sep_subset (hsub.1 hR)) fun _ ↦ ?_
    simp only [BoundedFormula.realize_all, BoundedFormula.realize_iff, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, realize_fMem_H, realize_fIsPair h0, Fin.snoc_last,
      Fin.snoc_castSucc]
    refine forall_congr' fun z ↦ iff_congr Iff.rfl ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨_, ⟨_, hpeq, hpP⟩, hnl⟩
      obtain ⟨ν, hν, hp'⟩ := ZFSet.mem_towerPrefix_iff.mp (hpeq ▸ hpP)
      obtain ⟨ha_eq, hz_eq⟩ := ZFSet.pair_injective hp'
      exact ZFSet.mem_sep.mpr ⟨ZFSet.mem_range.mpr ⟨⟨ν, hν⟩, hz_eq⟩,
        ν, hν, (hreal_nonLim _ ha_eq.symm).mp hnl, hz_eq⟩
    · obtain ⟨_, ν, hν, hnlim, hzeq⟩ := ZFSet.mem_sep.mp hz
      have hνH1 := ord_toZFSet_mem_H (hν.trans_lt (lt_trans hη hM.lt_omega_one))
      exact ⟨mkH hνH1, ⟨mkH (ZFSet.kuratowskiPair_mem_hereditarilyLt h0 hνH1 (mem_H z)), rfl,
        ZFSet.mem_towerPrefix_iff.mpr ⟨ν, hν, congrArg (ZFSet.pair _) hzeq⟩⟩,
        (hreal_nonLim _ rfl).mpr hnlim⟩

/-- Limit-step preservation for `IsSubmodelTower`: genericity below $\delta$ passes to $M_\delta$.
-/
theorem IsSubmodelTower.isZFGenericCond_of_isSuccLimit {β : Ordinal.{u}}
    {M : Ordinal.{u} → ZFSet.{u}} (hM : IsSubmodelTower β M) {δ : Ordinal.{u}} (hδ : δ ≤ β)
    (hlim : Order.IsSuccLimit δ) {pSet leSet q : ZFSet.{u}} (hq : q ∈ pSet)
    (hgen : ∀ η < δ, ZFSet.IsZFGenericCond pSet leSet (M η) q) :
    ZFSet.IsZFGenericCond pSet leSet (M δ) q := by
  refine ⟨hq, fun D hDδ hD ↦ ?_⟩
  rw [hM.limit_eq δ hδ hlim, ZFSet.mem_iUnion] at hDδ; obtain ⟨η, hDη⟩ := hDδ
  exact ZFSet.isZFPredenseBelow_mono (fun z hz ↦ ZFSet.mem_inter.mpr ⟨(ZFSet.mem_inter.mp hz).1,
    hM.limit_eq δ hδ hlim ▸ ZFSet.subset_iUnion (fun ξ : Set.Iio δ ↦ M ξ.1) η
      (ZFSet.mem_inter.mp hz).2⟩) ((hgen η.1 η.2).2 D hDη hD)

end Papers.arxiv_2409_09697
