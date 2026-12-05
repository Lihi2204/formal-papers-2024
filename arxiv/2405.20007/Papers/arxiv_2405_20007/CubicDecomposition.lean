module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhanshi Gupta, "On the restriction of
   some irreducible mod $p$ representations", arXiv:2405.20007,
   https://arxiv.org/abs/2405.20007. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20007.QuadraticDecomposition

import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Cubic Extension Restriction ($\mathbb{F}_{p^3} / \mathbb{F}_p$)

This module formalizes Section 4 (`\label{S4}`, restriction when $\mathbb{F}_q / \mathbb{F}_p$ has
degree $3$) of Shubhanshi Gupta, *"On the restriction of some irreducible mod $p$
representations"* (`arXiv:2405.20007`):

* `cubicMultCase1`, `cubicMultCase2`, `cubicMult`: closed-form multiplicity functions
  (lines 452–469) for $V_{r_1 + r_2 + r_3 - 2i}(i)$ in $V_{r_1} \otimes V_{r_2} \otimes V_{r_3}$.
* `equiv_tprod3_symDetRep_case1`, `equiv_tprod3_symDetRep_case2`, `equiv_tprod3_symDetRep`,
  `equiv_resPiSymDetRepFinThree`: **Theorem `\label{T3}`** (lines 452–502) Cases (1)
  ($r_1 \ge r_2 + r_3$) and (2) ($r_1 < r_2 + r_3$), proved by induction on $r_3$ using Theorem
  `\label{T2}` and tensor-sum distributivity.
* `equiv_resPiSymDetRepFinThree_twist` (**Remark at lines 504–507**): twisted form
  $V_{(r_1, r_2, r_3)}(k)|_{G_p} \cong \bigoplus_{i=0}^{r_2+r_3}
  \alpha_i V_{r_1 + r_2 + r_3 - 2i}(i + k)$.
* `equiv_resSL_tprod3_symDetRep`, `equiv_resSL_piSymDetRepFinThree` (**Corollary at lines
  509–530**): restriction to $\mathrm{SL}_2(\mathbb{F}_p)$ in Cases (1) and (2).

The remarks and open conjecture of Section 5 are formalized separately in
`Papers.arxiv_2405_20007.SymmetricSquareRemarks`.
-/

public section

namespace Papers.arxiv_2405_20007

open Matrix
open scoped MonoidAlgebra TensorProduct DirectSum

/-! ### Multiplicities and Section 4 Helper Equivalences -/

section CubicMultiplicities

/-- Closed-form multiplicity for Theorem `\label{T3}` Case (1) ($r_1 \ge r_2 + r_3$), where
$0 \le r_3 \le r_2 \le r_1$ and $i \le r_2 + r_3$. -/
def cubicMultCase1 (r₂ r₃ i : ℕ) : ℕ :=
  if i ≤ r₃ then i + 1
  else if i ≤ r₂ then r₃ + 1
  else r₂ + r₃ + 1 - i

/-- Closed-form multiplicity for Theorem `\label{T3}` Case (2) ($r_1 < r_2 + r_3$), where
$0 \le r_3 \le r_2 \le r_1$. Zero for $2i > r_1 + r_2 + r_3$. -/
def cubicMultCase2 (r₁ r₂ r₃ i : ℕ) : ℕ :=
  if 2 * i ≤ r₁ + r₂ + r₃ then
    if i ≤ r₃ then i + 1
    else if i ≤ r₂ then r₃ + 1
    else if i ≤ r₁ then r₂ + r₃ + 1 - i
    else r₁ + r₂ + r₃ + 1 - 2 * i
  else 0

/-- Unified multiplicity $\alpha_i$ for $0 \le i \le r_2 + r_3$ in Theorem `\label{T3}`. -/
def cubicMult (r₁ r₂ r₃ i : ℕ) : ℕ :=
  if r₂ + r₃ ≤ r₁ then cubicMultCase1 r₂ r₃ i else cubicMultCase2 r₁ r₂ r₃ i

theorem cubicMultCase1_eq_ite {r₂ r₃ i : ℕ} (hle : r₃ ≤ r₂) (hi : i ≤ r₂ + r₃) :
    cubicMultCase1 r₂ r₃ i =
      (if i ≤ r₃ then i + 1 else 0) +
        (if r₃ + 1 ≤ i ∧ i ≤ r₂ then r₃ + 1 else 0) +
        (if r₂ + 1 ≤ i ∧ i ≤ r₂ + r₃ then r₃ + (r₂ + 1) - i else 0) := by
  dsimp only [cubicMultCase1]
  split_ifs <;> omega

theorem cubicMultCase2_eq_ite {r₁ r₂ r₃ i : ℕ} (h32 : r₃ ≤ r₂) (h21 : r₂ ≤ r₁) :
    cubicMultCase2 r₁ r₂ r₃ i =
      (if i ≤ r₃ ∧ 2 * i ≤ r₁ + r₂ + r₃ then i + 1 else 0) +
        (if r₃ + 1 ≤ i ∧ i ≤ r₂ ∧ 2 * i ≤ r₁ + r₂ + r₃ then r₃ + 1 else 0) +
        (if r₂ + 1 ≤ i ∧ i ≤ r₁ ∧ 2 * i ≤ r₁ + r₂ + r₃ then r₃ + (r₂ + 1) - i else 0) +
        (if r₁ + 1 ≤ i ∧ i ≤ (r₁ + r₂ + r₃) / 2 then r₁ + r₂ + r₃ - 2 * i + 1 else 0) := by
  dsimp only [cubicMultCase2]
  have hdiv : i ≤ (r₁ + r₂ + r₃) / 2 ↔ 2 * i ≤ r₁ + r₂ + r₃ := by omega
  by_cases hbound : 2 * i ≤ r₁ + r₂ + r₃
  · have hbound' : i ≤ (r₁ + r₂ + r₃) / 2 := hdiv.mpr hbound
    split_ifs <;> omega
  · have hbound' : ¬ i ≤ (r₁ + r₂ + r₃) / 2 := fun h ↦ hbound (hdiv.mp h)
    split_ifs <;> omega

private theorem cubicMultCase1_base {r₂ : ℕ} (i : Fin (r₂ + 1)) :
    cubicMultCase1 r₂ 0 i.1 = 1 := by
  dsimp only [cubicMultCase1]
  have hi : i.1 ≤ r₂ := Nat.le_of_lt_succ i.2
  split_ifs <;> omega

private theorem cubicMultCase1_rec {r₂ r₃ : ℕ} (h32 : r₃ + 1 ≤ r₂)
    (i : ℕ) (hi : i ≤ r₂ + (r₃ + 1)) :
    cubicMultCase1 r₂ (r₃ + 1) i =
      1 + if 1 ≤ i ∧ i ≤ r₂ + r₃ then cubicMultCase1 (r₂ - 1) r₃ (i - 1) else 0 := by
  dsimp only [cubicMultCase1]
  split_ifs <;> omega

private theorem cubicMultCase2_rec {r₁ r₂ r₃ : ℕ} (h32 : r₃ + 1 ≤ r₂) (h21 : r₂ ≤ r₁)
    (h1 : r₁ < r₂ + (r₃ + 1)) (i : ℕ) :
    cubicMultCase2 r₁ r₂ (r₃ + 1) i =
      (if i ≤ r₁ then 1 else 0) +
        if 1 ≤ i then cubicMult r₁ (r₂ - 1) r₃ (i - 1) else 0 := by
  dsimp only [cubicMult, cubicMultCase1, cubicMultCase2]
  split_ifs <;> omega

private noncomputable def prodCongr {k G V₁ V₂ W₁ W₂ : Type*} [CommSemiring k] [Monoid G]
    [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
    [AddCommMonoid W₁] [Module k W₁] [AddCommMonoid W₂] [Module k W₂]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    {σ₁ : Representation k G W₁} {σ₂ : Representation k G W₂}
    (e₁ : ρ₁.Equiv σ₁) (e₂ : ρ₂.Equiv σ₂) : (ρ₁.prod ρ₂).Equiv (σ₁.prod σ₂) :=
  Representation.Equiv.mk (e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv) fun g ↦
    LinearMap.ext fun p ↦ Prod.ext
      (Representation.IntertwiningMap.isIntertwining ρ₁ σ₁ e₁.toIntertwiningMap g p.1)
      (Representation.IntertwiningMap.isIntertwining ρ₂ σ₂ e₂.toIntertwiningMap g p.2)

private noncomputable def directSumReindex {k G ι κ : Type*} [CommSemiring k] [Monoid G]
    {V : ι → Type*} {W : κ → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    [∀ j, AddCommMonoid (W j)] [∀ j, Module k (W j)]
    (ρ : ∀ i, Representation k G (V i)) (σ : ∀ j, Representation k G (W j))
    (e : ι ≃ κ) (h : ∀ i, (ρ i).Equiv (σ (e i))) :
    (Representation.directSum ρ).Equiv (Representation.directSum σ) :=
  (Representation.Equiv.mk (DirectSum.lequivCongrLeft k e) fun g ↦
    LinearMap.ext fun x ↦ DirectSum.ext fun j ↦ by simp [DirectSum.lequivCongrLeft_apply]).trans
    (Representation.directSumCongrEquiv fun j ↦
      (h (e.symm j)).trans (by rw [e.apply_symm_apply]; exact Representation.Equiv.refl _))

private noncomputable def directSumFintypeMultiCombine {k G : Type*} [CommSemiring k] [Monoid G]
    {n : ℕ} {V : Fin n → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i, Representation k G (V i)) (a b c : Fin n → ℕ)
    (hc : ∀ i, c i = a i + b i) :
    ((Representation.directSum fun i ↦
        Representation.directSum fun _ : Fin (a i) ↦ ρ i).prod
      (Representation.directSum fun i ↦
        Representation.directSum fun _ : Fin (b i) ↦ ρ i)).Equiv
      (Representation.directSum fun i ↦
        Representation.directSum fun _ : Fin (c i) ↦ ρ i) := by
  classical
  let eA := DirectSum.linearEquivFunOnFintype k (Fin n) (fun i ↦ ⨁ _ : Fin (a i), V i)
  let eB := DirectSum.linearEquivFunOnFintype k (Fin n) (fun i ↦ ⨁ _ : Fin (b i), V i)
  let eC := DirectSum.linearEquivFunOnFintype k (Fin n) (fun i ↦ ⨁ _ : Fin (c i), V i)
  let eTerm (i : Fin n) :
      ((Representation.directSum fun _ : Fin (a i) ↦ ρ i).prod
        (Representation.directSum fun _ : Fin (b i) ↦ ρ i)).Equiv
      (Representation.directSum fun _ : Fin (c i) ↦ ρ i) :=
    let dA := DirectSum.linearEquivFunOnFintype k (Fin (a i)) (fun _ ↦ V i)
    let dB := DirectSum.linearEquivFunOnFintype k (Fin (b i)) (fun _ ↦ V i)
    let dC := DirectSum.linearEquivFunOnFintype k (Fin (c i)) (fun _ ↦ V i)
    let α : Fin (a i) ⊕ Fin (b i) ≃ Fin (c i) := finSumFinEquiv.trans (finCongr (hc i).symm)
    let piTerm : ((Fin (a i) → V i) × (Fin (b i) → V i)) ≃ₗ[k] (Fin (c i) → V i) :=
      { toFun := fun fg idx ↦ Sum.elim fg.1 fg.2 (α.symm idx)
        invFun := fun h ↦ (fun j ↦ h (α (Sum.inl j)), fun j ↦ h (α (Sum.inr j)))
        left_inv := fun ⟨f₁, f₂⟩ ↦ Prod.ext
          (funext fun j ↦ by simp)
          (funext fun j ↦ by simp)
        right_inv := fun h ↦ funext fun idx ↦ by
          cases hq : α.symm idx with
          | inl j =>
            have hk := α.symm_apply_eq.mp hq
            dsimp only
            rw [hq, Sum.elim_inl, hk]
          | inr j =>
            have hk := α.symm_apply_eq.mp hq
            dsimp only
            rw [hq, Sum.elim_inr, hk]
        map_add' := fun _ _ ↦ funext fun idx ↦ by
          cases hq : α.symm idx <;> simp [hq]
        map_smul' := fun _ _ ↦ funext fun idx ↦ by
          cases hq : α.symm idx <;> simp [hq] }
    Representation.Equiv.mk ((dA.prodCongr dB).trans (piTerm.trans dC.symm)) fun g ↦
      LinearMap.ext fun ⟨x₁, x₂⟩ ↦ DirectSum.ext fun idx ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
          LinearEquiv.prodCongr_apply, Representation.prod_apply_apply,
          Representation.directSum_apply, DirectSum.lmap_apply]
        have happly (f : Fin (c i) → V i) : dC.symm f idx = f idx := by
          rw [← DirectSum.linearEquivFunOnFintype_apply k (Fin (c i)) (fun _ ↦ V i) (dC.symm f)]
          exact congrFun (dC.apply_symm_apply f) idx
        rw [happly, happly]
        dsimp only [piTerm, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        cases hq : α.symm idx with
        | inl j =>
          simp only [Sum.elim_inl, dA, DirectSum.linearEquivFunOnFintype_apply,
            DirectSum.lmap_apply]
        | inr j =>
          simp only [Sum.elim_inr, dB, DirectSum.linearEquivFunOnFintype_apply,
            DirectSum.lmap_apply]
  let eProdPi :
      ((∀ i : Fin n, ⨁ _ : Fin (a i), V i) × (∀ i : Fin n, ⨁ _ : Fin (b i), V i)) ≃ₗ[k]
        (∀ i : Fin n, (⨁ _ : Fin (a i), V i) × (⨁ _ : Fin (b i), V i)) :=
    { toFun := fun ⟨f, g⟩ i ↦ (f i, g i)
      invFun := fun h ↦ (fun i ↦ (h i).1, fun i ↦ (h i).2)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eLin := ((eA.prodCongr eB).trans eProdPi).trans
    ((LinearEquiv.piCongrRight fun i ↦ (eTerm i).toLinearEquiv).trans eC.symm)
  refine Representation.Equiv.mk eLin fun g ↦ ?_
  refine LinearMap.ext fun ⟨x₁, x₂⟩ ↦ DirectSum.ext fun i ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    LinearEquiv.prodCongr_apply, Representation.prod_apply_apply,
    Representation.directSum_apply, eLin, DirectSum.lmap_apply]
  have happly (f : ∀ j : Fin n, ⨁ _ : Fin (c j), V j) : eC.symm f i = f i := by
    rw [← DirectSum.linearEquivFunOnFintype_apply k (Fin n)
      (fun j ↦ ⨁ _ : Fin (c j), V j) (eC.symm f)]
    exact congrFun (eC.apply_symm_apply f) i
  rw [happly, happly]
  simp only [LinearEquiv.piCongrRight_apply, eProdPi, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, eA, eB, DirectSum.linearEquivFunOnFintype_apply, DirectSum.lmap_apply]
  exact LinearMap.congr_fun ((eTerm i).isIntertwining' g) (x₁ i, x₂ i)

private noncomputable def directSumFinSuccEquivCubic {k G : Type*} [CommSemiring k] [Monoid G]
    {n : ℕ} {V : Fin (n + 1) → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i : Fin (n + 1), Representation k G (V i)) :
    (Representation.directSum ρ).Equiv
      ((ρ 0).prod (Representation.directSum fun i : Fin n ↦ ρ i.succ)) :=
  let fTail := DirectSum.linearEquivFunOnFintype k (Fin n) (fun i ↦ V i.succ)
  let ePi : (∀ i : Fin (n + 1), V i) ≃ₗ[k] V 0 × (∀ i : Fin n, V i.succ) :=
    { toFun := fun f ↦ (f 0, fun i ↦ f i.succ), invFun := fun p i ↦ Fin.cases p.1 p.2 i
      left_inv := fun f ↦ funext fun i ↦ by cases i using Fin.cases <;> rfl
      right_inv := fun _ ↦ Prod.ext rfl rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let eDS := (DirectSum.linearEquivFunOnFintype k (Fin (n + 1)) V).trans
    (ePi.trans (LinearEquiv.prodCongr (LinearEquiv.refl k (V 0)) fTail.symm))
  Representation.Equiv.mk eDS fun g ↦ LinearMap.ext fun x ↦ Prod.ext
    (by simp [eDS, ePi, Representation.directSum_apply])
    (DirectSum.ext fun i ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
        Representation.directSum_apply, Representation.prod_apply_apply,
        LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, DirectSum.linearEquivFunOnFintype_apply,
        DirectSum.lmap_apply, eDS, ePi]
      rw [← DirectSum.linearEquivFunOnFintype_apply k (Fin n) _ (fTail.symm _),
        LinearEquiv.apply_symm_apply,
        ← DirectSum.linearEquivFunOnFintype_apply k (Fin n) _ (fTail.symm _),
        LinearEquiv.apply_symm_apply])

private noncomputable def directSumSingleEquiv {k G : Type*} [CommSemiring k] [Monoid G]
    {n : ℕ} {V : Fin n → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i : Fin n, Representation k G (V i)) :
    (Representation.directSum ρ).Equiv
      (Representation.directSum fun i : Fin n ↦
        Representation.directSum fun _ : Fin 1 ↦ ρ i) :=
  Representation.directSumCongrEquiv fun i ↦
    Representation.Equiv.mk
      { toFun := fun v ↦ DirectSum.lof k (Fin 1) (fun _ ↦ V i) 0 v
        invFun := fun f ↦ f 0
        left_inv := fun v ↦ by simp
        right_inv := fun f ↦ DirectSum.ext fun j ↦ by
          obtain rfl := Fin.eq_zero j; simp
        map_add' := fun _ _ ↦ map_add _ _ _
        map_smul' := fun _ _ ↦ map_smul _ _ _ }
      fun g ↦ LinearMap.ext fun v ↦ DirectSum.ext fun j ↦ by
        obtain rfl := Fin.eq_zero j; simp

private noncomputable def directSumSuccPadRight {k G : Type*} [CommSemiring k] [Monoid G]
    {n m : ℕ} (hnm : n ≤ m) {V : Fin m → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i : Fin m, Representation k G (V i))
    {W : Fin n → Type*} [∀ j, AddCommMonoid (W j)] [∀ j, Module k (W j)]
    (σ : ∀ j : Fin n, Representation k G (W j))
    (h : ∀ j : Fin n, (σ j).Equiv (ρ ⟨j.1, by omega⟩)) :
    (Representation.directSum σ).Equiv
      (Representation.directSum fun i : Fin m ↦
        Representation.directSum fun _ : Fin (if i.1 < n then 1 else 0) ↦ ρ i) := by
  classical
  let eIdx : Fin n ≃ { i : Fin m // i.1 < n } :=
    { toFun := fun j ↦ ⟨⟨j.1, by omega⟩, j.2⟩
      invFun := fun i ↦ ⟨i.1.1, i.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e1 : (Representation.directSum σ).Equiv
      (Representation.directSum fun p : { i : Fin m // i.1 < n } ↦ ρ p.1) :=
    directSumReindex σ _ eIdx fun j ↦ h j
  refine e1.trans ?_
  let dL := DirectSum.linearEquivFunOnFintype k { i : Fin m // i.1 < n } (fun p ↦ V p.1)
  let dR := DirectSum.linearEquivFunOnFintype k (Fin m)
    (fun i ↦ ⨁ _ : Fin (if i.1 < n then 1 else 0), V i)
  let eFun : (∀ p : { i : Fin m // i.1 < n }, V p.1) ≃ₗ[k]
      (∀ i : Fin m, ⨁ _ : Fin (if i.1 < n then 1 else 0), V i) :=
    { toFun := fun f i ↦
        if hi : i.1 < n then
          DirectSum.lof k (Fin (if i.1 < n then 1 else 0)) (fun _ ↦ V i) ⟨0, by simp [hi]⟩
            (f ⟨i, hi⟩)
        else 0
      invFun := fun g p ↦ g p.1 ⟨0, by simp [p.2]⟩
      left_inv := fun f ↦ funext fun p ↦ by
        simp [p.2]
      right_inv := fun g ↦ funext fun i ↦ by
        by_cases hi : i.1 < n
        · simp only [hi, dite_true]
          refine DirectSum.ext fun j ↦ ?_
          have hj0 : j = ⟨0, by simp [hi]⟩ := Fin.ext (by
            have := j.2; simp [hi] at this; omega)
          subst hj0; simp
        · simp only [hi, dite_false]
          refine DirectSum.ext fun j ↦ ?_
          exfalso; have := j.2; simp [hi] at this
      map_add' := fun f₁ f₂ ↦ funext fun i ↦ by
        by_cases hi : i.1 < n <;> simp [hi, map_add]
      map_smul' := fun c f ↦ funext fun i ↦ by
        by_cases hi : i.1 < n <;> simp [hi, map_smul] }
  refine Representation.Equiv.mk (dL.trans (eFun.trans dR.symm)) fun g ↦ ?_
  refine LinearMap.ext fun x ↦ DirectSum.ext fun i ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    Representation.directSum_apply, DirectSum.lmap_apply]
  have happly (f : ∀ j : Fin m, ⨁ _ : Fin (if j.1 < n then 1 else 0), V j) :
      dR.symm f i = f i := by
    rw [← DirectSum.linearEquivFunOnFintype_apply k (Fin m) _ (dR.symm f)]
    exact congrFun (dR.apply_symm_apply f) i
  rw [happly, happly]
  dsimp only [eFun, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hi : i.1 < n
  · simp only [hi, dite_true]
    refine DirectSum.ext fun j ↦ ?_
    simp only [dL, DirectSum.linearEquivFunOnFintype_apply, DirectSum.lmap_apply,
      DirectSum.lof_eq_of]
    have hj : j = ⟨0, by simp [hi]⟩ := Fin.ext (by
      have := j.2; simp [hi] at this; omega)
    subst hj
    simp only [DirectSum.of_eq_same]
  · simp only [hi, dite_false, map_zero]

private noncomputable def directSumShiftAddOne {k G : Type*} [CommSemiring k] [Monoid G]
    {n m : ℕ} (hnm : n + 1 ≤ m) {V : Fin m → Type*} [∀ i, AddCommMonoid (V i)]
    [∀ i, Module k (V i)] (ρ : ∀ i : Fin m, Representation k G (V i))
    {W : Fin n → Type*} [∀ j, AddCommMonoid (W j)] [∀ j, Module k (W j)]
    (σ : ∀ j : Fin n, Representation k G (W j)) (a : Fin n → ℕ)
    (h : ∀ j : Fin n, (σ j).Equiv (ρ ⟨j.1 + 1, by omega⟩)) :
    (Representation.directSum fun j : Fin n ↦
        Representation.directSum fun _ : Fin (a j) ↦ σ j).Equiv
      (Representation.directSum fun i : Fin m ↦
        Representation.directSum fun _ : Fin (if hi : 1 ≤ i.1 ∧ i.1 ≤ n then
          a ⟨i.1 - 1, by have := hi.1; have := hi.2; omega⟩ else 0) ↦ ρ i) := by
  classical
  let idxSub (i : Fin m) (hi : 1 ≤ i.1 ∧ i.1 ≤ n) : Fin n :=
    ⟨i.1 - 1, by have h1 := hi.1; have h2 := hi.2; omega⟩
  let bCount (i : Fin m) : ℕ :=
    if hi : 1 ≤ i.1 ∧ i.1 ≤ n then a (idxSub i hi) else 0
  let eIdx : Fin n ≃ { i : Fin m // 1 ≤ i.1 ∧ i.1 ≤ n } :=
    { toFun := fun j ↦ ⟨⟨j.1 + 1, by have hj := j.2; omega⟩,
        ⟨Nat.le_add_left 1 j.1, j.2⟩⟩
      invFun := fun i ↦ idxSub i.1 i.2
      left_inv := fun j ↦ Fin.ext (by simp [idxSub])
      right_inv := fun i ↦ Subtype.ext (Fin.ext (by
        have h1 := i.2.1; dsimp only [idxSub]; omega)) }
  have eStep1 :
      (Representation.directSum fun j : Fin n ↦
          Representation.directSum fun _ : Fin (a j) ↦ σ j).Equiv
        (Representation.directSum fun p : { i : Fin m // 1 ≤ i.1 ∧ i.1 ≤ n } ↦
          Representation.directSum fun _ : Fin (a (idxSub p.1 p.2)) ↦ ρ p.1) :=
    directSumReindex _ _ eIdx fun j ↦
      directSumReindex _ _ (finCongr (by simp [eIdx, idxSub])) fun _ ↦ h j
  let dL := DirectSum.linearEquivFunOnFintype k { i : Fin m // 1 ≤ i.1 ∧ i.1 ≤ n }
    (fun p ↦ ⨁ _ : Fin (a (idxSub p.1 p.2)), V p.1)
  let dR := DirectSum.linearEquivFunOnFintype k (Fin m) (fun i ↦ ⨁ _ : Fin (bCount i), V i)
  let castItem (i : Fin m) (hi : 1 ≤ i.1 ∧ i.1 ≤ n) :
      (⨁ _ : Fin (a (idxSub i hi)), V i) ≃ₗ[k] (⨁ _ : Fin (bCount i), V i) :=
    DirectSum.lequivCongrLeft k (finCongr (by simp [bCount, hi]))
  let eFun :
      (∀ p : { i : Fin m // 1 ≤ i.1 ∧ i.1 ≤ n },
          ⨁ _ : Fin (a (idxSub p.1 p.2)), V p.1) ≃ₗ[k]
        (∀ i : Fin m, ⨁ _ : Fin (bCount i), V i) :=
    { toFun := fun f i ↦
        if hi : 1 ≤ i.1 ∧ i.1 ≤ n then castItem i hi (f ⟨i, hi⟩) else 0
      invFun := fun g p ↦ (castItem p.1 p.2).symm (g p.1)
      left_inv := fun f ↦ funext fun p ↦ by
        simp [p.2]
      right_inv := fun g ↦ funext fun i ↦ by
        by_cases hi : 1 ≤ i.1 ∧ i.1 ≤ n
        · simp [hi]
        · simp only [hi, dite_false]
          refine DirectSum.ext fun j ↦ ?_
          exfalso; have := j.2; dsimp only [bCount] at this
          simp only [hi, dite_false] at this; omega
      map_add' := fun f₁ f₂ ↦ funext fun i ↦ by
        by_cases hi : 1 ≤ i.1 ∧ i.1 ≤ n <;> simp [hi, map_add]
      map_smul' := fun c f ↦ funext fun i ↦ by
        by_cases hi : 1 ≤ i.1 ∧ i.1 ≤ n <;> simp [hi, map_smul] }
  have eStep2 :
      (Representation.directSum fun p : { i : Fin m // 1 ≤ i.1 ∧ i.1 ≤ n } ↦
          Representation.directSum fun _ : Fin (a (idxSub p.1 p.2)) ↦ ρ p.1).Equiv
        (Representation.directSum fun i : Fin m ↦
          Representation.directSum fun _ : Fin (bCount i) ↦ ρ i) := by
    refine Representation.Equiv.mk (dL.trans (eFun.trans dR.symm)) fun g ↦ ?_
    refine LinearMap.ext fun x ↦ DirectSum.ext fun i ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      Representation.directSum_apply, DirectSum.lmap_apply]
    have happly (f : ∀ j : Fin m, ⨁ _ : Fin (bCount j), V j) : dR.symm f i = f i := by
      rw [← DirectSum.linearEquivFunOnFintype_apply k (Fin m) _ (dR.symm f)]
      exact congrFun (dR.apply_symm_apply f) i
    rw [happly, happly]
    dsimp only [eFun, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hi : 1 ≤ i.1 ∧ i.1 ≤ n
    · simp only [hi, dL, DirectSum.linearEquivFunOnFintype_apply, DirectSum.lmap_apply]
      refine DirectSum.ext fun j ↦ ?_
      simp [castItem, DirectSum.lequivCongrLeft_apply]
    · simp only [hi, dite_false, map_zero]
  exact eStep1.trans eStep2

private theorem cubicMult_eq_rec {r₁ r₂ r₃ : ℕ} (h32 : r₃ + 1 ≤ r₂) (h21 : r₂ ≤ r₁)
    (i : ℕ) (hi : i ≤ r₂ + (r₃ + 1)) :
    cubicMult r₁ r₂ (r₃ + 1) i =
      (if i < min r₁ (r₂ + (r₃ + 1)) + 1 then 1 else 0) +
        (if 1 ≤ i ∧ i ≤ (r₂ - 1) + r₃ + 1 then
          cubicMult r₁ (r₂ - 1) r₃ (i - 1) else 0) := by
  dsimp only [cubicMult, cubicMultCase1, cubicMultCase2]
  by_cases h1 : r₂ + (r₃ + 1) ≤ r₁ <;>
    by_cases h2 : (r₂ - 1) + r₃ ≤ r₁ <;>
    split_ifs <;> omega

private noncomputable def tprodCompEquivCubic {k G H V W : Type*} [CommSemiring k] [Monoid G]
    [Monoid H] [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
    (ρ : Representation k G V) (σ : Representation k G W) (φ : H →* G) :
    (Representation.tprod (ρ.comp φ) (σ.comp φ)).Equiv ((ρ.tprod σ).comp φ) :=
  Representation.Equiv.mk (LinearEquiv.refl k _) fun _ ↦ TensorProduct.ext' fun _ _ ↦ rfl

private noncomputable def resSymDetRepEquivCubic {H : Type*} [Monoid H] (k : Type) [CommRing k]
    (φ : H →* GL (Fin 2) k) {r₁ r₂ : ℕ} {m₁ m₂ : ℤ} (hr : r₁ = r₂) (hm : m₁ = m₂) :
    Representation.Equiv ((symDetRep k r₁ m₁).comp φ) ((symDetRep k r₂ m₂).comp φ) := by
  subst hr; subst hm; exact Representation.Equiv.refl _

private noncomputable def charTwistSymDetRepCompCubic {H : Type*} [Monoid H] (k : Type)
    [CommRing k] (φ : H →* GL (Fin 2) k) (r : ℕ) (m₁ m₂ : ℤ) :
    Representation.Equiv
      (Representation.charTwist ((detPowChar k m₁).comp φ) ((symDetRep k r m₂).comp φ))
      ((symDetRep k r (m₁ + m₂)).comp φ) :=
  (MonoidHom.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [MonoidHom.comp_apply, Representation.charTwist_apply_apply, detPowChar_apply,
      smul_smul, ← Units.val_mul, ← _root_.zpow_add] :
    Representation.charTwist ((detPowChar k m₁).comp φ) ((symDetRep k r m₂).comp φ) =
      (symDetRep k r (m₁ + m₂)).comp φ) ▸ Representation.Equiv.refl _

end CubicMultiplicities

section TheoremT3

/-- **Theorem `\label{T3}` (Gupta, Section 4), unified form.**
For $0 \le r_3 \le r_2 \le r_1 < p - r_2 - r_3$, the $G_p$-representation
$V_{r_1} \otimes V_{r_2} \otimes V_{r_3}$ decomposes as
$\bigoplus_{i=0}^{r_2+r_3} \alpha_i V_{r_1 + r_2 + r_3 - 2i}(i)$, where $\alpha_i$ equals
`cubicMult r₁ r₂ r₃ i`. -/
theorem equiv_tprod3_symDetRep (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k]
    {r₁ r₂ r₃ : ℕ} (h32 : r₃ ≤ r₂) (h21 : r₂ ≤ r₁) (hr : r₁ + r₂ + r₃ < p) :
    Nonempty (Representation.Equiv
      (Representation.tprod ((symDetRep k r₁ 0).comp (resGLHom p k))
        (Representation.tprod ((symDetRep k r₂ 0).comp (resGLHom p k))
          ((symDetRep k r₃ 0).comp (resGLHom p k))))
      (Representation.directSum fun i : Fin (r₂ + r₃ + 1) ↦
        Representation.directSum fun _ : Fin (cubicMult r₁ r₂ r₃ i.1) ↦
          (symDetRep k (r₁ + r₂ + r₃ - 2 * i.1) (i.1 : ℤ)).comp (resGLHom p k))) := by
  let φ := resGLHom p k
  let V : ∀ (r : ℕ) (m : ℤ),
      Representation k (GL (Fin 2) (ZMod p)) (Sym[k]^r (Fin 2 → k)) :=
    fun r m ↦ (symDetRep k r m).comp φ
  induction r₃ generalizing r₂ with
  | zero =>
    obtain ⟨e_unit⟩ := tprod_symDetRep_zero_right k r₂
    obtain ⟨e_quad⟩ := equiv_tprod_symDetRep_resGL p k (r₁ := r₁) (r₂ := r₂) h21 (by omega)
    let e_mid : (Representation.tprod (V r₁ 0)
        (Representation.tprod (V r₂ 0) (V 0 0))).Equiv
        (Representation.tprod (V r₁ 0) (V r₂ 0)) :=
      Representation.Equiv.tprod (Representation.Equiv.refl _)
        ((tprodCompEquivCubic _ _ φ).trans (e_unit.res φ))
    let ρ : ∀ i : Fin (r₂ + 0 + 1),
        Representation k (GL (Fin 2) (ZMod p)) (Sym[k]^(r₁ + r₂ + 0 - 2 * i.1) (Fin 2 → k)) :=
      fun i ↦ V (r₁ + r₂ + 0 - 2 * i.1) (i.1 : ℤ)
    let e_reindex :
        (Representation.directSum fun i : Fin (r₂ + 1) ↦
            V (r₁ + r₂ - 2 * i.1) (i.1 : ℤ)).Equiv
          (Representation.directSum ρ) :=
      directSumReindex _ ρ (finCongr rfl) fun i ↦
        resSymDetRepEquivCubic k φ (by simp) (by simp)
    let e_mult :
        (Representation.directSum ρ).Equiv
          (Representation.directSum fun i : Fin (r₂ + 0 + 1) ↦
            Representation.directSum fun _ : Fin (cubicMult r₁ r₂ 0 i.1) ↦ ρ i) :=
      (directSumSingleEquiv ρ).trans (Representation.directSumCongrEquiv fun i ↦
        directSumReindex _ _ (finCongr (by
          have hi : i.1 ≤ r₂ := Nat.le_of_lt_succ i.2
          dsimp only [cubicMult, cubicMultCase1, cubicMultCase2]
          split_ifs <;> omega)) fun _ ↦ Representation.Equiv.refl _)
    exact ⟨e_mid.trans (e_quad.trans (e_reindex.trans e_mult))⟩
  | succ r₃ ih =>
    obtain ⟨e23_sum⟩ := equiv_tprod_symDetRep_resGL p k (r₁ := r₂) (r₂ := r₃ + 1) h32 (by omega)
    obtain ⟨e23_tail⟩ := equiv_tprod_symDetRep_resGL p k (r₁ := r₂ - 1) (r₂ := r₃)
      (by omega) (by omega)
    let σTail : ∀ i : Fin (r₃ + 1),
        Representation k (GL (Fin 2) (ZMod p))
          (Sym[k]^((r₂ - 1) + r₃ - 2 * i.1) (Fin 2 → k)) :=
      fun i ↦ V ((r₂ - 1) + r₃ - 2 * i.1) (i.1 : ℤ)
    let σSum : ∀ i : Fin (r₃ + 2),
        Representation k (GL (Fin 2) (ZMod p))
          (Sym[k]^(r₂ + (r₃ + 1) - 2 * i.1) (Fin 2 → k)) :=
      fun i ↦ V (r₂ + (r₃ + 1) - 2 * i.1) (i.1 : ℤ)
    let eTailTwist :
        (Representation.charTwist ((detPowChar k 1).comp φ)
            (Representation.directSum σTail)).Equiv
          (Representation.directSum fun i : Fin (r₃ + 1) ↦ σSum i.succ) :=
      (charTwistDirectSumEquiv _ _).trans (Representation.directSumCongrEquiv fun i ↦
        (charTwistSymDetRepCompCubic k φ _ 1 i.1).trans
          (resSymDetRepEquivCubic k φ (by simp only [Fin.val_succ]; omega)
            (by simp only [Fin.val_succ]; omega)))
    let e23_split : (Representation.tprod (V r₂ 0) (V (r₃ + 1) 0)).Equiv
        ((V (r₂ + (r₃ + 1)) 0).prod
          (Representation.charTwist ((detPowChar k 1).comp φ)
            (Representation.tprod (V (r₂ - 1) 0) (V r₃ 0)))) :=
      e23_sum.trans ((directSumFinSuccEquivCubic σSum).trans (prodCongr
        (resSymDetRepEquivCubic k φ (by simp) (by simp))
        (eTailTwist.symm.trans (equivCharTwistOfEquiv _ e23_tail.symm))))
    let ρ23A := V (r₂ + (r₃ + 1)) 0
    let ρ23B := Representation.charTwist ((detPowChar k 1).comp φ)
      (Representation.tprod (V (r₂ - 1) 0) (V r₃ 0))
    let eProdRight :
        ((V r₁ 0).tprod (ρ23A.prod ρ23B)).Equiv
          (((V r₁ 0).tprod ρ23A).prod ((V r₁ 0).tprod ρ23B)) :=
      Representation.Equiv.mk
        (TensorProduct.prodRight k k _ _ _) fun _ ↦ TensorProduct.ext' fun _ _ ↦ rfl
    let eDist := (Representation.Equiv.tprod (Representation.Equiv.refl (V r₁ 0)) e23_split).trans
      eProdRight
    obtain ⟨eA_quad⟩ := equiv_tprod_symDetRep_resGL_symm p k (r₁ := r₁) (r₂ := r₂ + (r₃ + 1))
      (by omega)
    obtain ⟨eB_ih⟩ := ih (r₂ := r₂ - 1) (by omega) (by omega) (by omega)
    let ρTarget : ∀ i : Fin (r₂ + (r₃ + 1) + 1),
        Representation k (GL (Fin 2) (ZMod p))
          (Sym[k]^(r₁ + r₂ + (r₃ + 1) - 2 * i.1) (Fin 2 → k)) :=
      fun i ↦ V (r₁ + r₂ + (r₃ + 1) - 2 * i.1) (i.1 : ℤ)
    let eA_pad := eA_quad.trans (directSumSuccPadRight (by omega) ρTarget
      (fun j : Fin (min r₁ (r₂ + (r₃ + 1)) + 1) ↦
        V (r₁ + (r₂ + (r₃ + 1)) - 2 * j.1) (j.1 : ℤ))
      fun j ↦ resSymDetRepEquivCubic k φ (by dsimp only; omega) (by simp))
    let σB : ∀ j : Fin ((r₂ - 1) + r₃ + 1),
        Representation k (GL (Fin 2) (ZMod p))
          (Sym[k]^(r₁ + (r₂ - 1) + r₃ - 2 * j.1) (Fin 2 → k)) :=
      fun j ↦ V (r₁ + (r₂ - 1) + r₃ - 2 * j.1) ((j.1 : ℤ) + 1)
    let eB_twist :
        (Representation.tprod (V r₁ 0)
          (Representation.charTwist ((detPowChar k 1).comp φ)
            (Representation.tprod (V (r₂ - 1) 0) (V r₃ 0)))).Equiv
          (Representation.directSum fun j : Fin ((r₂ - 1) + r₃ + 1) ↦
            Representation.directSum fun _ : Fin (cubicMult r₁ (r₂ - 1) r₃ j.1) ↦ σB j) :=
      (charTwistTprodRightEquiv ((detPowChar k 1).comp φ) _ _).trans
        ((equivCharTwistOfEquiv _ eB_ih).trans
          ((charTwistDirectSumEquiv _ _).trans (Representation.directSumCongrEquiv fun j ↦
            (charTwistDirectSumEquiv _ _).trans (Representation.directSumCongrEquiv fun _ ↦
              (charTwistSymDetRepCompCubic k φ _ 1 j.1).trans
                (resSymDetRepEquivCubic k φ (by omega) (by omega))))))
    let eB_shift := directSumShiftAddOne (n := (r₂ - 1) + r₃ + 1) (m := r₂ + (r₃ + 1) + 1)
      (by omega) ρTarget σB (fun j ↦ cubicMult r₁ (r₂ - 1) r₃ j.1)
      fun j ↦ resSymDetRepEquivCubic k φ (by dsimp only; omega) (by dsimp only; omega)
    let eB_pad := eB_twist.trans eB_shift
    let eComb := (eDist.trans (prodCongr eA_pad eB_pad)).trans
      (directSumFintypeMultiCombine ρTarget
        (fun i ↦ if i.1 < min r₁ (r₂ + (r₃ + 1)) + 1 then 1 else 0)
        (fun i ↦ if 1 ≤ i.1 ∧ i.1 ≤ (r₂ - 1) + r₃ + 1 then
          cubicMult r₁ (r₂ - 1) r₃ (i.1 - 1) else 0)
        (fun i ↦ cubicMult r₁ r₂ (r₃ + 1) i.1)
        fun i ↦ cubicMult_eq_rec h32 h21 i.1 (Nat.le_of_lt_succ i.2))
    exact ⟨eComb⟩

/-- **Theorem `\label{T3}` Case (1) (Gupta, Section 4).**
For $0 \le r_3 \le r_2 \le r_1$ with $r_1 + r_2 + r_3 < p$ and $r_1 \ge r_2 + r_3$,
$V_{r_1} \otimes V_{r_2} \otimes V_{r_3} \cong
\bigoplus_{i=0}^{r_2+r_3} \alpha_i V_{r_1 + r_2 + r_3 - 2i}(i)$ with
$\alpha_i = \mathrm{cubicMultCase1}(r_2, r_3, i)$. -/
theorem equiv_tprod3_symDetRep_case1 (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k]
    {r₁ r₂ r₃ : ℕ} (h32 : r₃ ≤ r₂) (h21 : r₂ ≤ r₁) (h1 : r₂ + r₃ ≤ r₁)
    (hr : r₁ + r₂ + r₃ < p) :
    Nonempty (Representation.Equiv
      (Representation.tprod ((symDetRep k r₁ 0).comp (resGLHom p k))
        (Representation.tprod ((symDetRep k r₂ 0).comp (resGLHom p k))
          ((symDetRep k r₃ 0).comp (resGLHom p k))))
      (Representation.directSum fun i : Fin (r₂ + r₃ + 1) ↦
        Representation.directSum fun _ : Fin (cubicMultCase1 r₂ r₃ i.1) ↦
          (symDetRep k (r₁ + r₂ + r₃ - 2 * i.1) (i.1 : ℤ)).comp (resGLHom p k))) := by
  obtain ⟨e⟩ := equiv_tprod3_symDetRep p k h32 h21 hr
  refine ⟨e.trans (Representation.directSumCongrEquiv fun i ↦
    directSumReindex _ _ (finCongr (by simp [cubicMult, h1]))
      fun _ ↦ Representation.Equiv.refl _)⟩

/-- **Theorem `\label{T3}` Case (2) (Gupta, Section 4).**
For $0 \le r_3 \le r_2 \le r_1 < r_2 + r_3$ with $r_1 + r_2 + r_3 < p$,
$V_{r_1} \otimes V_{r_2} \otimes V_{r_3} \cong
\bigoplus_{i=0}^{r_2+r_3} \alpha_i V_{r_1 + r_2 + r_3 - 2i}(i)$ with
$\alpha_i = \mathrm{cubicMultCase2}(r_1, r_2, r_3, i)$ (and vanishing for
$i > \lfloor (r_1 + r_2 + r_3)/2 \rfloor$). -/
theorem equiv_tprod3_symDetRep_case2 (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k]
    {r₁ r₂ r₃ : ℕ} (h32 : r₃ ≤ r₂) (h21 : r₂ ≤ r₁) (h1 : r₁ < r₂ + r₃)
    (hr : r₁ + r₂ + r₃ < p) :
    Nonempty (Representation.Equiv
      (Representation.tprod ((symDetRep k r₁ 0).comp (resGLHom p k))
        (Representation.tprod ((symDetRep k r₂ 0).comp (resGLHom p k))
          ((symDetRep k r₃ 0).comp (resGLHom p k))))
      (Representation.directSum fun i : Fin (r₂ + r₃ + 1) ↦
        Representation.directSum fun _ : Fin (cubicMultCase2 r₁ r₂ r₃ i.1) ↦
          (symDetRep k (r₁ + r₂ + r₃ - 2 * i.1) (i.1 : ℤ)).comp (resGLHom p k))) := by
  obtain ⟨e⟩ := equiv_tprod3_symDetRep p k h32 h21 hr
  have hnot : ¬ r₂ + r₃ ≤ r₁ := by omega
  refine ⟨e.trans (Representation.directSumCongrEquiv fun i ↦
    directSumReindex _ _ (finCongr (by simp [cubicMult, hnot]))
      fun _ ↦ Representation.Equiv.refl _)⟩

private theorem resPiSymDetRepFinThree_eq_tprod3 (Fq k : Type) (p : ℕ) [Fact p.Prime]
    [Field Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    [CommRing k] [Algebra (ZMod p) k] [Algebra Fq k] [IsScalarTower (ZMod p) Fq k]
    (r₁ r₂ r₃ : ℕ) (m : ℤ) :
    Nonempty (Representation.Equiv
      ((piSymDetRep Fq k p ![r₁, r₂, r₃] m).comp (resGLHom p Fq))
      (Representation.charTwist ((detPowChar k m).comp (resGLHom p k))
        (Representation.tprod ((symDetRep k r₁ 0).comp (resGLHom p k))
          (Representation.tprod ((symDetRep k r₂ 0).comp (resGLHom p k))
            ((symDetRep k r₃ 0).comp (resGLHom p k)))))) := by
  have hsym :
      Representation.charTwist ((detPowChar k m).comp (resGLHom p k))
        (Representation.tprod ((TauCeti.symPowerRep k 2 r₁).comp (resGLHom p k))
          (Representation.tprod ((TauCeti.symPowerRep k 2 r₂).comp (resGLHom p k))
            ((TauCeti.symPowerRep k 2 r₃).comp (resGLHom p k)))) =
      Representation.charTwist ((detPowChar k m).comp (resGLHom p k))
        (Representation.tprod ((symDetRep k r₁ 0).comp (resGLHom p k))
          (Representation.tprod ((symDetRep k r₂ 0).comp (resGLHom p k))
            ((symDetRep k r₃ 0).comp (resGLHom p k)))) := by
    rw [symDetRep_zero, symDetRep_zero, symDetRep_zero]
  exact ⟨hsym ▸ resPiSymDetRepFinThreeEquiv Fq k p r₁ r₂ r₃ m⟩

/-- **Theorem `\label{T3}` (Gupta, Section 4), restricted $G_q$-representation form.**
For a cubic extension $\mathbb{F}_q / \mathbb{F}_p$ and $0 \le r_3 \le r_2 \le r_1 < p - r_2 - r_3$,
$V_{(r_1, r_2, r_3)}|_{G_p} \cong
\bigoplus_{i=0}^{r_2+r_3} \alpha_i V_{r_1 + r_2 + r_3 - 2i}(i)$. -/
theorem equiv_resPiSymDetRepFinThree (Fq k : Type) (p : ℕ) [Fact p.Prime]
    [Field Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    [Field k] [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k] [Algebra Fq k]
    [IsScalarTower (ZMod p) Fq k] {r₁ r₂ r₃ : ℕ} (h32 : r₃ ≤ r₂) (h21 : r₂ ≤ r₁)
    (hr : r₁ + r₂ + r₃ < p) :
    Nonempty (Representation.Equiv
      ((piSymDetRep Fq k p ![r₁, r₂, r₃] 0).comp (resGLHom p Fq))
      (Representation.directSum fun i : Fin (r₂ + r₃ + 1) ↦
        Representation.directSum fun _ : Fin (cubicMult r₁ r₂ r₃ i.1) ↦
          (symDetRep k (r₁ + r₂ + r₃ - 2 * i.1) (i.1 : ℤ)).comp (resGLHom p k))) := by
  obtain ⟨e0⟩ := resPiSymDetRepFinThree_eq_tprod3 Fq k p r₁ r₂ r₃ 0
  have h1 : Representation.charTwist ((detPowChar k 0).comp (resGLHom p k))
      (Representation.tprod ((symDetRep k r₁ 0).comp (resGLHom p k))
        (Representation.tprod ((symDetRep k r₂ 0).comp (resGLHom p k))
          ((symDetRep k r₃ 0).comp (resGLHom p k)))) =
      Representation.tprod ((symDetRep k r₁ 0).comp (resGLHom p k))
        (Representation.tprod ((symDetRep k r₂ 0).comp (resGLHom p k))
          ((symDetRep k r₃ 0).comp (resGLHom p k))) := by
    rw [detPowChar_zero, MonoidHom.one_comp, Representation.charTwist_one]
  obtain ⟨e⟩ := equiv_tprod3_symDetRep p k h32 h21 hr
  exact ⟨(h1 ▸ e0).trans e⟩

/-- **Remark (Gupta, Section 4, L504–507).**
For any twist $m \in \mathbb{Z}$ and $0 \le r_3 \le r_2 \le r_1 < p - r_2 - r_3$,
$V_{(r_1, r_2, r_3)}(m)|_{G_p} \cong
\bigoplus_{i=0}^{r_2+r_3} \alpha_i V_{r_1 + r_2 + r_3 - 2i}(i + m)$. -/
theorem equiv_resPiSymDetRepFinThree_twist (Fq k : Type) (p : ℕ) [Fact p.Prime]
    [Field Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    [Field k] [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k] [Algebra Fq k]
    [IsScalarTower (ZMod p) Fq k] {r₁ r₂ r₃ : ℕ} (h32 : r₃ ≤ r₂) (h21 : r₂ ≤ r₁)
    (hr : r₁ + r₂ + r₃ < p) (m : ℤ) :
    Nonempty (Representation.Equiv
      ((piSymDetRep Fq k p ![r₁, r₂, r₃] m).comp (resGLHom p Fq))
      (Representation.directSum fun i : Fin (r₂ + r₃ + 1) ↦
        Representation.directSum fun _ : Fin (cubicMult r₁ r₂ r₃ i.1) ↦
          (symDetRep k (r₁ + r₂ + r₃ - 2 * i.1) ((i.1 : ℤ) + m)).comp (resGLHom p k))) := by
  obtain ⟨e0⟩ := resPiSymDetRepFinThree_eq_tprod3 Fq k p r₁ r₂ r₃ m
  obtain ⟨e⟩ := equiv_tprod3_symDetRep p k h32 h21 hr
  exact ⟨e0.trans ((equivCharTwistOfEquiv _ e).trans ((charTwistDirectSumEquiv _ _).trans
    (Representation.directSumCongrEquiv fun i ↦
      (charTwistDirectSumEquiv _ _).trans (Representation.directSumCongrEquiv fun _ ↦
        (charTwistSymDetRepCompCubic k (resGLHom p k) _ m i.1).trans
          (resSymDetRepEquivCubic k (resGLHom p k) rfl (add_comm m (i.1 : ℤ)))))))⟩

private theorem resGLHom_comp_toGL_cubic (p : ℕ) (S : Type*) [CommRing S] [Algebra (ZMod p) S] :
    (resGLHom p S).comp (Matrix.SpecialLinearGroup.toGL (R := ZMod p)) =
      Matrix.SpecialLinearGroup.mapGL S (R := ZMod p) := by
  ext g i j
  simp [resGLHom_apply, Matrix.GeneralLinearGroup.map_apply,
    Matrix.SpecialLinearGroup.mapGL_coe_matrix]

private theorem equiv_resSL_of_resGL_cubic (p : ℕ) (S k : Type) [CommRing S] [Algebra (ZMod p) S]
    [CommRing k] [Algebra (ZMod p) k] {V : Type} [AddCommGroup V] [Module k V]
    (ρ : Representation k (GL (Fin 2) S) V) (r₁ r₂ r₃ : ℕ) (α : Fin (r₂ + r₃ + 1) → ℕ)
    (he : Nonempty (Representation.Equiv (ρ.comp (resGLHom p S))
      (Representation.directSum fun i : Fin (r₂ + r₃ + 1) ↦
        Representation.directSum fun _ : Fin (α i) ↦
          (symDetRep k (r₁ + r₂ + r₃ - 2 * i.1) (i.1 : ℤ)).comp (resGLHom p k)))) :
    Nonempty (Representation.Equiv (ρ.comp (Matrix.SpecialLinearGroup.mapGL S (R := ZMod p)))
      (Representation.directSum fun i : Fin (r₂ + r₃ + 1) ↦
        Representation.directSum fun _ : Fin (α i) ↦
          (symDetRep k (r₁ + r₂ + r₃ - 2 * i.1) 0).comp
            (Matrix.SpecialLinearGroup.mapGL k (R := ZMod p)))) := by
  obtain ⟨e⟩ := he
  let toGL : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) →* GL (Fin 2) (ZMod p) :=
    Matrix.SpecialLinearGroup.toGL (R := ZMod p)
  have hlhs : (ρ.comp (resGLHom p S)).comp toGL =
      ρ.comp (Matrix.SpecialLinearGroup.mapGL S (R := ZMod p)) := by
    rw [MonoidHom.comp_assoc, resGLHom_comp_toGL_cubic]
  have hcomp (i : Fin (r₂ + r₃ + 1)) :
      ((symDetRep k (r₁ + r₂ + r₃ - 2 * i.1) (i.1 : ℤ)).comp (resGLHom p k)).comp toGL =
        (symDetRep k (r₁ + r₂ + r₃ - 2 * i.1) 0).comp
          (Matrix.SpecialLinearGroup.mapGL k (R := ZMod p)) := by
    rw [MonoidHom.comp_assoc, resGLHom_comp_toGL_cubic, symDetRep_zero]
    refine MonoidHom.ext fun h ↦ LinearMap.ext fun v ↦ ?_
    simp only [MonoidHom.comp_apply, Representation.charTwist_apply_apply, detPowChar_apply,
      Matrix.SpecialLinearGroup.det_mapGL, _root_.one_zpow, Units.val_one, one_smul]
  have hrhs :
      (Representation.directSum fun i : Fin (r₂ + r₃ + 1) ↦
          Representation.directSum fun _ : Fin (α i) ↦
            (symDetRep k (r₁ + r₂ + r₃ - 2 * i.1) (i.1 : ℤ)).comp (resGLHom p k)).comp toGL =
        Representation.directSum fun i : Fin (r₂ + r₃ + 1) ↦
          Representation.directSum fun _ : Fin (α i) ↦
            (symDetRep k (r₁ + r₂ + r₃ - 2 * i.1) 0).comp
              (Matrix.SpecialLinearGroup.mapGL k (R := ZMod p)) := by
    refine MonoidHom.ext fun g ↦ LinearMap.ext fun x ↦ DirectSum.ext fun i ↦ ?_
    simp only [MonoidHom.comp_apply, Representation.directSum_apply, DirectSum.lmap_apply]
    refine DirectSum.ext fun j ↦ ?_
    simp only [DirectSum.lmap_apply]
    exact DFunLike.congr_fun (DFunLike.congr_fun (hcomp i) g) ((x i) j)
  exact ⟨hlhs ▸ hrhs ▸ e.res toGL⟩

/-- **Corollary (Gupta, Section 4, L509–530), tensor-product $\mathrm{SL}_2$-form.**
For $0 \le r_3 \le r_2 \le r_1 < p - r_2 - r_3$, restricting
$V_{r_1} \otimes V_{r_2} \otimes V_{r_3}$ to $\mathrm{SL}_2(\mathbb{F}_p)$ yields
$\bigoplus_{i=0}^{r_2+r_3} \alpha_i V_{r_1 + r_2 + r_3 - 2i}$. -/
theorem equiv_resSL_tprod3_symDetRep (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k]
    {r₁ r₂ r₃ : ℕ} (h32 : r₃ ≤ r₂) (h21 : r₂ ≤ r₁) (hr : r₁ + r₂ + r₃ < p) :
    Nonempty (Representation.Equiv
      ((Representation.tprod (symDetRep k r₁ 0)
          (Representation.tprod (symDetRep k r₂ 0) (symDetRep k r₃ 0))).comp
        (Matrix.SpecialLinearGroup.mapGL k (R := ZMod p)))
      (Representation.directSum fun i : Fin (r₂ + r₃ + 1) ↦
        Representation.directSum fun _ : Fin (cubicMult r₁ r₂ r₃ i.1) ↦
          (symDetRep k (r₁ + r₂ + r₃ - 2 * i.1) 0).comp
            (Matrix.SpecialLinearGroup.mapGL k (R := ZMod p)))) := by
  let φ : GL (Fin 2) (ZMod p) →* GL (Fin 2) k := resGLHom p k
  let σ₁ := symDetRep k r₁ 0
  let σ₂ := symDetRep k r₂ 0
  let σ₃ := symDetRep k r₃ 0
  let σ₂₃ := Representation.tprod σ₂ σ₃
  let σ₁₂₃ := Representation.tprod σ₁ σ₂₃
  let etp : Representation.Equiv (σ₁₂₃.comp φ)
      (Representation.tprod (σ₁.comp φ) (Representation.tprod (σ₂.comp φ) (σ₃.comp φ))) :=
    Representation.Equiv.mk (LinearEquiv.refl k _) fun _ ↦ TensorProduct.ext' fun _ _ ↦ rfl
  obtain ⟨e⟩ := equiv_tprod3_symDetRep p k h32 h21 hr
  exact equiv_resSL_of_resGL_cubic p k k σ₁₂₃ r₁ r₂ r₃ (fun i ↦ cubicMult r₁ r₂ r₃ i.1)
    ⟨etp.trans e⟩

/-- **Corollary (Gupta, Section 4, L509–530), $\mathrm{SL}_2(\mathbb{F}_q) \to
\mathrm{SL}_2(\mathbb{F}_p)$ form.**
For a cubic extension $\mathbb{F}_q / \mathbb{F}_p$ and
$0 \le r_3 \le r_2 \le r_1 < p - r_2 - r_3$, restricting $V_{(r_1, r_2, r_3)}$ to
$\mathrm{SL}_2(\mathbb{F}_p)$ yields
$\bigoplus_{i=0}^{r_2+r_3} \alpha_i V_{r_1 + r_2 + r_3 - 2i}$. -/
theorem equiv_resSL_piSymDetRepFinThree (Fq k : Type) (p : ℕ) [Fact p.Prime]
    [Field Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    [Field k] [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k] [Algebra Fq k]
    [IsScalarTower (ZMod p) Fq k] {r₁ r₂ r₃ : ℕ} (h32 : r₃ ≤ r₂) (h21 : r₂ ≤ r₁)
    (hr : r₁ + r₂ + r₃ < p) :
    Nonempty (Representation.Equiv
      ((piSymDetRep Fq k p ![r₁, r₂, r₃] 0).comp
        (Matrix.SpecialLinearGroup.mapGL Fq (R := ZMod p)))
      (Representation.directSum fun i : Fin (r₂ + r₃ + 1) ↦
        Representation.directSum fun _ : Fin (cubicMult r₁ r₂ r₃ i.1) ↦
          (symDetRep k (r₁ + r₂ + r₃ - 2 * i.1) 0).comp
            (Matrix.SpecialLinearGroup.mapGL k (R := ZMod p)))) :=
  equiv_resSL_of_resGL_cubic p Fq k (piSymDetRep Fq k p ![r₁, r₂, r₃] 0) r₁ r₂ r₃
    (fun i ↦ cubicMult r₁ r₂ r₃ i.1) (equiv_resPiSymDetRepFinThree Fq k p h32 h21 hr)

end TheoremT3

end Papers.arxiv_2405_20007

end
