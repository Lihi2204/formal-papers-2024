module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wee Liang Gan, Khoa Ta, "Bounding
   regularity of $FI^m$-modules", arXiv:2407.20428, https://arxiv.org/abs/2407.20428. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_20428.CategoryModules
public import Papers.arxiv_2407_20428.FIMModules
public import Papers.arxiv_2407_20428.ProductModules
public import Papers.arxiv_2407_20428.ProductSpectral
public import Papers.arxiv_2407_20428.RhoBounds
public import Papers.arxiv_2407_20428.ShiftHomology

import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Papers.arxiv_2407_20428.AcyclicResolutions
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Proof of the Main Regularity Bound for $\mathrm{FI}^m$-Modules

This module formalizes Section 4 and Section 1.4 of Gan and Ta (`gt-v2_4.tex`):

* **Proposition 4.1** (`homDeg_le_of_restrict_fimReg`): bounding `t_i(V)` from uniform regularity
  bounds on restrictions `V_{(-, n_2, ..., n_m)}` and `V_{(n_1, -)}`.
* **Claim 4.2.1 & Proposition 4.2** (`claim_prop2_1`, `fimReg_le_of_restrictRight_fimReg`):
  bounding `reg(V)` when `V_{(x, -)} = 0` for `x > α` and `x + reg(V_{(x, -)}) ≤ γ` for `x ≤ α`.
* **Theorem 1.4** (`fimReg_le_rho`): for every `m ≥ 1` and `d, r ≥ -1`, if an `FI^m`-module `V`
  is generated in degree `≤ d` and related in degree `≤ r`, then `reg(V) ≤ ρ_m(d, r)`.
* **Corollary 1.5** (`fimReg_le_rho_homDeg`, `fimReg_le_rho_homDeg_lt_top`): for every `m ≥ 1`
  and `FI^m`-module `V` with `t_0(V) < ∞` and `t_1(V) < ∞`, `reg(V) ≤ ρ_m(t_0(V), t_1(V))`.
* **Intended-domain witness** (`exists_nondegenerate_witness_fim2`): concrete non-zero, non-free
  `FI^2`-module over `ℤ` jointly satisfying the hypotheses of Theorem 1.4 and Corollary 1.5.

## Formalization Notes

None.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace Papers.arxiv_2407_20428

section AdditiveHelpers

universe u v

private theorem cHomology_additive {k : Type u} [CommRing k] {C : Type v} [SmallCategory C]
    (n : ℕ) : (cHomology (k := k) (C := C) n).Additive where
  map_add {X Y} f g := by
    let F := cHomologyZero (k := k) (C := C)
    let P := ProjectiveResolution.of X
    let Q := ProjectiveResolution.of Y
    let φ : P.complex ⟶ Q.complex := ProjectiveResolution.lift f P Q
    let ψ : P.complex ⟶ Q.complex := ProjectiveResolution.lift g P Q
    have hφ : φ ≫ Q.π = P.π ≫ (ChainComplex.single₀ (CMod k C)).map f :=
      ProjectiveResolution.lift_commutes f P Q
    have hψ : ψ ≫ Q.π = P.π ≫ (ChainComplex.single₀ (CMod k C)).map g :=
      ProjectiveResolution.lift_commutes g P Q
    have hsum : (φ + ψ) ≫ Q.π = P.π ≫ (ChainComplex.single₀ (CMod k C)).map (f + g) := by
      rw [Preadditive.add_comp, hφ, hψ, ← Preadditive.comp_add, Functor.map_add]
    change (F.leftDerived n).map (f + g) = (F.leftDerived n).map f + (F.leftDerived n).map g
    rw [F.leftDerived_map_eq n (f + g) (φ + ψ) hsum,
      F.leftDerived_map_eq n f φ hφ, F.leftDerived_map_eq n g ψ hψ]
    simp only [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

private def cHomology_mapBiproductIso {k : Type u} [CommRing k] {m : ℕ} (n : ℕ)
    {ι : Type*} [Fintype ι] (X : ι → CMod k (FIM m)) [HasBiproduct X]
    [HasBiproduct fun i ↦ (cHomology (k := k) (C := FIM m) n).obj (X i)] :
    (cHomology (k := k) (C := FIM m) n).obj (⨁ X) ≅
      ⨁ fun i ↦ (cHomology (k := k) (C := FIM m) n).obj (X i) :=
  let F := cHomology (k := k) (C := FIM m) n
  have : F.Additive := cHomology_additive n
  { hom := biproduct.lift fun i ↦ F.map (biproduct.π X i)
    inv := biproduct.desc fun i ↦ F.map (biproduct.ι X i)
    hom_inv_id := by
      classical
      rw [biproduct.lift_desc]
      simp only [← F.map_comp, ← F.map_sum, biproduct.total, F.map_id]; rfl
    inv_hom_id := by
      classical
      refine biproduct.hom_ext _ _ fun i ↦ biproduct.hom_ext' _ _ fun j ↦ ?_
      simp only [Category.assoc, biproduct.lift_π, biproduct.ι_desc_assoc, Category.id_comp,
        ← F.map_comp, biproduct.ι_π]
      split_ifs with h
      · subst h; simp only [eqToHom_refl, F.map_id]; rfl
      · simp only [F.map_zero] }

end AdditiveHelpers

section Propositions

universe u

variable {k : Type u} [CommRing k]

private theorem homDeg_eq {m : ℕ} (V : CMod k (FIM m)) (i : ℕ) :
    homDeg V i = fimDeg ((cHomology (k := k) (C := FIM m) i).obj V) := rfl

private theorem fimWeight_eq_sum {m : ℕ} (n : FIM m) :
    fimWeight n = ∑ i : Fin m, n.val i := rfl

private theorem fimWeight_eq_head_add_tail {m : ℕ} (n : FIM (m + 1)) :
    fimWeight n = n.val 0 + fimWeight (⟨fun j : Fin m ↦ n.val j.succ⟩ : FIM m) := by
  rw [fimWeight_eq_sum, fimWeight_eq_sum]
  exact Fin.sum_univ_succ n.val

private theorem isZero_verHomology_of_restrictRight_fimReg {m : ℕ} {β : ℤ} (hβ : -1 ≤ β)
    (V : CMod k (FIM (m + 1)))
    (hright : ∀ x : ℕ, fimReg ((fimRestrictRight x).obj V) ≤ (β : WithTop ℤ))
    (q : ℕ) (x : ℕ) (y : FIM m) (hy : (q : ℤ) + β < (fimWeight y : ℤ)) :
    IsZero (((verHomology (k := k) (A := FI) (B := FIM m) q).obj (fimToProd.obj V)).obj
      (⟨x⟩, y)) := by
  have hdeg : homDeg ((fimRestrictRight x).obj V) q ≤ (((q : ℤ) + β : ℤ) : WithTop ℤ) :=
    (fimReg_le_coe_iff ((fimRestrictRight x).obj V) hβ).1 (hright x) q
  rw [homDeg_eq, fimDeg_le_coe_iff _ (by omega)] at hdeg
  exact (hdeg y hy).of_iso ((fimRestrictRight_verHomology_iso x q V).app y)

private theorem isZero_horHomology_of_restrictLeft_fimReg {m : ℕ} {α : ℤ} (hα : -1 ≤ α)
    (V : CMod k (FIM (m + 1)))
    (hleft : ∀ y : FIM m, fimReg ((fimRestrictLeft y).obj V) ≤ (α : WithTop ℤ))
    (q : ℕ) (x : ℕ) (y : FIM m) (hx : (q : ℤ) + α < (x : ℤ)) :
    IsZero (((horHomology (k := k) (A := FI) (B := FIM m) q).obj (fimToProd.obj V)).obj
      (⟨x⟩, y)) := by
  have hdeg : homDeg ((fimRestrictLeft y).obj V) q ≤ (((q : ℤ) + α : ℤ) : WithTop ℤ) :=
    (fimReg_le_coe_iff ((fimRestrictLeft y).obj V) hα).1 (hleft y) q
  rw [homDeg_eq, fimDeg_le_coe_iff _ (by omega)] at hdeg
  let a : FIM 1 := ⟨fun _ ↦ x⟩
  have hwa : (fimWeight a : ℤ) = (x : ℤ) := by simp [fimWeight_eq_sum, a]
  exact (hdeg a (by omega)).of_iso ((fimRestrictLeft_horHomology_iso y q V).app a)

/-- For any `m : ℕ`, `α, β ≥ -1`, and `FI^{m+1}`-module `V` whose restrictions `V_{(-, y)}` have
regularity `≤ α` and `V_{(x, -)}` have regularity `≤ β`, we have `t_i(V) ≤ max(-1, 2i + α + β)`
for all `i : ℕ`. -/
theorem homDeg_le_of_restrict_fimReg {m : ℕ} {α β : ℤ} (hα : -1 ≤ α) (hβ : -1 ≤ β)
    (V : CMod k (FIM (m + 1)))
    (hleft : ∀ y : FIM m, fimReg ((fimRestrictLeft y).obj V) ≤ (α : WithTop ℤ))
    (hright : ∀ x : ℕ, fimReg ((fimRestrictRight x).obj V) ≤ (β : WithTop ℤ))
    (i : ℕ) :
    homDeg V i ≤ ((max (-1 : ℤ) (2 * (i : ℤ) + α + β) : ℤ) : WithTop ℤ) := by
  rw [homDeg_eq, fimDeg_le_coe_iff _ (le_max_left _ _)]
  intro n hn
  let x₀ : ℕ := n.val 0
  let y₀ : FIM m := ⟨fun j : Fin m ↦ n.val j.succ⟩
  have hwt : fimWeight n = x₀ + fimWeight y₀ := fimWeight_eq_head_add_tail n
  have hsum : 2 * (i : ℤ) + α + β < (x₀ : ℤ) + (fimWeight y₀ : ℤ) := by
    have : 2 * (i : ℤ) + α + β < (fimWeight n : ℤ) := lt_of_le_of_lt (le_max_right _ _) hn
    omega
  by_cases hy : (i : ℤ) + β < (fimWeight y₀ : ℤ)
  · refine isZero_cHomology_fim_of_forall_horHomology_verHomology V i n fun p q hpq ↦ ?_
    have : (cHomology (k := k) (C := FI) p).Additive := cHomology_additive p
    have hq : (q : ℤ) + β < (fimWeight y₀ : ℤ) := by omega
    have hVver : IsZero ((restrictLeft (k := k) (A := FI) (B := FIM m) y₀).obj
        ((verHomology (k := k) (A := FI) (B := FIM m) q).obj (fimToProd.obj V))) :=
      isZero_cMod_of_forall fun ⟨x⟩ ↦
        isZero_verHomology_of_restrictRight_fimReg hβ V hright q x y₀ hq
    have hHor : IsZero ((restrictLeft (k := k) (A := FI) (B := FIM m) y₀).obj
        ((horHomology (k := k) (A := FI) (B := FIM m) p).obj
          ((verHomology (k := k) (A := FI) (B := FIM m) q).obj (fimToProd.obj V)))) :=
      ((cHomology (k := k) (C := FI) p).map_isZero hVver).of_iso
        ((restrictLeftHorHomologyIso (k := k) (A := FI) (B := FIM m) y₀ p).app
          ((verHomology (k := k) (A := FI) (B := FIM m) q).obj (fimToProd.obj V)))
    exact Functor.map_isZero ((evaluation FI (ModuleCat.{u} k)).obj ⟨x₀⟩) hHor
  · have hx : (i : ℤ) + α < (x₀ : ℤ) := by omega
    refine isZero_cHomology_fim_of_forall_verHomology_horHomology V i n fun p q hpq ↦ ?_
    have : (cHomology (k := k) (C := FIM m) p).Additive := cHomology_additive p
    have hq : (q : ℤ) + α < (x₀ : ℤ) := by omega
    have hVhor : IsZero ((restrictRight (k := k) (A := FI) (B := FIM m) ⟨x₀⟩).obj
        ((horHomology (k := k) (A := FI) (B := FIM m) q).obj (fimToProd.obj V))) :=
      isZero_cMod_of_forall fun y ↦ isZero_horHomology_of_restrictLeft_fimReg hα V hleft q x₀ y hq
    have hVer : IsZero ((restrictRight (k := k) (A := FI) (B := FIM m) ⟨x₀⟩).obj
        ((verHomology (k := k) (A := FI) (B := FIM m) p).obj
          ((horHomology (k := k) (A := FI) (B := FIM m) q).obj (fimToProd.obj V)))) :=
      ((cHomology (k := k) (C := FIM m) p).map_isZero hVhor).of_iso
        ((restrictRightVerHomologyIso (k := k) (A := FI) (B := FIM m) ⟨x₀⟩ p).app
          ((horHomology (k := k) (A := FI) (B := FIM m) q).obj (fimToProd.obj V)))
    exact Functor.map_isZero ((evaluation (FIM m) (ModuleCat.{u} k)).obj y₀) hVer

/-- If an `FI^{m+1}`-module `V` satisfies `x + reg(V_{(x, -)}) ≤ γ` for `x ≤ α` and
`V_{(x, -)} = 0` for `x > α`, and `n = (n_1, ..., n_{m+1})` satisfies `|n| > p + q + γ`, then
`\deg((H^\ver_q(V))_{(-, n_2, ..., n_{m+1})}) < \max(0, n_1 - p)`. -/
theorem claim_prop2_1 {m : ℕ} {α γ : ℤ}
    (V : CMod k (FIM (m + 1)))
    (hle : ∀ x : ℕ, (x : ℤ) ≤ α →
      ((x : ℤ) : WithTop ℤ) + fimReg ((fimRestrictRight x).obj V) ≤ (γ : WithTop ℤ))
    (hgt : ∀ x : ℕ, α < (x : ℤ) → IsZero ((fimRestrictRight x).obj V))
    (p q : ℕ) (n : FIM (m + 1)) (hn : (p : ℤ) + (q : ℤ) + γ < (fimWeight n : ℤ)) :
    fimDeg (((Functor.whiskeringLeft (FIM 1) FI (ModuleCat.{u} k)).obj fimOneEquivFI.functor).obj
        ((restrictLeft (k := k) (A := FI) (B := FIM m) ⟨fun j : Fin m ↦ n.val j.succ⟩).obj
          ((verHomology (k := k) (A := FI) (B := FIM m) q).obj (fimToProd.obj V)))) <
      ((max (0 : ℤ) ((n.val 0 : ℤ) - (p : ℤ)) : ℤ) : WithTop ℤ) := by
  let y₀ : FIM m := ⟨fun j : Fin m ↦ n.val j.succ⟩
  let W : CMod k (FIM 1) :=
    ((Functor.whiskeringLeft (FIM 1) FI (ModuleCat.{u} k)).obj fimOneEquivFI.functor).obj
      ((restrictLeft (k := k) (A := FI) (B := FIM m) y₀).obj
        ((verHomology (k := k) (A := FI) (B := FIM m) q).obj (fimToProd.obj V)))
  have hwt : fimWeight n = n.val 0 + fimWeight y₀ := fimWeight_eq_head_add_tail n
  suffices hleW : fimDeg W ≤ ((max (-1 : ℤ) ((n.val 0 : ℤ) - (p : ℤ) - 1) : ℤ) : WithTop ℤ) from
    lt_of_le_of_lt hleW (WithTop.coe_lt_coe.2 (by omega))
  rw [fimDeg_le_coe_iff W (le_max_left _ _)]
  intro a ha
  let x : ℕ := a.val 0
  have hwa : fimWeight a = x := by simp [fimWeight_eq_sum, x]
  have hx_ge : (n.val 0 : ℤ) - (p : ℤ) ≤ (x : ℤ) := by
    have : (n.val 0 : ℤ) - (p : ℤ) - 1 < (fimWeight a : ℤ) := lt_of_le_of_lt (le_max_right _ _) ha
    omega
  have hiso : W.obj a ≅
      ((cHomology (k := k) (C := FIM m) q).obj ((fimRestrictRight x).obj V)).obj y₀ :=
    (fimRestrictRight_verHomology_iso x q V).app y₀
  refine IsZero.of_iso ?_ hiso
  by_cases hxa : (x : ℤ) ≤ α
  · have hreg_sum := hle x hxa
    have hreg_ge : ((-1 : ℤ) : WithTop ℤ) ≤ fimReg ((fimRestrictRight x).obj V) :=
      neg_one_le_fimReg _
    have hγx : -1 ≤ γ - (x : ℤ) := by
      have h1 : (((x : ℤ) + (-1 : ℤ) : ℤ) : WithTop ℤ) ≤ (γ : WithTop ℤ) := by
        rw [WithTop.coe_add]
        exact le_trans (add_le_add le_rfl hreg_ge) hreg_sum
      have := WithTop.coe_le_coe.1 h1
      omega
    have hreg_le : fimReg ((fimRestrictRight x).obj V) ≤ ((γ - (x : ℤ) : ℤ) : WithTop ℤ) := by
      cases hr : fimReg ((fimRestrictRight x).obj V) with
      | top =>
        rw [hr, WithTop.add_top] at hreg_sum
        exact absurd hreg_sum (not_le_of_gt (WithTop.coe_lt_top γ))
      | coe c =>
        rw [hr, ← WithTop.coe_add] at hreg_sum
        have hc := WithTop.coe_le_coe.1 hreg_sum
        exact WithTop.coe_le_coe.2 (by omega)
    have hq_le : homDeg ((fimRestrictRight x).obj V) q ≤
        ((((q : ℤ) + (γ - (x : ℤ)) : ℤ) : WithTop ℤ)) :=
      (fimReg_le_coe_iff _ hγx).1 hreg_le q
    rw [homDeg_eq, fimDeg_le_coe_iff _ (by omega)] at hq_le
    exact hq_le y₀ (by omega)
  · have : (cHomology (k := k) (C := FIM m) q).Additive := cHomology_additive q
    have hzero : IsZero ((fimRestrictRight x).obj V) := hgt x (by omega)
    exact Functor.map_isZero ((evaluation (FIM m) (ModuleCat.{u} k)).obj y₀)
      ((cHomology (k := k) (C := FIM m) q).map_isZero hzero)

/-- For any `m : ℕ`, `α : ℤ`, `γ ≥ -1`, and `FI^{m+1}`-module `V` such that
`x + reg(V_{(x, -)}) ≤ γ` for all `x ≤ α` and `V_{(x, -)} = 0` for all `x > α`, we have
`reg(V) ≤ γ`. -/
theorem fimReg_le_of_restrictRight_fimReg {m : ℕ} {α γ : ℤ} (hγ : -1 ≤ γ)
    (V : CMod k (FIM (m + 1)))
    (hle : ∀ x : ℕ, (x : ℤ) ≤ α →
      ((x : ℤ) : WithTop ℤ) + fimReg ((fimRestrictRight x).obj V) ≤ (γ : WithTop ℤ))
    (hgt : ∀ x : ℕ, α < (x : ℤ) → IsZero ((fimRestrictRight x).obj V)) :
    fimReg V ≤ (γ : WithTop ℤ) := by
  rw [fimReg_le_coe_iff V hγ]
  intro i
  rw [homDeg_eq, fimDeg_le_coe_iff _ (by omega)]
  intro n hn
  let y₀ : FIM m := ⟨fun j : Fin m ↦ n.val j.succ⟩
  refine isZero_cHomology_fim_of_forall_horHomology_verHomology V i n fun p q hpq ↦ ?_
  have : (cHomology (k := k) (C := FIM 1) p).Additive := cHomology_additive p
  have hnpq : (p : ℤ) + (q : ℤ) + γ < (fimWeight n : ℤ) := by omega
  let W₁ := (Functor.whiskeringLeft (FIM 1) FI (ModuleCat.{u} k)).obj fimOneEquivFI.functor
  let Vq := (verHomology (k := k) (A := FI) (B := FIM m) q).obj (fimToProd.obj V)
  let W : CMod k (FIM 1) := W₁.obj ((restrictLeft (k := k) (A := FI) (B := FIM m) y₀).obj Vq)
  have hclaim : fimDeg W < ((max (0 : ℤ) ((n.val 0 : ℤ) - (p : ℤ)) : ℤ) : WithTop ℤ) :=
    claim_prop2_1 V hle hgt p q n hnpq
  let a₀ : FIM 1 := ⟨fun _ ↦ n.val 0⟩
  have hiso : ((horHomology (k := k) (A := FI) (B := FIM m) p).obj Vq).obj (⟨n.val 0⟩, y₀) ≅
      ((cHomology (k := k) (C := FIM 1) p).obj W).obj a₀ :=
    (W₁.mapIso ((restrictLeftHorHomologyIso (k := k) (A := FI) (B := FIM m) y₀ p).app Vq) ≪≫
      (whiskeringLeft_cHomology_iso (k := k) fimOneEquivFI p).app
        ((restrictLeft (k := k) (A := FI) (B := FIM m) y₀).obj Vq)).app a₀
  refine IsZero.of_iso ?_ hiso
  by_cases hnp : n.val 0 ≤ p
  · have hdegW : fimDeg W < ((0 : ℤ) : WithTop ℤ) := by
      simpa [max_eq_left (show (n.val 0 : ℤ) - (p : ℤ) ≤ 0 by omega)] using hclaim
    have hWle : fimDeg W ≤ ((-1 : ℤ) : WithTop ℤ) := by
      cases hd : fimDeg W with
      | top => rw [hd] at hdegW; exact absurd hdegW (not_lt_of_ge le_top)
      | coe c =>
        rw [hd] at hdegW
        exact WithTop.coe_le_coe.2 (by have := WithTop.coe_lt_coe.1 hdegW; omega)
    have hWzero : IsZero W := (fimDeg_eq_neg_one_iff W).1 (le_antisymm hWle (neg_one_le_fimDeg W))
    exact Functor.map_isZero ((evaluation (FIM 1) (ModuleCat.{u} k)).obj a₀)
      ((cHomology (k := k) (C := FIM 1) p).map_isZero hWzero)
  · have hregW : fimReg W ≤ fimDeg W :=
      fimReg_le_fimDeg_of_lt_top W (lt_of_lt_of_le hclaim le_top)
    have hdeg_le : fimDeg W ≤ ((((n.val 0 : ℤ) - (p : ℤ) - 1 : ℤ) : WithTop ℤ)) := by
      cases hd : fimDeg W with
      | top => rw [hd] at hclaim; exact absurd hclaim (not_lt_of_ge le_top)
      | coe c =>
        rw [hd] at hclaim
        have hc := WithTop.coe_lt_coe.1 hclaim
        exact WithTop.coe_le_coe.2 (by omega)
    have hreg_le : fimReg W ≤ ((((n.val 0 : ℤ) - (p : ℤ) - 1 : ℤ) : WithTop ℤ)) :=
      le_trans hregW hdeg_le
    have hp_le : homDeg W p ≤ ((((p : ℤ) + ((n.val 0 : ℤ) - (p : ℤ) - 1) : ℤ) : WithTop ℤ)) :=
      (fimReg_le_coe_iff W (by omega)).1 hreg_le p
    rw [homDeg_eq, fimDeg_le_coe_iff _ (by omega)] at hp_le
    have hwa : fimWeight a₀ = n.val 0 := by simp [fimWeight_eq_sum, a₀]
    exact hp_le a₀ (by omega)

end Propositions

section MainTheorem

universe u

variable {k : Type u} [CommRing k]

private theorem fimDeg_totalShift_le_self {m : ℕ} (W : CMod k (FIM m)) :
    fimDeg (totalShift.obj W) ≤ fimDeg W := by
  cases hW : fimDeg W with
  | top => exact le_top
  | coe d =>
    have hd : -1 ≤ d := WithTop.coe_le_coe.1 (hW ▸ neg_one_le_fimDeg W)
    refine fimDeg_biproduct_le _ (WithTop.coe_le_coe.2 hd) fun i ↦ ?_
    rw [fimDeg_le_coe_iff _ hd]
    intro n hn
    have hWle : fimDeg W ≤ (d : WithTop ℤ) := le_of_eq hW
    rw [fimDeg_le_coe_iff W hd] at hWle
    rw [shiftFunctor_obj_obj]
    exact hWle (fimAddBasis i n) (by rw [fimWeight_fimAddBasis]; omega)

private theorem homDeg_kerShift_le_totalKer {m : ℕ} (s : Fin m) (V : CMod k (FIM m)) (i : ℕ) :
    homDeg ((kerShift (k := k) s).obj V) i ≤ homDeg (totalKer.obj V) i := by
  let F := cHomology (k := k) (C := FIM m) i
  have hmono : Mono (F.map (biproduct.ι (fun j : Fin m ↦ (kerShift (k := k) j).obj V) s)) :=
    (SplitMono.mk (F.map (biproduct.π (fun j : Fin m ↦ (kerShift (k := k) j).obj V) s)) (by
      rw [← F.map_comp, biproduct.ι_π_self, F.map_id])).mono
  exact @fimDeg_le_of_mono _ _ _ _ _
    (F.map (biproduct.ι (fun j : Fin m ↦ (kerShift (k := k) j).obj V) s)) hmono

private theorem fimReg_totalKer_le {m : ℕ} (V : CMod k (FIM m)) {c : ℤ} (hc : -1 ≤ c)
    (h : ∀ s : Fin m, fimReg ((kerShift (k := k) s).obj V) ≤ (c : WithTop ℤ)) :
    fimReg (totalKer.obj V) ≤ (c : WithTop ℤ) := by
  rw [fimReg_le_coe_iff _ hc]
  intro i
  have e : (cHomology (k := k) (C := FIM m) i).obj (totalKer.obj V) ≅
      ⨁ fun s : Fin m ↦ (cHomology (k := k) (C := FIM m) i).obj ((kerShift (k := k) s).obj V) :=
    cHomology_mapBiproductIso i (fun s : Fin m ↦ (kerShift (k := k) s).obj V)
  rw [homDeg_eq, fimDeg_of_iso e]
  refine fimDeg_biproduct_le _ (WithTop.coe_le_coe.2 (by omega)) fun s ↦ ?_
  exact (fimReg_le_coe_iff _ hc).1 (h s) i

private theorem fimReg_le_rho_aux :
    ∀ (m' : ℕ) (n : ℕ) {r : ℤ}, -1 ≤ r →
      ∀ (V : CMod k (FIM (m' + 1))),
        IsPresentedInDegLE V ((n : ℤ) - 1) r →
        fimReg V ≤ (rho ((m' + 1 : ℕ) : ℤ) ((n : ℤ) - 1) r : WithTop ℤ)
  | 0, n, r, hr, V, hV => by
    simpa using fimReg_le_rho_one (by omega) hr hV
  | m' + 1, 0, r, _hr, V, hV => by
    have hZ : IsZero V := (homDeg_zero_le_neg_one_iff V).1 (by simpa using hV.homDeg_zero_le)
    have hreg : fimReg V ≤ ((-1 : ℤ) : WithTop ℤ) := by
      rw [fimReg_le_coe_iff V le_rfl]
      intro i
      have : (cHomology (k := k) (C := FIM (m' + 2)) i).Additive := cHomology_additive i
      rw [homDeg_eq, (fimDeg_eq_neg_one_iff _).2
        ((cHomology (k := k) (C := FIM (m' + 2)) i).map_isZero hZ)]
      exact WithTop.coe_le_coe.2 (by omega)
    have hrho : rho ((m' + 1 + 1 : ℕ) : ℤ) (-1) r = -1 := rho_neg_one (by omega) r
    have hzero : ((0 : ℕ) : ℤ) - 1 = (-1 : ℤ) := by omega
    rw [hzero, hrho]
    exact hreg
  | m' + 1, n + 1, r, hr, V, hV => by
    let M : ℤ := ((m' + 2 : ℕ) : ℤ)
    let d : ℤ := (n : ℤ)
    have hM : 2 ≤ M := by dsimp [M]; omega
    have hd : 0 ≤ d := by dsimp [d]; omega
    have hd_eq : (((n + 1 : ℕ) : ℤ) - 1) = d := by dsimp [d]; omega
    rw [hd_eq] at hV ⊢
    -- Step 1 & Step 2 & Step 3 combined cleanly via a general `W` bound for `K_1 W`
    have hD_pres : IsPresentedInDegLE (totalCoker.obj V) ((n : ℤ) - 1) r :=
      isPresentedInDegLE_totalCoker hd hr hV
    have hD_reg : fimReg (totalCoker.obj V) ≤ (rho M (d - 1) r : WithTop ℤ) :=
      fimReg_le_rho_aux (m' + 1) n hr (totalCoker.obj V) hD_pres
    have hrho_prev_ge : -1 ≤ rho M (d - 1) r := neg_one_le_rho (by omega) (by omega)
    have hK1_bound : ∀ W : CMod k (FIM (m' + 2)),
        IsPresentedInDegLE W d r →
        fimReg ((kerShift (k := k) (0 : Fin (m' + 2))).obj W) ≤
          (rho (M - 1) (rhoPrime M d r) (rhoDoublePrime M d r) : WithTop ℤ) := by
      intro W hW
      -- Step 1 for `W`: bound `t_2(W)` via Proposition 4.1
      have hWl : ∀ y : FIM (m' + 1),
          fimReg ((fimRestrictLeft y).obj W) ≤ (rho 1 d r : WithTop ℤ) := fun y ↦
        fimReg_le_rho_one (by omega) hr (isPresentedInDegLE_fimRestrictLeft y hW)
      have hWr : ∀ x : ℕ,
          fimReg ((fimRestrictRight x).obj W) ≤ (rho ((m' + 1 : ℕ) : ℤ) d r : WithTop ℤ) :=
        fun x ↦ by
          have hW' : IsPresentedInDegLE ((fimRestrictRight x).obj W) (((n + 1 : ℕ) : ℤ) - 1) r := by
            simpa [hd_eq] using isPresentedInDegLE_fimRestrictRight x hW
          simpa [hd_eq] using fimReg_le_rho_aux m' (n + 1) hr ((fimRestrictRight x).obj W) hW'
      have hWt2 : homDeg W 2 ≤ ((4 + rho 1 d r + rho (M - 1) d r : ℤ) : WithTop ℤ) := by
        have hprop1 := homDeg_le_of_restrict_fimReg
          (neg_one_le_rho (by omega) (by omega))
          (neg_one_le_rho (by omega) (by omega)) W hWl hWr 2
        have hM1 : ((m' + 1 : ℕ) : ℤ) = M - 1 := by dsimp [M]; omega
        have hge : -1 ≤ 4 + rho 1 d r + rho (M - 1) d r := by
          have h1 := neg_one_le_rho (m := 1) (d := d) (r := r) (by omega) (by omega)
          have h2 := neg_one_le_rho (m := M - 1) (d := d) (r := r) (by omega) (by omega)
          omega
        refine le_trans hprop1 (WithTop.coe_le_coe.2 ?_)
        rw [hM1]; omega
      -- Step 2 for `W`: bound `t_0(K_1 W)` and `t_1(K_1 W)`
      have hWD_reg : fimReg (totalCoker.obj W) ≤ (rho M (d - 1) r : WithTop ℤ) :=
        fimReg_le_rho_aux (m' + 1) n hr (totalCoker.obj W) (isPresentedInDegLE_totalCoker hd hr hW)
      have hWt0K : homDeg ((kerShift (k := k) (0 : Fin (m' + 2))).obj W) 0 ≤
          (rhoPrime M d r : WithTop ℤ) := by
        refine le_trans (homDeg_kerShift_le_totalKer (0 : Fin (m' + 2)) W 0) ?_
        rw [rhoPrime_def]
        refine le_trans (homDeg_totalKer_le W 0) (max_le ?_ ?_)
        · exact le_trans ((fimReg_le_coe_iff _ hrho_prev_ge).1 hWD_reg 2)
            (WithTop.coe_le_coe.2 (le_max_left _ _))
        · exact le_trans (fimDeg_totalShift_le_self _)
            (le_trans hW.homDeg_one_le (WithTop.coe_le_coe.2 (le_max_right _ _)))
      have hWt1K : homDeg ((kerShift (k := k) (0 : Fin (m' + 2))).obj W) 1 ≤
          (rhoDoublePrime M d r : WithTop ℤ) := by
        refine le_trans (homDeg_kerShift_le_totalKer (0 : Fin (m' + 2)) W 1) ?_
        rw [rhoDoublePrime_def]
        refine le_trans (homDeg_totalKer_le W 1) (max_le ?_ ?_)
        · exact le_trans ((fimReg_le_coe_iff _ hrho_prev_ge).1 hWD_reg 3)
            (WithTop.coe_le_coe.2 (le_max_left _ _))
        · exact le_trans (fimDeg_totalShift_le_self _)
            (le_trans hWt2 (WithTop.coe_le_coe.2 (le_max_right _ _)))
      -- Step 3 for `W`: apply Lemma 3.1, Lemma 4.5, Lemma 4.3, and Proposition 4.2
      have hα_ge : -1 ≤ rhoPrime M d r := neg_one_le_rhoPrime hM hd
      have hγ_ge : -1 ≤ rho (M - 1) (rhoPrime M d r) (rhoDoublePrime M d r) :=
        neg_one_le_rho (by omega) hα_ge
      have hlt_pp : rhoPrime M d r < rhoDoublePrime M d r := rhoPrime_lt_rhoDoublePrime hM hd
      have hM1 : ((m' + 1 : ℕ) : ℤ) = M - 1 := by dsimp [M]; omega
      refine fimReg_le_of_restrictRight_fimReg (α := rhoPrime M d r) hγ_ge
        ((kerShift (k := k) (0 : Fin (m' + 2))).obj W) ?_ ?_
      · intro x hx
        have h0x : homDeg ((fimRestrictRight x).obj
            ((kerShift (k := k) (0 : Fin (m' + 2))).obj W)) 0 ≤
            ((rhoPrime M d r - (x : ℤ) : ℤ) : WithTop ℤ) := by
          refine le_trans (homDeg_zero_fimRestrictRight_kerShift_le x W) (max_le ?_ ?_)
          · exact WithTop.coe_le_coe.2 (by omega)
          · refine le_trans (add_le_add hWt0K le_rfl) ?_
            rw [← WithTop.coe_add]
            exact WithTop.coe_le_coe.2 (by omega)
        have h1x : homDeg ((fimRestrictRight x).obj
            ((kerShift (k := k) (0 : Fin (m' + 2))).obj W)) 1 ≤
            (rhoDoublePrime M d r : WithTop ℤ) := by
          refine le_trans (homDeg_one_fimRestrictRight_kerShift_le x W) (max_le ?_ ?_)
          · exact WithTop.coe_le_coe.2 (by omega)
          · refine le_trans (add_le_add hWt1K le_rfl) ?_
            rw [← WithTop.coe_add]
            exact WithTop.coe_le_coe.2 (by omega)
        have hpres_x : IsPresentedInDegLE
            ((fimRestrictRight x).obj ((kerShift (k := k) (0 : Fin (m' + 2))).obj W))
            (rhoPrime M d r - (x : ℤ)) (rhoDoublePrime M d r) :=
          isPresentedInDegLE_of_homDeg _ h0x h1x (by omega)
        let cNat : ℕ := (rhoPrime M d r - (x : ℤ) + 1).toNat
        have hcNat : ((cNat : ℤ) - 1) = rhoPrime M d r - (x : ℤ) := by
          dsimp [cNat]; omega
        have hreg_x : fimReg ((fimRestrictRight x).obj
            ((kerShift (k := k) (0 : Fin (m' + 2))).obj W)) ≤
            (rho (M - 1) (rhoPrime M d r - (x : ℤ)) (rhoDoublePrime M d r) : WithTop ℤ) := by
          rw [← hM1, ← hcNat]
          exact fimReg_le_rho_aux m' cNat (by omega) _ (hcNat.symm ▸ hpres_x)
        have hinc : (x : ℤ) + rho (M - 1) (rhoPrime M d r - (x : ℤ)) (rhoDoublePrime M d r) ≤
            rho (M - 1) (rhoPrime M d r) (rhoDoublePrime M d r) :=
          add_rho_sub_le_rho (by omega) (by omega)
        refine le_trans (add_le_add le_rfl hreg_x) ?_
        rw [← WithTop.coe_add]
        exact WithTop.coe_le_coe.2 hinc
      · intro x hx
        have h0x : homDeg ((fimRestrictRight x).obj
            ((kerShift (k := k) (0 : Fin (m' + 2))).obj W)) 0 ≤ ((-1 : ℤ) : WithTop ℤ) := by
          refine le_trans (homDeg_zero_fimRestrictRight_kerShift_le x W) (max_le le_rfl ?_)
          refine le_trans (add_le_add hWt0K le_rfl) ?_
          rw [← WithTop.coe_add]
          exact WithTop.coe_le_coe.2 (by omega)
        exact (homDeg_zero_le_neg_one_iff _).1 h0x
    have hK_reg : fimReg (totalKer.obj V) ≤
        (rho (M - 1) (rhoPrime M d r) (rhoDoublePrime M d r) : WithTop ℤ) := by
      refine fimReg_totalKer_le V (neg_one_le_rho (by omega) (neg_one_le_rhoPrime hM hd)) fun s ↦ ?_
      rw [fimReg_kerShift_eq_swap_zero s V]
      exact hK1_bound _ (isPresentedInDegLE_fimPermPullback (Equiv.swap 0 s) hV)
    -- Step 4: Bound `reg(V)` using Theorem 3.6(ii) and Lemma 3.2
    have hrho_eq : rho M d r =
        max (rho (M - 1) (rhoPrime M d r) (rhoDoublePrime M d r)) (1 + rho M (d - 1) r) :=
      rho_of_ge_two hM hd
    have hrho_ge : -1 ≤ rho M d r := neg_one_le_rho (by omega) (by omega)
    rw [fimReg_le_coe_iff V hrho_ge]
    intro i
    cases i with
    | zero =>
      exact le_trans hV.homDeg_zero_le (WithTop.coe_le_coe.2 (by
        have := le_rho_self (m := M) (d := d) (r := r) (by omega) (by omega)
        omega))
    | succ p =>
      have hK_p : homDeg (totalKer.obj V) p ≤
          (((p : ℤ) + rho (M - 1) (rhoPrime M d r) (rhoDoublePrime M d r) : ℤ) : WithTop ℤ) :=
        (fimReg_le_coe_iff _ (neg_one_le_rho (by omega) (neg_one_le_rhoPrime hM hd))).1 hK_reg p
      have hD_p : homDeg (totalCoker.obj V) (p + 1) ≤
          ((((p + 1 : ℕ) : ℤ) + rho M (d - 1) r : ℤ) : WithTop ℤ) :=
        (fimReg_le_coe_iff _ hrho_prev_ge).1 hD_reg (p + 1)
      refine le_trans (homDeg_succ_le_totalKer_totalCoker V p) (max_le ?_ ?_)
      · refine le_trans (add_le_add le_rfl hK_p) ?_
        change (((1 : ℤ) + ((p : ℤ) +
          rho (M - 1) (rhoPrime M d r) (rhoDoublePrime M d r)) : ℤ) : WithTop ℤ) ≤ _
        rw [hrho_eq]
        exact WithTop.coe_le_coe.2 (by omega)
      · refine le_trans (add_le_add le_rfl hD_p) ?_
        change (((1 : ℤ) + (((p + 1 : ℕ) : ℤ) + rho M (d - 1) r) : ℤ) : WithTop ℤ) ≤ _
        rw [hrho_eq]
        exact WithTop.coe_le_coe.2 (by omega)

/-- For `m ≥ 1` and `d, r ≥ -1`, if an `FI^m`-module `V` is generated in degree `≤ d` and related
in degree `≤ r`, then `reg(V) ≤ ρ_m(d, r)`. -/
theorem fimReg_le_rho {m : ℕ} (hm : 1 ≤ m) {d r : ℤ} (hd : -1 ≤ d) (hr : -1 ≤ r)
    (V : CMod k (FIM m)) (hV : IsPresentedInDegLE V d r) :
    fimReg V ≤ (rho (m : ℤ) d r : WithTop ℤ) := by
  obtain ⟨m', rfl⟩ : ∃ m' : ℕ, m = m' + 1 := ⟨m - 1, by omega⟩
  let n : ℕ := (d + 1).toNat
  have hn : ((n : ℤ) - 1) = d := by dsimp [n]; omega
  rw [← hn] at hV ⊢
  exact fimReg_le_rho_aux m' n hr V hV

end MainTheorem

section MainCorollary

universe u

variable {k : Type u} [CommRing k]

/-- The submodule of `V` generated by all `V_w` with `|w| ≤ d`. -/
private def genSubmodule {m : ℕ} (V : CMod k (FIM m)) (d : ℤ) (n : FIM m) :
    Submodule k (V.obj n) :=
  ⨆ (w : FIM m) (_ : (fimWeight w : ℤ) ≤ d) (f : w ⟶ n), LinearMap.range (V.map f).hom

private theorem map_mem_genSubmodule {m : ℕ} (V : CMod k (FIM m)) (d : ℤ) {a b : FIM m}
    (g : a ⟶ b) {v : V.obj a} (hv : v ∈ genSubmodule V d a) :
    (V.map g).hom v ∈ genSubmodule V d b := by
  have hle : Submodule.map (V.map g).hom (genSubmodule V d a) ≤ genSubmodule V d b := by
    unfold genSubmodule
    simp only [Submodule.map_iSup]
    refine iSup_le fun w ↦ iSup_le fun hw ↦ iSup_le fun f ↦ ?_
    rw [← LinearMap.range_comp, ← ModuleCat.hom_comp, ← V.map_comp]
    exact le_iSup_of_le w (le_iSup_of_le hw (le_iSup_of_le (f ≫ g) le_rfl))
  exact hle (Submodule.mem_map_of_mem hv)

private theorem genSubmodule_eq_top_of_le {m : ℕ} (V : CMod k (FIM m)) {d : ℤ} {n : FIM m}
    (hn : (fimWeight n : ℤ) ≤ d) : genSubmodule V d n = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hmem : v ∈ LinearMap.range (V.map (𝟙 n)).hom := ⟨v, by simp⟩
  exact Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem hn
    (Submodule.mem_iSup_of_mem (𝟙 n) hmem))

private def genSubmod {m : ℕ} (V : CMod k (FIM m)) (d : ℤ) : CMod k (FIM m) where
  obj n := ModuleCat.of k (genSubmodule V d n)
  map {a b} g := ModuleCat.ofHom
    { toFun := fun v ↦ ⟨(V.map g).hom v.1, map_mem_genSubmodule V d g v.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  map_id n := ModuleCat.hom_ext <| LinearMap.ext fun v ↦ Subtype.ext <| by
    change (V.map (𝟙 n)).hom v.1 = v.1; simp
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun v ↦ Subtype.ext <| by
    change (V.map (f ≫ g)).hom v.1 = (V.map g).hom ((V.map f).hom v.1)
    rw [V.map_comp]; rfl

private def genSubmodι {m : ℕ} (V : CMod k (FIM m)) (d : ℤ) : genSubmod V d ⟶ V where
  app n := ModuleCat.ofHom (genSubmodule V d n).subtype
  naturality _ _ _ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

private instance instMonoGenSubmodι {m : ℕ} (V : CMod k (FIM m)) (d : ℤ) :
    Mono (genSubmodι V d) :=
  (NatTrans.mono_iff_mono_app _).2 fun n ↦
    (ModuleCat.mono_iff_injective _).2 (genSubmodule V d n).injective_subtype

private theorem homDeg_zero_genSubmod_le {m : ℕ} (V : CMod k (FIM m)) {d : ℤ} (hd : -1 ≤ d) :
    homDeg (genSubmod V d) 0 ≤ (d : WithTop ℤ) := by
  rw [homDeg_zero_eq, fimDeg_le_coe_iff _ hd]
  intro n hn
  have htop : tildeSubmodule (genSubmod V d) n = ⊤ := by
    rw [eq_top_iff]
    intro ⟨v, hv⟩ _
    have hmem : v ∈ Submodule.map (genSubmodule V d n).subtype
        (tildeSubmodule (genSubmod V d) n) := by
      have hle : genSubmodule V d n ≤
          Submodule.map (genSubmodule V d n).subtype (tildeSubmodule (genSubmod V d) n) := by
        unfold genSubmodule
        refine iSup_le fun w ↦ iSup_le fun hw ↦ iSup_le fun f ↦ ?_
        rintro _ ⟨x, rfl⟩
        have hwn : homStrictRel w n := homStrictRel_of_hom_ne f fun h ↦ by subst h; omega
        have hx : x ∈ genSubmodule V d w := by rw [genSubmodule_eq_top_of_le V hw]; trivial
        refine ⟨((genSubmod V d).map f).hom ⟨x, hx⟩, ?_, rfl⟩
        exact map_mem_tildeSubmodule (genSubmod V d) hwn f ⟨x, hx⟩
      exact hle hv
    rcases hmem with ⟨u, hu, huv⟩
    have : u = ⟨v, hv⟩ := Subtype.ext huv
    rwa [← this]
  change IsZero (ModuleCat.of k ((genSubmod V d).obj n ⧸ tildeSubmodule (genSubmod V d) n))
  rw [htop]
  exact ModuleCat.isZero_of_subsingleton _

private theorem isZero_cokernel_genSubmodι_obj {m : ℕ} (V : CMod k (FIM m)) {d : ℤ} {n : FIM m}
    (hn : (fimWeight n : ℤ) ≤ d) :
    IsZero ((cokernel (genSubmodι V d)).obj n) := by
  have hepi : Epi ((genSubmodι V d).app n) := by
    rw [ModuleCat.epi_iff_surjective]
    intro v
    have hv : v ∈ genSubmodule V d n := by rw [genSubmodule_eq_top_of_le V hn]; trivial
    exact ⟨⟨v, hv⟩, rfl⟩
  exact (IsZero.of_iso (Limits.isZero_zero _) (cokernel.ofEpi ((genSubmodι V d).app n))).of_iso
    (PreservesCokernel.iso ((evaluation (FIM m) (ModuleCat.{u} k)).obj n) (genSubmodι V d))

private theorem isZero_cHomology_one_of_vanish_le {m : ℕ} (Q : CMod k (FIM m)) {d₁ : ℤ}
    (hQ_le : ∀ n : FIM m, (fimWeight n : ℤ) ≤ d₁ → IsZero (Q.obj n))
    (hQ_t1 : homDeg Q 1 ≤ (d₁ : WithTop ℤ)) :
    IsZero ((cHomology (k := k) (C := FIM m) 1).obj Q) := by
  let I : Type u := Σ w : { w : FIM m // d₁ < (fimWeight w : ℤ) }, Q.obj w.1
  let P : CMod k (FIM m) := ∐ fun p : I ↦ principalProj (k := k) p.1.1
  let π : P ⟶ Q := Sigma.desc fun p ↦ (principalProjHomEquiv p.1.1 Q).symm p.2
  have hP_proj : Projective P := projective_sigma _
  have hπ_epi : Epi π := (NatTrans.epi_iff_epi_app _).2 fun n ↦ by
    rw [ModuleCat.epi_iff_surjective]
    intro q
    by_cases hn : (fimWeight n : ℤ) ≤ d₁
    · have := ModuleCat.subsingleton_of_isZero (hQ_le n hn)
      exact ⟨0, Subsingleton.elim _ _⟩
    · have hgt : d₁ < (fimWeight n : ℤ) := by omega
      let p₀ : I := ⟨⟨n, hgt⟩, q⟩
      have happ := DFunLike.congr_fun
        (congrArg (fun t : principalProj (k := k) n ⟶ Q ↦ (t.app n).hom)
          (Sigma.ι_comp_desc (fun p : I ↦ (principalProjHomEquiv p.1.1 Q).symm p.2) p₀))
        (Finsupp.single (𝟙 n) (1 : k))
      simp only [NatTrans.comp_app, ModuleCat.hom_comp] at happ
      change (π.app n).hom _ = _ at happ
      exact ⟨_, happ.trans ((principalProjHomEquiv n Q).apply_symm_apply q)⟩
  have hP_vanish : ∀ n : FIM m, (fimWeight n : ℤ) ≤ d₁ → IsZero (P.obj n) := by
    intro n hn
    have he := PreservesCoproduct.iso ((evaluation (FIM m) (ModuleCat.{u} k)).obj n)
      (fun p : I ↦ principalProj (k := k) p.1.1)
    refine IsZero.of_iso ?_ he
    rw [IsZero.iff_id_eq_zero]
    refine Sigma.hom_ext _ _ fun p ↦ ?_
    have hzero : IsZero ((principalProj (k := k) p.1.1).obj n) := by
      rw [principalProj_obj]
      have : Subsingleton ((p.1.1 ⟶ n) →₀ k) := ⟨fun a b ↦ Finsupp.ext fun f ↦ by
        have := fimWeight_le_of_hom f; have := p.1.2; omega⟩
      exact ModuleCat.isZero_of_subsingleton _
    exact hzero.eq_of_src _ _
  let S := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
  have hS : S.ShortExact := TauCeti.kernelSequence_shortExact π
  let P₁ := projectiveResolution S.X₁
  let P₃ := projectiveResolution S.X₃
  let H := projectiveHorseshoe hS P₁ P₃
  let F := cHomologyZero (k := k) (C := FIM m)
  let FS := (ShortComplex.mk H.inl H.snd H.inl_snd).map
    (F.mapHomologicalComplex (ComplexShape.down ℕ))
  have hFS : FS.ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _ fun p ↦
      ((H.degreewiseSplitting p).map F).shortExact
  have hP_H1 : IsZero (FS.X₂.homology 1) :=
    (isZero_cHomology_succ_of_projective P 0).of_iso (H.res.isoLeftDerivedObj F 1).symm
  have hEx := hFS.homology_exact₃ 1 0 (by simp)
  have hmono_δ : Mono (hFS.δ 1 0 (by simp)) := hEx.mono_g (hP_H1.eq_of_src _ _)
  have eQ1 : (cHomology (k := k) (C := FIM m) 1).obj Q ≅ FS.X₃.homology 1 :=
    P₃.isoLeftDerivedObj F 1
  have eW0 : FS.X₁.homology 0 ≅ F.obj (kernel π) :=
    (P₁.isoLeftDerivedObj F 0).symm ≪≫ (cHomologyZeroIso (k := k) (C := FIM m)).app (kernel π)
  let φ : (cHomology (k := k) (C := FIM m) 1).obj Q ⟶ F.obj (kernel π) :=
    eQ1.hom ≫ hFS.δ 1 0 (by simp) ≫ eW0.hom
  have hmono_φ : Mono φ := by
    dsimp only [φ]
    have : Mono (hFS.δ 1 0 (by simp) ≫ eW0.hom) := mono_comp _ _
    exact mono_comp _ _
  refine isZero_cMod_of_forall fun n ↦ ?_
  by_cases hn : (fimWeight n : ℤ) ≤ d₁
  · have hW_n : IsZero ((kernel π).obj n) := by
      have hmi : Mono ((kernel.ι π).app n) := (NatTrans.mono_iff_mono_app _).1 inferInstance n
      have := ModuleCat.subsingleton_of_isZero (hP_vanish n hn)
      have := ((ModuleCat.mono_iff_injective _).1 hmi).subsingleton
      exact ModuleCat.isZero_of_subsingleton _
    have hFW_n : IsZero ((F.obj (kernel π)).obj n) := by
      have : Epi ((cHomologyZeroπ (kernel π)).app n) :=
        (NatTrans.epi_iff_epi_app _).1 inferInstance n
      exact IsZero.of_epi ((cHomologyZeroπ (kernel π)).app n) hW_n
    have hmp : Mono (φ.app n) := (NatTrans.mono_iff_mono_app _).1 hmono_φ n
    have := ModuleCat.subsingleton_of_isZero hFW_n
    have := ((ModuleCat.mono_iff_injective _).1 hmp).subsingleton
    exact ModuleCat.isZero_of_subsingleton _
  · have hd₁ : -1 ≤ d₁ := WithTop.coe_le_coe.1 (le_trans (neg_one_le_homDeg Q 1) hQ_t1)
    rw [homDeg_eq, fimDeg_le_coe_iff _ hd₁] at hQ_t1
    exact hQ_t1 n (by omega)

private theorem isIso_cHomology_of_shortExact_isZero_X₃ {m : ℕ}
    {S : ShortComplex (CMod k (FIM m))} (hS : S.ShortExact)
    (hQ : ∀ j : ℕ, IsZero ((cHomology (k := k) (C := FIM m) (j + 1)).obj S.X₃)) (i : ℕ) :
    Nonempty ((cHomology (k := k) (C := FIM m) (i + 1)).obj S.X₁ ≅
      (cHomology (k := k) (C := FIM m) (i + 1)).obj S.X₂) := by
  let P₁ := projectiveResolution S.X₁
  let P₃ := projectiveResolution S.X₃
  let H := projectiveHorseshoe hS P₁ P₃
  let F := cHomologyZero (k := k) (C := FIM m)
  let FS := (ShortComplex.mk H.inl H.snd H.inl_snd).map
    (F.mapHomologicalComplex (ComplexShape.down ℕ))
  have hFS : FS.ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _ fun p ↦
      ((H.degreewiseSplitting p).map F).shortExact
  have hQ_hi : ∀ j : ℕ, IsZero (FS.X₃.homology (j + 1)) := fun j ↦
    (hQ j).of_iso (P₃.isoLeftDerivedObj F (j + 1)).symm
  have hEx1 := hFS.homology_exact₁ (i + 2) (i + 1) (by simp)
  have hEx2 := hFS.homology_exact₂ (i + 1)
  have hmono : Mono (HomologicalComplex.homologyMap FS.f (i + 1)) :=
    hEx1.mono_g ((hQ_hi (i + 1)).eq_of_src _ _)
  have hepi : Epi (HomologicalComplex.homologyMap FS.f (i + 1)) :=
    hEx2.epi_f ((hQ_hi i).eq_of_tgt _ _)
  have hiso : IsIso (HomologicalComplex.homologyMap FS.f (i + 1)) :=
    isIso_of_mono_of_epi _
  exact ⟨P₁.isoLeftDerivedObj F (i + 1) ≪≫
    @asIso _ _ _ _ _ hiso ≪≫
    (H.res.isoLeftDerivedObj F (i + 1)).symm⟩

/-- For `m ≥ 1` and an `FI^m`-module `V` with `t_0(V) = d₀ < ∞` and `t_1(V) = d₁ < ∞`, we have
`reg(V) ≤ ρ_m(d₀, d₁)`. -/
theorem fimReg_le_rho_homDeg {m : ℕ} (hm : 1 ≤ m) (V : CMod k (FIM m))
    {d₀ d₁ : ℤ} (h0 : homDeg V 0 = (d₀ : WithTop ℤ)) (h1 : homDeg V 1 = (d₁ : WithTop ℤ)) :
    fimReg V ≤ (rho (m : ℤ) d₀ d₁ : WithTop ℤ) := by
  have hd₀ : -1 ≤ d₀ := WithTop.coe_le_coe.1 (h0 ▸ neg_one_le_homDeg V 0)
  have hd₁ : -1 ≤ d₁ := WithTop.coe_le_coe.1 (h1 ▸ neg_one_le_homDeg V 1)
  by_cases hle : d₀ ≤ d₁
  · exact fimReg_le_rho hm hd₀ hd₁ V
      (isPresentedInDegLE_of_homDeg V (le_of_eq h0) (le_of_eq h1) hle)
  · have hlt : d₁ < d₀ := by omega
    let U := genSubmod V d₁
    let ι := genSubmodι V d₁
    let Q := cokernel ι
    let S := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
    have hS : S.ShortExact := TauCeti.cokernelSequence_shortExact ι
    have ht0U : homDeg U 0 ≤ (d₁ : WithTop ℤ) := homDeg_zero_genSubmod_le V hd₁
    have ht0Q : homDeg Q 0 ≤ (d₀ : WithTop ℤ) := by
      have : Epi ((cHomologyZero (k := k) (C := FIM m)).map (cokernel.π ι)) := inferInstance
      rw [homDeg_zero_eq]
      exact le_trans (fimDeg_le_of_epi ((cHomologyZero (k := k) (C := FIM m)).map (cokernel.π ι)))
        (by rw [← homDeg_zero_eq, h0])
    have ht1Q : homDeg Q 1 ≤ (d₁ : WithTop ℤ) := by
      refine le_trans (homDeg_X₃_succ_le_of_shortExact hS 0) (max_le ?_ ht0U)
      rw [h1]
    have hQ1 : IsZero ((cHomology (k := k) (C := FIM m) 1).obj Q) :=
      isZero_cHomology_one_of_vanish_le Q
        (fun n hn ↦ isZero_cokernel_genSubmodι_obj V hn) ht1Q
    have hQ_all : ∀ j : ℕ, IsZero ((cHomology (k := k) (C := FIM m) (j + 1)).obj Q) :=
      isZero_cHomology_succ_of_isZero_one (lt_of_le_of_lt ht0Q (WithTop.coe_lt_top d₀)) hQ1
    have hUV : ∀ j : ℕ, homDeg U (j + 1) = homDeg V (j + 1) := fun j ↦ by
      obtain ⟨e⟩ := isIso_cHomology_of_shortExact_isZero_X₃ hS hQ_all j
      exact fimDeg_of_iso e
    cases hdU_eq : homDeg U 0 with
    | top =>
      rw [hdU_eq] at ht0U
      exact absurd ht0U (not_le_of_gt (WithTop.coe_lt_top d₁))
    | coe dU =>
      have hdU_ge : -1 ≤ dU := WithTop.coe_le_coe.1 (hdU_eq ▸ neg_one_le_homDeg U 0)
      have hdU_le : dU ≤ d₁ := WithTop.coe_le_coe.1 (hdU_eq ▸ ht0U)
      have hU_pres : IsPresentedInDegLE U dU d₁ :=
        isPresentedInDegLE_of_homDeg U (le_of_eq hdU_eq) (le_of_eq ((hUV 0).trans h1)) hdU_le
      have hU_reg : fimReg U ≤ (rho (m : ℤ) dU d₁ : WithTop ℤ) :=
        fimReg_le_rho hm hdU_ge hd₁ U hU_pres
      have hrho_lt : rho (m : ℤ) dU d₁ < rho (m : ℤ) d₀ d₁ :=
        lt_rho_of_lt (by omega) hdU_ge (by omega)
      have hrho_ge : -1 ≤ rho (m : ℤ) d₀ d₁ := neg_one_le_rho (by omega) hd₀
      rw [fimReg_le_coe_iff V hrho_ge]
      intro i
      cases i with
      | zero =>
        rw [h0]
        have hself : d₀ ≤ rho (m : ℤ) d₀ d₁ := le_rho_self (by omega) hd₀
        exact WithTop.coe_le_coe.2 (by omega)
      | succ j =>
        rw [← hUV j]
        have hj := (fimReg_le_coe_iff U (neg_one_le_rho (by omega) hdU_ge)).1 hU_reg (j + 1)
        exact le_trans hj (WithTop.coe_le_coe.2 (by omega))

/-- Regularity bound in `WithTop.untop` form for any `FI^m`-module (`m ≥ 1`) with `t_0(V) < ∞`
and `t_1(V) < ∞`. -/
theorem fimReg_le_rho_homDeg_lt_top {m : ℕ} (hm : 1 ≤ m) (V : CMod k (FIM m))
    (h0 : homDeg V 0 < ⊤) (h1 : homDeg V 1 < ⊤) :
    fimReg V ≤ (rho (m : ℤ) ((homDeg V 0).untop h0.ne) ((homDeg V 1).untop h1.ne) : WithTop ℤ) :=
  fimReg_le_rho_homDeg hm V (WithTop.coe_untop _ h0.ne).symm (WithTop.coe_untop _ h1.ne).symm

end MainCorollary

section Witness

private def witnessRelMap :
    principalProj (k := ℤ) (fimAddBasis (0 : Fin 2) zeroObj) ⊞
      principalProj (k := ℤ) (fimAddBasis (1 : Fin 2) zeroObj) ⟶
      principalProj (k := ℤ) (zeroObj (m := 2)) :=
  let M₀ : CMod ℤ (FIM 2) := principalProj (k := ℤ) (zeroObj (m := 2))
  let f₀ : zeroObj (m := 2) ⟶ fimAddBasis (0 : Fin 2) zeroObj :=
    ⟨fun _ ↦ ⟨Fin.elim0, fun x ↦ x.elim0⟩⟩
  let f₁ : zeroObj (m := 2) ⟶ fimAddBasis (1 : Fin 2) zeroObj :=
    ⟨fun _ ↦ ⟨Fin.elim0, fun x ↦ x.elim0⟩⟩
  biprod.desc
    ((principalProjHomEquiv (fimAddBasis (0 : Fin 2) zeroObj) M₀).symm (Finsupp.single f₀ (1 : ℤ)))
    ((principalProjHomEquiv (fimAddBasis (1 : Fin 2) zeroObj) M₀).symm (Finsupp.single f₁ (1 : ℤ)))

/-- Concrete non-zero, non-free `FI^2`-module over `ℤ`: the cokernel of
`M(1, 0) ⊕ M(0, 1) ⟶ M(0, 0)`, generated in degree `0` and related in degree `1`. -/
def skyscraperZeroFIM2 : CMod ℤ (FIM 2) := cokernel witnessRelMap

/-- Joint non-vacuity witness over `k = ℤ` and `m = 2`: `skyscraperZeroFIM2` is non-zero,
vanishes at `(1, 0)` (hence is non-free), is presented in degrees `(0, 1)`, has `t_0 = 0` and
`t_1 < ∞`, and satisfies `reg(V) ≤ ρ_2(0, 1)`. -/
theorem exists_nondegenerate_witness_fim2 :
    ∃ (V : CMod ℤ (FIM 2)),
      ¬ IsZero V ∧
      IsZero (V.obj (fimAddBasis (0 : Fin 2) zeroObj)) ∧
      IsPresentedInDegLE V 0 1 ∧
      homDeg V 0 = ((0 : ℤ) : WithTop ℤ) ∧
      homDeg V 1 < ⊤ ∧
      fimReg V ≤ (rho 2 0 1 : WithTop ℤ) := by
  let M₀ : CMod ℤ (FIM 2) := principalProj (k := ℤ) (zeroObj (m := 2))
  let e₀ : FIM 2 := fimAddBasis (0 : Fin 2) zeroObj
  let e₁ : FIM 2 := fimAddBasis (1 : Fin 2) zeroObj
  let R : CMod ℤ (FIM 2) := principalProj (k := ℤ) e₀ ⊞ principalProj (k := ℤ) e₁
  let V : CMod ℤ (FIM 2) := skyscraperZeroFIM2
  have hR_zero : IsZero (R.obj zeroObj) := by
    have h0 : IsZero ((principalProj (k := ℤ) e₀).obj zeroObj) := by
      rw [principalProj_obj]
      have : Subsingleton ((e₀ ⟶ zeroObj) →₀ ℤ) := ⟨fun a b ↦ Finsupp.ext fun g ↦ by
        have hle := fimWeight_le_of_hom g
        have hwe : fimWeight e₀ = 1 := by simp [e₀, fimWeight_fimAddBasis, fimWeight_zeroObj]
        rw [hwe, fimWeight_zeroObj] at hle; omega⟩
      exact ModuleCat.isZero_of_subsingleton _
    have h1 : IsZero ((principalProj (k := ℤ) e₁).obj zeroObj) := by
      rw [principalProj_obj]
      have : Subsingleton ((e₁ ⟶ zeroObj) →₀ ℤ) := ⟨fun a b ↦ Finsupp.ext fun g ↦ by
        have hle := fimWeight_le_of_hom g
        have hwe : fimWeight e₁ = 1 := by simp [e₁, fimWeight_fimAddBasis, fimWeight_zeroObj]
        rw [hwe, fimWeight_zeroObj] at hle; omega⟩
      exact ModuleCat.isZero_of_subsingleton _
    rw [IsZero.iff_id_eq_zero]
    have htot := congrArg (fun η : R ⟶ R ↦ η.app zeroObj)
      (biprod.total (X := principalProj (k := ℤ) e₀) (Y := principalProj (k := ℤ) e₁))
    simp only [NatTrans.app_add, NatTrans.comp_app, NatTrans.id_app] at htot
    rw [← htot, h0.eq_of_src ((biprod.inl : principalProj (k := ℤ) e₀ ⟶ R).app zeroObj) 0,
      h1.eq_of_src ((biprod.inr : principalProj (k := ℤ) e₁ ⟶ R).app zeroObj) 0,
      comp_zero, comp_zero, add_zero]
  have hnz : ¬ IsZero V := by
    intro hZ
    have hZ0 : IsZero (V.obj zeroObj) :=
      Functor.map_isZero ((evaluation (FIM 2) (ModuleCat.{0} ℤ)).obj zeroObj) hZ
    have he := PreservesCokernel.iso ((evaluation (FIM 2) (ModuleCat.{0} ℤ)).obj zeroObj)
      witnessRelMap
    have hCok : IsZero (cokernel (witnessRelMap.app zeroObj)) := hZ0.of_iso he.symm
    have hw0 : witnessRelMap.app zeroObj = 0 := hR_zero.eq_of_src _ _
    let eCok : M₀.obj zeroObj ≅ cokernel (witnessRelMap.app zeroObj) :=
      ⟨cokernel.π (witnessRelMap.app zeroObj),
       cokernel.desc (witnessRelMap.app zeroObj) (𝟙 _) (by rw [hw0, zero_comp]),
       cokernel.π_desc _ _ _,
       coequalizer.hom_ext (by simp)⟩
    have hM0 : IsZero (M₀.obj zeroObj) := hCok.of_iso eCok
    rw [principalProj_obj] at hM0
    have := ModuleCat.subsingleton_of_isZero hM0
    have h10 : Finsupp.single (𝟙 (zeroObj (m := 2))) (1 : ℤ) = 0 := Subsingleton.elim _ _
    have := congrArg (fun f : (zeroObj (m := 2) ⟶ zeroObj (m := 2)) →₀ ℤ ↦ f (𝟙 _)) h10
    simp at this
  have hVe0 : IsZero (V.obj e₀) := by
    have hsurj : Function.Surjective ((witnessRelMap.app e₀).hom) := by
      intro v
      let eM : M₀.obj e₀ ≅ ModuleCat.of ℤ ((zeroObj (m := 2) ⟶ e₀) →₀ ℤ) :=
        eqToIso (principalProj_obj (k := ℤ) zeroObj e₀)
      let f₀ : zeroObj (m := 2) ⟶ e₀ := ⟨fun _ ↦ ⟨Fin.elim0, fun x ↦ x.elim0⟩⟩
      let c : ℤ := (eM.hom.hom v) f₀
      have huniq : ∀ g : zeroObj (m := 2) ⟶ e₀, g = f₀ :=
        fun _ ↦ FIM.hom_ext fun _ x ↦ x.elim0
      have hv_eq : eM.hom.hom v = Finsupp.single f₀ c :=
        Finsupp.ext fun g ↦ by rw [huniq g]; simp [c]
      let inl_R : principalProj (k := ℤ) e₀ ⟶ R := biprod.inl
      have hcomp : inl_R ≫ witnessRelMap =
          (principalProjHomEquiv e₀ M₀).symm (Finsupp.single f₀ (1 : ℤ)) :=
        biprod.inl_desc _ _
      let eE : (principalProj (k := ℤ) e₀).obj e₀ ≅ ModuleCat.of ℤ ((e₀ ⟶ e₀) →₀ ℤ) :=
        eqToIso (principalProj_obj (k := ℤ) e₀ e₀)
      let x₀ : (principalProj (k := ℤ) e₀).obj e₀ := eE.inv.hom (Finsupp.single (𝟙 e₀) c)
      have h1 := DFunLike.congr_fun
        (congrArg (fun η : principalProj (k := ℤ) e₀ ⟶ M₀ ↦ (η.app e₀).hom) hcomp) x₀
      change (witnessRelMap.app e₀).hom ((inl_R.app e₀).hom x₀) = _ at h1
      have h2 : (((principalProjHomEquiv e₀ M₀).symm (Finsupp.single f₀ (1 : ℤ))).app e₀).hom x₀ =
          eM.inv.hom (Finsupp.single f₀ c) := by
        have hp := principalProjHomEquiv_symm_app_single e₀ M₀
          (Finsupp.single f₀ (1 : ℤ)) (𝟙 e₀) c
        have hx₀ : x₀ = Finsupp.single (𝟙 e₀) c := by
          dsimp [x₀, eE]; rfl
        have h1id : (M₀.map (𝟙 e₀)).hom (eM.inv.hom (Finsupp.single f₀ (1 : ℤ))) =
            eM.inv.hom (Finsupp.single f₀ (1 : ℤ)) := by
          rw [M₀.map_id]; rfl
        have hsm : c • Finsupp.single f₀ (1 : ℤ) = Finsupp.single f₀ c := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hx₀, hp, ← hsm, map_smul]
        exact congrArg (c • ·) h1id
      refine ⟨(inl_R.app e₀).hom x₀, ?_⟩
      rw [h1, h2, ← hv_eq]
      change (eM.hom ≫ eM.inv).hom v = v
      rw [Iso.hom_inv_id]; rfl
    have : Epi (witnessRelMap.app e₀) := (ModuleCat.epi_iff_surjective _).2 hsurj
    exact (IsZero.of_iso (Limits.isZero_zero _) (cokernel.ofEpi (witnessRelMap.app e₀))).of_iso
      (PreservesCokernel.iso ((evaluation (FIM 2) (ModuleCat.{0} ℤ)).obj e₀) witnessRelMap)
  let π : M₀ ⟶ V := cokernel.π witnessRelMap
  have : Epi π := inferInstanceAs (Epi (cokernel.π witnessRelMap))
  let S := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
  have hS : S.ShortExact := TauCeti.kernelSequence_shortExact π
  have hM0_free : IsFreeInDegLE M₀ 0 :=
    IsFreeInDegLE.of_iso_sigma (k := ℤ) (by omega) (fun _ : PUnit.{1} ↦ zeroObj (m := 2))
      (fun _ ↦ by simp [fimWeight_zeroObj])
      ⟨Sigma.ι (fun _ : PUnit.{1} ↦ M₀) PUnit.unit,
       Sigma.desc fun _ ↦ 𝟙 M₀,
       Sigma.ι_comp_desc _ _,
       Sigma.hom_ext _ _ fun ⟨⟩ ↦ by
         rw [Sigma.ι_comp_desc_assoc, Category.id_comp, Category.comp_id]⟩
  have hR_free : IsFreeInDegLE R 1 := by
    have h0 : IsFreeInDegLE (principalProj (k := ℤ) e₀) 1 :=
      IsFreeInDegLE.of_iso_sigma (k := ℤ) (by omega) (fun _ : PUnit.{1} ↦ e₀)
        (fun _ ↦ by simp [e₀, fimWeight_fimAddBasis, fimWeight_zeroObj])
        ⟨Sigma.ι (fun _ : PUnit.{1} ↦ principalProj (k := ℤ) e₀) PUnit.unit,
         Sigma.desc fun _ ↦ 𝟙 _,
         Sigma.ι_comp_desc _ _,
         Sigma.hom_ext _ _ fun ⟨⟩ ↦ by
           rw [Sigma.ι_comp_desc_assoc, Category.id_comp, Category.comp_id]⟩
    have h1 : IsFreeInDegLE (principalProj (k := ℤ) e₁) 1 :=
      IsFreeInDegLE.of_iso_sigma (k := ℤ) (by omega) (fun _ : PUnit.{1} ↦ e₁)
        (fun _ ↦ by simp [e₁, fimWeight_fimAddBasis, fimWeight_zeroObj])
        ⟨Sigma.ι (fun _ : PUnit.{1} ↦ principalProj (k := ℤ) e₁) PUnit.unit,
         Sigma.desc fun _ ↦ 𝟙 _,
         Sigma.ι_comp_desc _ _,
         Sigma.hom_ext _ _ fun ⟨⟩ ↦ by
           rw [Sigma.ι_comp_desc_assoc, Category.id_comp, Category.comp_id]⟩
    let G : Bool → CMod ℤ (FIM 2) :=
      fun b ↦ match b with | true => principalProj (k := ℤ) e₀ | false => principalProj (k := ℤ) e₁
    let ιt : principalProj (k := ℤ) e₀ ⟶ ∐ G := Sigma.ι G true
    let ιf : principalProj (k := ℤ) e₁ ⟶ ∐ G := Sigma.ι G false
    let dR : (∐ G) ⟶ R := Sigma.desc fun b ↦
      match b with | true => biprod.inl | false => biprod.inr
    have he : R ≅ ∐ G :=
      ⟨biprod.desc ιt ιf, dR,
       biprod.hom_ext' _ _
         (by rw [biprod.inl_desc_assoc, Category.comp_id]; exact Sigma.ι_comp_desc _ true)
         (by rw [biprod.inr_desc_assoc, Category.comp_id]; exact Sigma.ι_comp_desc _ false),
       Sigma.hom_ext _ _ fun b ↦ by
         cases b
         · rw [Category.comp_id]
           exact (Sigma.ι_comp_desc_assoc _ false _).trans (biprod.inr_desc ιt ιf)
         · rw [Category.comp_id]
           exact (Sigma.ι_comp_desc_assoc _ true _).trans (biprod.inl_desc ιt ιf)⟩
    exact IsFreeInDegLE.of_iso he.symm (IsFreeInDegLE.sigma (by omega) G fun b ↦ by
      cases b with | false => exact h1 | true => exact h0)
  have hEx_cok : (ShortComplex.mk witnessRelMap π (cokernel.condition witnessRelMap)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel witnessRelMap)
  have hKer_gen : IsGeneratedInDegLE S.X₁ 1 :=
    (isGeneratedInDegLE_iff_exists_free_epi S.X₁ 1).2
      ⟨R, hR_free, kernel.lift π witnessRelMap (cokernel.condition witnessRelMap),
        (ShortComplex.exact_iff_epi_kernel_lift (S := ShortComplex.mk witnessRelMap π
          (cokernel.condition witnessRelMap))).1 hEx_cok⟩
  have hpres : IsPresentedInDegLE V 0 1 := ⟨S, rfl, hS, hM0_free, hKer_gen⟩
  have ht0_eq : homDeg V 0 = ((0 : ℤ) : WithTop ℤ) := by
    apply le_antisymm hpres.homDeg_zero_le
    by_contra hlt
    push Not at hlt
    have hle_neg : homDeg V 0 ≤ ((-1 : ℤ) : WithTop ℤ) := by
      cases h : homDeg V 0 with
      | top => rw [h] at hlt; exact absurd hlt (not_lt_of_ge le_top)
      | coe c =>
        rw [h] at hlt
        exact WithTop.coe_le_coe.2 (by have := WithTop.coe_lt_coe.1 hlt; omega)
    exact hnz ((homDeg_zero_le_neg_one_iff V).1 hle_neg)
  have ht1_lt : homDeg V 1 < ⊤ := lt_of_le_of_lt hpres.homDeg_one_le (WithTop.coe_lt_top 1)
  have hreg : fimReg V ≤ (rho 2 0 1 : WithTop ℤ) :=
    fimReg_le_rho (by omega) (by omega) (by omega) V hpres
  exact ⟨V, hnz, hVe0, hpres, ht0_eq, ht1_lt, hreg⟩

end Witness

end Papers.arxiv_2407_20428

end
