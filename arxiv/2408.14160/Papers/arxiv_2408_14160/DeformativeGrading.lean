module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zarina Shermatova, "Transposed Poisson
   structures on the extended Schr\"odinger-Virasoro and the original deformative
   Schr\"odinger-Virasoro algebras", arXiv:2408.14160, https://arxiv.org/abs/2408.14160v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_14160/README.md.
-/

public import PaperLib.Algebra.Lie.DeltaDerivation.Graded
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2408_14160.DeformativeLie

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unified Gradings and Finite Generation for Deformative Extensions

Constructs the central-module gradings (`punitGrading`, `scalarGrading`, `prodGrading`), the
unified graded Lie algebra builder `extGrading` / `extGradedLieAlgebra` on `DeformativeExt κ`, the
specialized `ℤ`-grading `intGrading` and `ZMod 2`-grading `extParityGrading`, and finite Lie
generation `exists_finset_lieSpan_eq_top` over any characteristic-zero field `K` when the central
module `Z` is finitely spanned.

## Source correspondence

* `main.tex` (`arXiv:2408.14160v1`, Section 3, lines 892–901).

## Formalization Notes

None for the unified gradings and finite generation results in this module.
-/

public section

namespace Papers.arxiv_2408_14160

open scoped DirectSum

section CentralGradings

/-- Grading of `PUnit` concentrated in degree `0`. -/
def punitGrading (K G : Type*) [CommRing K] [Zero G] [DecidableEq G] : G → Submodule K PUnit :=
  fun g ↦ if g = 0 then ⊤ else ⊥

/-- Definitional unfolding of `punitGrading`. -/
theorem punitGrading_def (K G : Type*) [CommRing K] [Zero G] [DecidableEq G] (g : G) :
    punitGrading K G g = if g = 0 then ⊤ else ⊥ := by rfl

/-- Degree-`0` component of `punitGrading K G`. -/
@[simp, grind =] theorem punitGrading_zero (K G : Type*) [CommRing K] [Zero G] [DecidableEq G] :
    punitGrading K G 0 = ⊤ := by simp [punitGrading_def]

/-- Nonzero-degree component of `punitGrading K G`. -/
@[simp, grind =] theorem punitGrading_of_ne_zero (K G : Type*) [CommRing K] [Zero G]
    [DecidableEq G] {g : G} (hg : g ≠ 0) : punitGrading K G g = ⊥ := by
  simp [punitGrading_def, hg]

/-- Direct-sum decomposition of `PUnit` for `punitGrading K G`. -/
noncomputable instance instDecompositionPunitGrading (K G : Type*) [CommRing K] [Zero G]
    [DecidableEq G] : DirectSum.Decomposition (punitGrading K G) where
  decompose' _ := 0
  left_inv _ := rfl
  right_inv y := by
    change (0 : (⨁ g : G, punitGrading K G g) →ₗ[K] ⨁ g : G, punitGrading K G g) y =
      (LinearMap.id (R := K)) y
    refine LinearMap.congr_fun (DirectSum.linearMap_ext K fun g ↦ LinearMap.ext fun x ↦ ?_) y
    have hx : x = 0 := Subtype.ext (Subsingleton.elim x.1 0)
    subst hx; simp

/-- Grading of a one-dimensional module `K` concentrated in degree `d : G`. -/
def scalarGrading (K : Type*) {G : Type*} [CommRing K] [DecidableEq G] (d : G) :
    G → Submodule K K :=
  fun g ↦ if g = d then ⊤ else ⊥

/-- Definitional unfolding of `scalarGrading`. -/
theorem scalarGrading_def (K : Type*) {G : Type*} [CommRing K] [DecidableEq G] (d g : G) :
    scalarGrading K d g = if g = d then ⊤ else ⊥ := by rfl

/-- Degree-`d` component of `scalarGrading K d`. -/
@[simp, grind =] theorem scalarGrading_self (K : Type*) {G : Type*} [CommRing K] [DecidableEq G]
    (d : G) : scalarGrading K d d = ⊤ := by simp [scalarGrading_def]

/-- Off-degree component of `scalarGrading K d`. -/
@[simp, grind =] theorem scalarGrading_of_ne (K : Type*) {G : Type*} [CommRing K] [DecidableEq G]
    {d g : G} (h : g ≠ d) : scalarGrading K d g = ⊥ := by simp [scalarGrading_def, h]

/-- Direct-sum decomposition of `K` for `scalarGrading K d`. -/
noncomputable instance instDecompositionScalarGrading (K : Type*) {G : Type*} [CommRing K]
    [DecidableEq G] (d : G) : DirectSum.Decomposition (scalarGrading K d) where
  decompose' r :=
    DirectSum.lof K G (fun g ↦ scalarGrading K d g) d ⟨r, by rw [scalarGrading_self]; trivial⟩
  left_inv r := by
    change DirectSum.coeLinearMap (scalarGrading K d)
      (DirectSum.lof K G (fun g ↦ scalarGrading K d g) d ⟨r, _⟩) = r
    simp
  right_inv y := by
    let dec : K →ₗ[K] ⨁ g : G, scalarGrading K d g :=
      { toFun := fun r ↦ DirectSum.lof K G (fun g ↦ scalarGrading K d g) d
          ⟨r, by rw [scalarGrading_self]; trivial⟩
        map_add' := fun _ _ ↦ by rw [← map_add]; congr 1
        map_smul' := fun _ _ ↦ by rw [← map_smul]; congr 1 }
    change (dec.comp (DirectSum.coeLinearMap (scalarGrading K d))) y = (LinearMap.id (R := K)) y
    refine LinearMap.congr_fun (DirectSum.linearMap_ext K fun g ↦
      LinearMap.ext fun ⟨v, hv⟩ ↦ ?_) y
    simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
    by_cases hgd : g = d
    · subst hgd; rfl
    · rw [scalarGrading_of_ne K hgd, Submodule.mem_bot] at hv
      subst hv
      change DirectSum.lof K G (fun h ↦ scalarGrading K d h) d 0 =
        DirectSum.lof K G (fun h ↦ scalarGrading K d h) g 0
      simp

/-- Product grading of `Z₁ × Z₂` induced by gradings on `Z₁` and `Z₂`. -/
def prodGrading {K G Z₁ Z₂ : Type*} [CommRing K] [AddCommGroup Z₁] [Module K Z₁]
    [AddCommGroup Z₂] [Module K Z₂] (G₁ : G → Submodule K Z₁) (G₂ : G → Submodule K Z₂) :
    G → Submodule K (Z₁ × Z₂) :=
  fun g ↦ (G₁ g).prod (G₂ g)

/-- Membership characterization for `prodGrading`. -/
@[simp, grind =] theorem mem_prodGrading_iff {K G Z₁ Z₂ : Type*} [CommRing K]
    [AddCommGroup Z₁] [Module K Z₁] [AddCommGroup Z₂] [Module K Z₂]
    (G₁ : G → Submodule K Z₁) (G₂ : G → Submodule K Z₂) {g : G} {z : Z₁ × Z₂} :
    z ∈ prodGrading G₁ G₂ g ↔ z.1 ∈ G₁ g ∧ z.2 ∈ G₂ g :=
  Iff.rfl

/-- Canonical lift of the first factor direct sum into `⨁ g, prodGrading G₁ G₂ g`. -/
noncomputable def prodLift₁ {K G Z₁ Z₂ : Type*} [CommRing K] [DecidableEq G]
    [AddCommGroup Z₁] [Module K Z₁] [AddCommGroup Z₂] [Module K Z₂]
    (G₁ : G → Submodule K Z₁) (G₂ : G → Submodule K Z₂) :
    (⨁ g : G, G₁ g) →ₗ[K] ⨁ g : G, prodGrading G₁ G₂ g :=
  DirectSum.toModule K G _ fun g ↦
    (DirectSum.lof K G (fun h ↦ prodGrading G₁ G₂ h) g).comp
      ({ toFun := fun x ↦ ⟨(x.1, 0), x.2, (G₂ g).zero_mem⟩
         map_add' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (add_zero 0).symm)
         map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (smul_zero _).symm) } :
        G₁ g →ₗ[K] prodGrading G₁ G₂ g)

/-- Canonical lift of the second factor direct sum into `⨁ g, prodGrading G₁ G₂ g`. -/
noncomputable def prodLift₂ {K G Z₁ Z₂ : Type*} [CommRing K] [DecidableEq G]
    [AddCommGroup Z₁] [Module K Z₁] [AddCommGroup Z₂] [Module K Z₂]
    (G₁ : G → Submodule K Z₁) (G₂ : G → Submodule K Z₂) :
    (⨁ g : G, G₂ g) →ₗ[K] ⨁ g : G, prodGrading G₁ G₂ g :=
  DirectSum.toModule K G _ fun g ↦
    (DirectSum.lof K G (fun h ↦ prodGrading G₁ G₂ h) g).comp
      ({ toFun := fun y ↦ ⟨(0, y.1), (G₁ g).zero_mem, y.2⟩
         map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (add_zero 0).symm rfl)
         map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext (smul_zero _).symm rfl) } :
        G₂ g →ₗ[K] prodGrading G₁ G₂ g)

private lemma prodDecomp_left_inv {K G Z₁ Z₂ : Type*} [CommRing K] [DecidableEq G]
    [AddCommGroup Z₁] [Module K Z₁] [AddCommGroup Z₂] [Module K Z₂]
    (G₁ : G → Submodule K Z₁) (G₂ : G → Submodule K Z₂)
    [DirectSum.Decomposition G₁] [DirectSum.Decomposition G₂] (p : Z₁ × Z₂) :
    DirectSum.coeLinearMap (prodGrading G₁ G₂)
      (prodLift₁ G₁ G₂ (DirectSum.decompose G₁ p.1) +
        prodLift₂ G₁ G₂ (DirectSum.decompose G₂ p.2)) = p := by
  have h₁ : ∀ u : ⨁ g : G, G₁ g,
      (DirectSum.coeLinearMap (prodGrading G₁ G₂) (prodLift₁ G₁ G₂ u)).1 =
        DirectSum.coeLinearMap G₁ u ∧
      (DirectSum.coeLinearMap (prodGrading G₁ G₂) (prodLift₁ G₁ G₂ u)).2 = 0 := fun u ↦ by
    have hc : (LinearMap.fst K Z₁ Z₂).comp
        ((DirectSum.coeLinearMap (prodGrading G₁ G₂)).comp (prodLift₁ G₁ G₂)) =
        DirectSum.coeLinearMap G₁ :=
      DirectSum.linearMap_ext K fun g ↦ LinearMap.ext fun ⟨_, _⟩ ↦ by simp [prodLift₁]
    have hc2 : (LinearMap.snd K Z₁ Z₂).comp
        ((DirectSum.coeLinearMap (prodGrading G₁ G₂)).comp (prodLift₁ G₁ G₂)) = 0 :=
      DirectSum.linearMap_ext K fun g ↦ LinearMap.ext fun ⟨_, _⟩ ↦ by simp [prodLift₁]
    exact ⟨LinearMap.congr_fun hc u, LinearMap.congr_fun hc2 u⟩
  have h₂ : ∀ v : ⨁ g : G, G₂ g,
      (DirectSum.coeLinearMap (prodGrading G₁ G₂) (prodLift₂ G₁ G₂ v)).1 = 0 ∧
      (DirectSum.coeLinearMap (prodGrading G₁ G₂) (prodLift₂ G₁ G₂ v)).2 =
        DirectSum.coeLinearMap G₂ v := fun v ↦ by
    have hc : (LinearMap.fst K Z₁ Z₂).comp
        ((DirectSum.coeLinearMap (prodGrading G₁ G₂)).comp (prodLift₂ G₁ G₂)) = 0 :=
      DirectSum.linearMap_ext K fun g ↦ LinearMap.ext fun ⟨_, _⟩ ↦ by simp [prodLift₂]
    have hc2 : (LinearMap.snd K Z₁ Z₂).comp
        ((DirectSum.coeLinearMap (prodGrading G₁ G₂)).comp (prodLift₂ G₁ G₂)) =
        DirectSum.coeLinearMap G₂ :=
      DirectSum.linearMap_ext K fun g ↦ LinearMap.ext fun ⟨_, _⟩ ↦ by simp [prodLift₂]
    exact ⟨LinearMap.congr_fun hc v, LinearMap.congr_fun hc2 v⟩
  rw [map_add]
  exact Prod.ext
    (by rw [Prod.fst_add, (h₁ _).1, (h₂ _).1, add_zero]; exact DirectSum.Decomposition.left_inv p.1)
    (by rw [Prod.snd_add, (h₁ _).2, (h₂ _).2, zero_add]; exact DirectSum.Decomposition.left_inv p.2)

private lemma prodDecomp_right_inv {K G Z₁ Z₂ : Type*} [CommRing K] [DecidableEq G]
    [AddCommGroup Z₁] [Module K Z₁] [AddCommGroup Z₂] [Module K Z₂]
    (G₁ : G → Submodule K Z₁) (G₂ : G → Submodule K Z₂)
    [DirectSum.Decomposition G₁] [DirectSum.Decomposition G₂]
    (y : ⨁ g : G, prodGrading G₁ G₂ g) :
    prodLift₁ G₁ G₂ (DirectSum.decompose G₁ (DirectSum.coeLinearMap (prodGrading G₁ G₂) y).1) +
      prodLift₂ G₁ G₂ (DirectSum.decompose G₂ (DirectSum.coeLinearMap (prodGrading G₁ G₂) y).2) =
      y := by
  let dec : (Z₁ × Z₂) →ₗ[K] ⨁ g : G, prodGrading G₁ G₂ g :=
    { toFun := fun p ↦ prodLift₁ G₁ G₂ (DirectSum.decomposeLinearEquiv G₁ p.1) +
        prodLift₂ G₁ G₂ (DirectSum.decomposeLinearEquiv G₂ p.2)
      map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
      map_smul' := fun _ _ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add] }
  change (dec.comp (DirectSum.coeLinearMap (prodGrading G₁ G₂))) y = (LinearMap.id (R := K)) y
  refine LinearMap.congr_fun (DirectSum.linearMap_ext K fun g ↦
    LinearMap.ext fun ⟨⟨z₁, z₂⟩, hz₁, hz₂⟩ ↦ ?_) y
  simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
  change prodLift₁ G₁ G₂ (DirectSum.decompose G₁ z₁) +
      prodLift₂ G₁ G₂ (DirectSum.decompose G₂ z₂) =
    DirectSum.lof K G (fun h ↦ prodGrading G₁ G₂ h) g ⟨(z₁, z₂), hz₁, hz₂⟩
  rw [DirectSum.decompose_of_mem G₁ hz₁, DirectSum.decompose_of_mem G₂ hz₂,
    ← DirectSum.lof_eq_of K, ← DirectSum.lof_eq_of K]
  simp only [prodLift₁, prodLift₂, DirectSum.toModule_lof, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, ← map_add]
  congr 1; exact Subtype.ext (Prod.ext (add_zero z₁) (zero_add z₂))

/-- Direct-sum decomposition of `Z₁ × Z₂` for `prodGrading G₁ G₂`. -/
noncomputable instance instDecompositionProdGrading {K G Z₁ Z₂ : Type*} [CommRing K] [DecidableEq G]
    [AddCommGroup Z₁] [Module K Z₁] [AddCommGroup Z₂] [Module K Z₂]
    (G₁ : G → Submodule K Z₁) (G₂ : G → Submodule K Z₂)
    [DirectSum.Decomposition G₁] [DirectSum.Decomposition G₂] :
    DirectSum.Decomposition (prodGrading G₁ G₂) where
  decompose' p :=
    prodLift₁ G₁ G₂ (DirectSum.decompose G₁ p.1) + prodLift₂ G₁ G₂ (DirectSum.decompose G₂ p.2)
  left_inv p := by exact prodDecomp_left_inv G₁ G₂ p
  right_inv y := by exact prodDecomp_right_inv G₁ G₂ y

/-- Canonical integer degree associated with `r : K` when `r` is the image of an integer. -/
noncomputable def intDegOffset {K : Type*} [CommRing K] (r : K) : ℤ := by
  classical exact if h : ∃ t : ℤ, r = (t : K) then Classical.choose h else 0

/-- If `r = (t : K)` in characteristic zero, then `intDegOffset r = t`. -/
theorem intDegOffset_eq {K : Type*} [Field K] [CharZero K] {r : K} {t : ℤ}
    (ht : r = (t : K)) : intDegOffset r = t := by
  classical
  have h : ∃ n : ℤ, r = (n : K) := ⟨t, ht⟩
  simp only [intDegOffset, h, ↓reduceDIte]
  exact Int.cast_injective ((Classical.choose_spec h).symm.trans ht)

end CentralGradings

section ExtGrading

private noncomputable def lofElem {K G M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    [DecidableEq G] (ℒ : G → Submodule K M) (g : G) (v : M) (hv : v ∈ ℒ g) (r : K) :
    ⨁ k : G, ℒ k :=
  DirectSum.lof K G (fun k ↦ ℒ k) g ⟨r • v, (ℒ g).smul_mem r hv⟩

private lemma lofElem_zero {K G M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    [DecidableEq G] (ℒ : G → Submodule K M) (g : G) (v : M) (hv : v ∈ ℒ g) :
    lofElem ℒ g v hv (0 : K) = 0 := by
  have hz : (⟨(0 : K) • v, (ℒ g).smul_mem 0 hv⟩ : ℒ g) = 0 := Subtype.ext (zero_smul K v)
  rw [lofElem, hz, map_zero]

private lemma lofElem_add {K G M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    [DecidableEq G] (ℒ : G → Submodule K M) (g : G) (v : M) (hv : v ∈ ℒ g) (r s : K) :
    lofElem ℒ g v hv (r + s) = lofElem ℒ g v hv r + lofElem ℒ g v hv s := by
  dsimp only [lofElem]; rw [← map_add]; congr 1; exact Subtype.ext (add_smul r s v)

private lemma lofElem_mul {K G M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    [DecidableEq G] (ℒ : G → Submodule K M) (g : G) (v : M) (hv : v ∈ ℒ g) (r s : K) :
    lofElem ℒ g v hv (r * s) = r • lofElem ℒ g v hv s := by
  dsimp only [lofElem]; rw [← map_smul]; congr 1; exact Subtype.ext (mul_smul r s v)

private lemma lofElem_one {K G M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    [DecidableEq G] (ℒ : G → Submodule K M) (g : G) (v : M) (hv : v ∈ ℒ g) :
    lofElem ℒ g v hv 1 = DirectSum.lof K G (fun k ↦ ℒ k) g ⟨v, hv⟩ := by
  dsimp only [lofElem]; congr 1; exact Subtype.ext (one_smul K v)

private lemma finsupp_sum_lofElem_add {K G M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    [DecidableEq G] (ℒ : G → Submodule K M) (deg : ℤ → G) (v : ℤ → M)
    (hv : ∀ n, v n ∈ ℒ (deg n)) (f₁ f₂ : ℤ →₀ K) :
    (f₁ + f₂).sum (fun n r ↦ lofElem ℒ (deg n) (v n) (hv n) r) =
      f₁.sum (fun n r ↦ lofElem ℒ (deg n) (v n) (hv n) r) +
        f₂.sum (fun n r ↦ lofElem ℒ (deg n) (v n) (hv n) r) :=
  Finsupp.sum_add_index' (fun n ↦ lofElem_zero ℒ (deg n) (v n) (hv n))
    (fun n r s ↦ lofElem_add ℒ (deg n) (v n) (hv n) r s)

private lemma finsupp_sum_lofElem_smul {K G M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    [DecidableEq G] (ℒ : G → Submodule K M) (deg : ℤ → G) (v : ℤ → M)
    (hv : ∀ n, v n ∈ ℒ (deg n)) (r : K) (f : ℤ →₀ K) :
    (r • f).sum (fun n s ↦ lofElem ℒ (deg n) (v n) (hv n) s) =
      r • f.sum (fun n s ↦ lofElem ℒ (deg n) (v n) (hv n) s) := by
  rw [Finsupp.smul_sum]
  refine (Finsupp.sum_smul_index' (g := f)
    (fun n ↦ lofElem_zero ℒ (deg n) (v n) (hv n))).trans ?_
  refine Finsupp.sum_congr fun n _ ↦ ?_
  simpa only [smul_eq_mul] using lofElem_mul ℒ (deg n) (v n) (hv n) r (f n)

private lemma lof_congr {K G M : Type*} [CommRing K] [AddCommGroup M] [Module K M] [DecidableEq G]
    (ℒ : G → Submodule K M) {i j : G} (hij : i = j) (v : M) (hv : v ∈ ℒ i) :
    DirectSum.lof K G (fun k ↦ ℒ k) i ⟨v, hv⟩ =
      DirectSum.lof K G (fun k ↦ ℒ k) j ⟨v, hij ▸ hv⟩ := by
  subst hij; rfl

/-- Unified grading on `DeformativeExt κ` placing `L_n, M_n` at `degE n`, `Y_{n + 1/2}` at
`degO n`, and `dfCentral κ z` according to `GZ : G → Submodule K Z`. -/
def extGrading {K Z G : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup Z] [Module K Z]
    {lam mu : K} (κ : DeformativeCocycle K lam mu Z)
    (degE degO : ℤ → G) (GZ : G → Submodule K Z) (g : G) : Submodule K (DeformativeExt κ) where
  carrier := {x | (∀ m : ℤ, degE m ≠ g → x.modeL m = 0 ∧ x.modeM m = 0) ∧
    (∀ m : ℤ, degO m ≠ g → x.modeY m = 0) ∧ x.central ∈ GZ g}
  zero_mem' := ⟨fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ rfl, (GZ g).zero_mem⟩
  add_mem' hx hy := ⟨fun m hm ↦ ⟨by simp [(hx.1 m hm).1, (hy.1 m hm).1],
    by simp [(hx.1 m hm).2, (hy.1 m hm).2]⟩, fun m hm ↦ by simp [hx.2.1 m hm, hy.2.1 m hm],
    (GZ g).add_mem hx.2.2 hy.2.2⟩
  smul_mem' _ _ hx := ⟨fun m hm ↦ ⟨by simp [(hx.1 m hm).1], by simp [(hx.1 m hm).2]⟩,
    fun m hm ↦ by simp [hx.2.1 m hm], (GZ g).smul_mem _ hx.2.2⟩

/-- Membership characterization for `extGrading`. -/
@[simp, grind =] theorem mem_extGrading_iff {K Z G : Type*} [CommRing K] [Algebra ℚ K]
    [AddCommGroup Z] [Module K Z] {lam mu : K} (κ : DeformativeCocycle K lam mu Z)
    (degE degO : ℤ → G) (GZ : G → Submodule K Z) {g : G} {x : DeformativeExt κ} :
    x ∈ extGrading κ degE degO GZ g ↔
      (∀ m : ℤ, degE m ≠ g → x.modeL m = 0 ∧ x.modeM m = 0) ∧
        (∀ m : ℤ, degO m ≠ g → x.modeY m = 0) ∧ x.central ∈ GZ g :=
  Iff.rfl

/-- `dfL κ n` sits in degree `degE n` of `extGrading`. -/
theorem dfL_mem_extGrading {K Z G : Type*} [CommRing K] [Algebra ℚ K]
    [AddCommGroup Z] [Module K Z] {lam mu : K} (κ : DeformativeCocycle K lam mu Z)
    (degE degO : ℤ → G) (GZ : G → Submodule K Z) (n : ℤ) :
    dfL κ n ∈ extGrading κ degE degO GZ (degE n) :=
  ⟨fun m hm ↦ ⟨by rw [dfL_modeL, Finsupp.single_eq_of_ne (fun h ↦ hm (congrArg degE h))],
    by simp⟩, fun _ _ ↦ by simp, by simp [(GZ (degE n)).zero_mem]⟩

/-- `dfM κ n` sits in degree `degE n` of `extGrading`. -/
theorem dfM_mem_extGrading {K Z G : Type*} [CommRing K] [Algebra ℚ K]
    [AddCommGroup Z] [Module K Z] {lam mu : K} (κ : DeformativeCocycle K lam mu Z)
    (degE degO : ℤ → G) (GZ : G → Submodule K Z) (n : ℤ) :
    dfM κ n ∈ extGrading κ degE degO GZ (degE n) :=
  ⟨fun m hm ↦ ⟨by simp,
    by rw [dfM_modeM, Finsupp.single_eq_of_ne (fun h ↦ hm (congrArg degE h))]⟩,
    fun _ _ ↦ by simp, by simp [(GZ (degE n)).zero_mem]⟩

/-- `dfY κ n` sits in degree `degO n` of `extGrading`. -/
theorem dfY_mem_extGrading {K Z G : Type*} [CommRing K] [Algebra ℚ K]
    [AddCommGroup Z] [Module K Z] {lam mu : K} (κ : DeformativeCocycle K lam mu Z)
    (degE degO : ℤ → G) (GZ : G → Submodule K Z) (n : ℤ) :
    dfY κ n ∈ extGrading κ degE degO GZ (degO n) :=
  ⟨fun _ _ ↦ ⟨by simp, by simp⟩,
    fun m hm ↦ by rw [dfY_modeY, Finsupp.single_eq_of_ne (fun h ↦ hm (congrArg degO h))],
    by simp [(GZ (degO n)).zero_mem]⟩

/-- `dfCentral κ z` sits in degree `g` whenever `z ∈ GZ g`. -/
theorem dfCentral_mem_extGrading {K Z G : Type*} [CommRing K] [Algebra ℚ K]
    [AddCommGroup Z] [Module K Z] {lam mu : K} (κ : DeformativeCocycle K lam mu Z)
    (degE degO : ℤ → G) (GZ : G → Submodule K Z) {g : G} {z : Z} (hz : z ∈ GZ g) :
    dfCentral κ z ∈ extGrading κ degE degO GZ g :=
  ⟨fun _ _ ↦ ⟨by simp, by simp⟩, fun _ _ ↦ by simp, by simp [hz]⟩

private theorem coeAddMonoidHom_apply {K G M : Type*} [CommRing K] [AddCommGroup M]
    [Module K M] [DecidableEq G] (ℒ : G → Submodule K M) (y : ⨁ k : G, ℒ k) :
    DirectSum.coeAddMonoidHom ℒ y = DirectSum.coeLinearMap ℒ y := rfl

/-- Canonical embedding of the direct-sum decomposition of `Z` into `⨁ g, extGrading ... g`. -/
noncomputable def centralLift {K Z G : Type*} [CommRing K] [Algebra ℚ K]
    [AddCommGroup Z] [Module K Z] {lam mu : K} (κ : DeformativeCocycle K lam mu Z)
    (degE degO : ℤ → G) (GZ : G → Submodule K Z) [DecidableEq G] :
    (⨁ g : G, GZ g) →ₗ[K] ⨁ g : G, extGrading κ degE degO GZ g :=
  DirectSum.toModule K G (⨁ g : G, extGrading κ degE degO GZ g) fun g ↦
    (DirectSum.lof K G (fun h ↦ extGrading κ degE degO GZ h) g).comp
      ({ toFun := fun (v : GZ g) ↦
           ⟨dfCentral κ v.1, dfCentral_mem_extGrading κ degE degO GZ v.2⟩
         map_add' := fun _ _ ↦ Subtype.ext (dfCentral_add κ _ _)
         map_smul' := fun _ _ ↦ Subtype.ext (dfCentral_smul κ _ _) } :
        GZ g →ₗ[K] extGrading κ degE degO GZ g)

/-- Direct-sum decomposition map associated with `extGrading κ degE degO GZ`. -/
noncomputable def extDecomp {K Z G : Type*} [CommRing K] [Algebra ℚ K]
    [AddCommGroup Z] [Module K Z] {lam mu : K} (κ : DeformativeCocycle K lam mu Z)
    (degE degO : ℤ → G) (GZ : G → Submodule K Z) [DecidableEq G]
    [DirectSum.Decomposition GZ] :
    DeformativeExt κ →ₗ[K] ⨁ g : G, extGrading κ degE degO GZ g where
  toFun x :=
    x.modeL.sum (fun n r ↦ DirectSum.lof K G (fun k ↦ extGrading κ degE degO GZ k) (degE n)
      ⟨r • dfL κ n, (extGrading κ degE degO GZ (degE n)).smul_mem r
        (dfL_mem_extGrading κ degE degO GZ n)⟩) +
    x.modeM.sum (fun n r ↦ DirectSum.lof K G (fun k ↦ extGrading κ degE degO GZ k) (degE n)
      ⟨r • dfM κ n, (extGrading κ degE degO GZ (degE n)).smul_mem r
        (dfM_mem_extGrading κ degE degO GZ n)⟩) +
    x.modeY.sum (fun n r ↦ DirectSum.lof K G (fun k ↦ extGrading κ degE degO GZ k) (degO n)
      ⟨r • dfY κ n, (extGrading κ degE degO GZ (degO n)).smul_mem r
        (dfY_mem_extGrading κ degE degO GZ n)⟩) +
    centralLift κ degE degO GZ (DirectSum.decomposeLinearEquiv GZ x.central)
  map_add' x y := by
    simp only [add_modeL, add_modeM, add_modeY, add_central, map_add]
    have hL : (x.modeL + y.modeL).sum
          (fun n r ↦ DirectSum.lof K G (fun k ↦ extGrading κ degE degO GZ k) (degE n)
            ⟨r • dfL κ n, (extGrading κ degE degO GZ (degE n)).smul_mem r
              (dfL_mem_extGrading κ degE degO GZ n)⟩) =
        x.modeL.sum (fun n r ↦ DirectSum.lof K G (fun k ↦ extGrading κ degE degO GZ k) (degE n)
          ⟨r • dfL κ n, (extGrading κ degE degO GZ (degE n)).smul_mem r
            (dfL_mem_extGrading κ degE degO GZ n)⟩) +
        y.modeL.sum (fun n r ↦ DirectSum.lof K G (fun k ↦ extGrading κ degE degO GZ k) (degE n)
          ⟨r • dfL κ n, (extGrading κ degE degO GZ (degE n)).smul_mem r
            (dfL_mem_extGrading κ degE degO GZ n)⟩) :=
      finsupp_sum_lofElem_add (extGrading κ degE degO GZ) degE (dfL κ)
        (dfL_mem_extGrading κ degE degO GZ) x.modeL y.modeL
    have hM : (x.modeM + y.modeM).sum
          (fun n r ↦ DirectSum.lof K G (fun k ↦ extGrading κ degE degO GZ k) (degE n)
            ⟨r • dfM κ n, (extGrading κ degE degO GZ (degE n)).smul_mem r
              (dfM_mem_extGrading κ degE degO GZ n)⟩) =
        x.modeM.sum (fun n r ↦ DirectSum.lof K G (fun k ↦ extGrading κ degE degO GZ k) (degE n)
          ⟨r • dfM κ n, (extGrading κ degE degO GZ (degE n)).smul_mem r
            (dfM_mem_extGrading κ degE degO GZ n)⟩) +
        y.modeM.sum (fun n r ↦ DirectSum.lof K G (fun k ↦ extGrading κ degE degO GZ k) (degE n)
          ⟨r • dfM κ n, (extGrading κ degE degO GZ (degE n)).smul_mem r
            (dfM_mem_extGrading κ degE degO GZ n)⟩) :=
      finsupp_sum_lofElem_add (extGrading κ degE degO GZ) degE (dfM κ)
        (dfM_mem_extGrading κ degE degO GZ) x.modeM y.modeM
    have hY : (x.modeY + y.modeY).sum
          (fun n r ↦ DirectSum.lof K G (fun k ↦ extGrading κ degE degO GZ k) (degO n)
            ⟨r • dfY κ n, (extGrading κ degE degO GZ (degO n)).smul_mem r
              (dfY_mem_extGrading κ degE degO GZ n)⟩) =
        x.modeY.sum (fun n r ↦ DirectSum.lof K G (fun k ↦ extGrading κ degE degO GZ k) (degO n)
          ⟨r • dfY κ n, (extGrading κ degE degO GZ (degO n)).smul_mem r
            (dfY_mem_extGrading κ degE degO GZ n)⟩) +
        y.modeY.sum (fun n r ↦ DirectSum.lof K G (fun k ↦ extGrading κ degE degO GZ k) (degO n)
          ⟨r • dfY κ n, (extGrading κ degE degO GZ (degO n)).smul_mem r
            (dfY_mem_extGrading κ degE degO GZ n)⟩) :=
      finsupp_sum_lofElem_add (extGrading κ degE degO GZ) degO (dfY κ)
        (dfY_mem_extGrading κ degE degO GZ) x.modeY y.modeY
    rw [hL, hM, hY]; abel
  map_smul' r x := by
    simp only [smul_modeL, smul_modeM, smul_modeY, smul_central, map_smul, RingHom.id_apply]
    have hL : (r • x.modeL).sum
          (fun n s ↦ DirectSum.lof K G (fun k ↦ extGrading κ degE degO GZ k) (degE n)
            ⟨s • dfL κ n, (extGrading κ degE degO GZ (degE n)).smul_mem s
              (dfL_mem_extGrading κ degE degO GZ n)⟩) =
        r • x.modeL.sum (fun n s ↦
          DirectSum.lof K G (fun k ↦ extGrading κ degE degO GZ k) (degE n)
            ⟨s • dfL κ n, (extGrading κ degE degO GZ (degE n)).smul_mem s
              (dfL_mem_extGrading κ degE degO GZ n)⟩) :=
      finsupp_sum_lofElem_smul (extGrading κ degE degO GZ) degE (dfL κ)
        (dfL_mem_extGrading κ degE degO GZ) r x.modeL
    have hM : (r • x.modeM).sum
          (fun n s ↦ DirectSum.lof K G (fun k ↦ extGrading κ degE degO GZ k) (degE n)
            ⟨s • dfM κ n, (extGrading κ degE degO GZ (degE n)).smul_mem s
              (dfM_mem_extGrading κ degE degO GZ n)⟩) =
        r • x.modeM.sum (fun n s ↦
          DirectSum.lof K G (fun k ↦ extGrading κ degE degO GZ k) (degE n)
            ⟨s • dfM κ n, (extGrading κ degE degO GZ (degE n)).smul_mem s
              (dfM_mem_extGrading κ degE degO GZ n)⟩) :=
      finsupp_sum_lofElem_smul (extGrading κ degE degO GZ) degE (dfM κ)
        (dfM_mem_extGrading κ degE degO GZ) r x.modeM
    have hY : (r • x.modeY).sum
          (fun n s ↦ DirectSum.lof K G (fun k ↦ extGrading κ degE degO GZ k) (degO n)
            ⟨s • dfY κ n, (extGrading κ degE degO GZ (degO n)).smul_mem s
              (dfY_mem_extGrading κ degE degO GZ n)⟩) =
        r • x.modeY.sum (fun n s ↦
          DirectSum.lof K G (fun k ↦ extGrading κ degE degO GZ k) (degO n)
            ⟨s • dfY κ n, (extGrading κ degE degO GZ (degO n)).smul_mem s
              (dfY_mem_extGrading κ degE degO GZ n)⟩) :=
      finsupp_sum_lofElem_smul (extGrading κ degE degO GZ) degO (dfY κ)
        (dfY_mem_extGrading κ degE degO GZ) r x.modeY
    rw [hL, hM, hY, smul_add, smul_add, smul_add]

private lemma extDecomp_dfL {K Z G : Type*} [CommRing K] [Algebra ℚ K]
    [AddCommGroup Z] [Module K Z] {lam mu : K} (κ : DeformativeCocycle K lam mu Z)
    (degE degO : ℤ → G) (GZ : G → Submodule K Z) [DecidableEq G]
    [DirectSum.Decomposition GZ] (n : ℤ) :
    extDecomp κ degE degO GZ (dfL κ n) =
      DirectSum.lof K G (fun h ↦ extGrading κ degE degO GZ h) (degE n)
        ⟨dfL κ n, dfL_mem_extGrading κ degE degO GZ n⟩ := by
  change (dfL κ n).modeL.sum
      (fun m r ↦ lofElem _ (degE m) (dfL κ m) (dfL_mem_extGrading κ degE degO GZ m) r) +
    (dfL κ n).modeM.sum
      (fun m r ↦ lofElem _ (degE m) (dfM κ m) (dfM_mem_extGrading κ degE degO GZ m) r) +
    (dfL κ n).modeY.sum
      (fun m r ↦ lofElem _ (degO m) (dfY κ m) (dfY_mem_extGrading κ degE degO GZ m) r) +
    centralLift κ degE degO GZ (DirectSum.decomposeLinearEquiv GZ (dfL κ n).central) = _
  simp [lofElem_zero, lofElem_one]

private lemma extDecomp_dfM {K Z G : Type*} [CommRing K] [Algebra ℚ K]
    [AddCommGroup Z] [Module K Z] {lam mu : K} (κ : DeformativeCocycle K lam mu Z)
    (degE degO : ℤ → G) (GZ : G → Submodule K Z) [DecidableEq G]
    [DirectSum.Decomposition GZ] (n : ℤ) :
    extDecomp κ degE degO GZ (dfM κ n) =
      DirectSum.lof K G (fun h ↦ extGrading κ degE degO GZ h) (degE n)
        ⟨dfM κ n, dfM_mem_extGrading κ degE degO GZ n⟩ := by
  change (dfM κ n).modeL.sum
      (fun m r ↦ lofElem _ (degE m) (dfL κ m) (dfL_mem_extGrading κ degE degO GZ m) r) +
    (dfM κ n).modeM.sum
      (fun m r ↦ lofElem _ (degE m) (dfM κ m) (dfM_mem_extGrading κ degE degO GZ m) r) +
    (dfM κ n).modeY.sum
      (fun m r ↦ lofElem _ (degO m) (dfY κ m) (dfY_mem_extGrading κ degE degO GZ m) r) +
    centralLift κ degE degO GZ (DirectSum.decomposeLinearEquiv GZ (dfM κ n).central) = _
  simp [lofElem_zero, lofElem_one]

private lemma extDecomp_dfY {K Z G : Type*} [CommRing K] [Algebra ℚ K]
    [AddCommGroup Z] [Module K Z] {lam mu : K} (κ : DeformativeCocycle K lam mu Z)
    (degE degO : ℤ → G) (GZ : G → Submodule K Z) [DecidableEq G]
    [DirectSum.Decomposition GZ] (n : ℤ) :
    extDecomp κ degE degO GZ (dfY κ n) =
      DirectSum.lof K G (fun h ↦ extGrading κ degE degO GZ h) (degO n)
        ⟨dfY κ n, dfY_mem_extGrading κ degE degO GZ n⟩ := by
  change (dfY κ n).modeL.sum
      (fun m r ↦ lofElem _ (degE m) (dfL κ m) (dfL_mem_extGrading κ degE degO GZ m) r) +
    (dfY κ n).modeM.sum
      (fun m r ↦ lofElem _ (degE m) (dfM κ m) (dfM_mem_extGrading κ degE degO GZ m) r) +
    (dfY κ n).modeY.sum
      (fun m r ↦ lofElem _ (degO m) (dfY κ m) (dfY_mem_extGrading κ degE degO GZ m) r) +
    centralLift κ degE degO GZ (DirectSum.decomposeLinearEquiv GZ (dfY κ n).central) = _
  simp [lofElem_zero, lofElem_one]

private lemma extDecomp_left_inv {K Z G : Type*} [CommRing K] [Algebra ℚ K]
    [AddCommGroup Z] [Module K Z] {lam mu : K} (κ : DeformativeCocycle K lam mu Z)
    (degE degO : ℤ → G) (GZ : G → Submodule K Z) [DecidableEq G] [DirectSum.Decomposition GZ]
    (x : DeformativeExt κ) :
    DirectSum.coeLinearMap (extGrading κ degE degO GZ) (extDecomp κ degE degO GZ x) = x := by
  suffices h : (DirectSum.coeLinearMap (extGrading κ degE degO GZ)).comp
      (extDecomp κ degE degO GZ) = LinearMap.id from LinearMap.congr_fun h x
  refine linearMap_ext (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_) (fun z ↦ ?_)
  · simp [extDecomp_dfL]
  · simp [extDecomp_dfM]
  · simp [extDecomp_dfY]
  · let dfC : Z →ₗ[K] DeformativeExt κ :=
      { toFun := dfCentral κ
        map_add' := dfCentral_add κ
        map_smul' := dfCentral_smul κ }
    have hc : (DirectSum.coeLinearMap (extGrading κ degE degO GZ)).comp
        (centralLift κ degE degO GZ) = dfC.comp (DirectSum.coeLinearMap GZ) :=
      DirectSum.linearMap_ext K fun g ↦ LinearMap.ext fun ⟨v, _⟩ ↦ by simp [centralLift, dfC]
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    change DirectSum.coeLinearMap (extGrading κ degE degO GZ)
      ((dfCentral κ z).modeL.sum _ + (dfCentral κ z).modeM.sum _ + (dfCentral κ z).modeY.sum _ +
        centralLift κ degE degO GZ (DirectSum.decomposeLinearEquiv GZ (dfCentral κ z).central)) =
      dfCentral κ z
    simp only [dfCentral_modeL, dfCentral_modeM, dfCentral_modeY, dfCentral_central,
      Finsupp.sum_zero_index, zero_add]
    have h1 := LinearMap.congr_fun hc (DirectSum.decomposeLinearEquiv GZ z)
    simp only [LinearMap.comp_apply, DirectSum.decomposeLinearEquiv_apply] at h1 ⊢
    rw [h1]
    exact congrArg (dfCentral κ) (DirectSum.Decomposition.left_inv z)

private lemma extDecomp_right_inv {K Z G : Type*} [CommRing K] [Algebra ℚ K]
    [AddCommGroup Z] [Module K Z] {lam mu : K} (κ : DeformativeCocycle K lam mu Z)
    (degE degO : ℤ → G) (GZ : G → Submodule K Z) [DecidableEq G] [DirectSum.Decomposition GZ]
    (y : ⨁ g : G, extGrading κ degE degO GZ g) :
    extDecomp κ degE degO GZ (DirectSum.coeLinearMap (extGrading κ degE degO GZ) y) = y := by
  suffices h : (extDecomp κ degE degO GZ).comp
      (DirectSum.coeLinearMap (extGrading κ degE degO GZ)) = LinearMap.id from
    LinearMap.congr_fun h y
  refine DirectSum.linearMap_ext K fun g ↦ LinearMap.ext fun ⟨v, hv⟩ ↦ ?_
  simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
  obtain ⟨hvEM, hvO, hvZ⟩ := (mem_extGrading_iff κ degE degO GZ).mp hv
  have hdegL : ∀ n ∈ v.modeL.support, degE n = g := fun n hn ↦
    by_contra fun h ↦ (Finsupp.mem_support_iff.mp hn) (hvEM n h).1
  have hdegM : ∀ n ∈ v.modeM.support, degE n = g := fun n hn ↦
    by_contra fun h ↦ (Finsupp.mem_support_iff.mp hn) (hvEM n h).2
  have hdegY : ∀ n ∈ v.modeY.support, degO n = g := fun n hn ↦
    by_contra fun h ↦ (Finsupp.mem_support_iff.mp hn) (hvO n h)
  have hv_eq := eq_sum_generators v
  conv_lhs => rw [hv_eq]
  simp only [map_add, Finsupp.sum, map_sum, map_smul]
  have hsumL : (∑ n ∈ v.modeL.support, v.modeL n • extDecomp κ degE degO GZ (dfL κ n)) =
      DirectSum.lof K G (fun h ↦ extGrading κ degE degO GZ h) g
        ⟨∑ n ∈ v.modeL.support, v.modeL n • dfL κ n,
          (extGrading κ degE degO GZ g).sum_mem fun n hn ↦
            (extGrading κ degE degO GZ g).smul_mem _
              (hdegL n hn ▸ dfL_mem_extGrading κ degE degO GZ n)⟩ := by
    have h1 : (∑ n ∈ v.modeL.support, v.modeL n • extDecomp κ degE degO GZ (dfL κ n)) =
        ∑ n ∈ v.modeL.support, DirectSum.lof K G (fun h ↦ extGrading κ degE degO GZ h) g
          (if hn : n ∈ v.modeL.support then
            v.modeL n • ⟨dfL κ n, hdegL n hn ▸ dfL_mem_extGrading κ degE degO GZ n⟩
          else 0) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp only [hn, ↓reduceDIte]
      rw [extDecomp_dfL, lof_congr (extGrading κ degE degO GZ) (hdegL n hn) (dfL κ n) _,
        ← map_smul]
    rw [h1, ← map_sum]
    refine congrArg (DirectSum.lof K G (fun h ↦ extGrading κ degE degO GZ h) g) (Subtype.ext ?_)
    rw [Submodule.coe_sum]
    exact Finset.sum_congr rfl fun n hn ↦ by simp [hn]
  have hsumM : (∑ n ∈ v.modeM.support, v.modeM n • extDecomp κ degE degO GZ (dfM κ n)) =
      DirectSum.lof K G (fun h ↦ extGrading κ degE degO GZ h) g
        ⟨∑ n ∈ v.modeM.support, v.modeM n • dfM κ n,
          (extGrading κ degE degO GZ g).sum_mem fun n hn ↦
            (extGrading κ degE degO GZ g).smul_mem _
              (hdegM n hn ▸ dfM_mem_extGrading κ degE degO GZ n)⟩ := by
    have h1 : (∑ n ∈ v.modeM.support, v.modeM n • extDecomp κ degE degO GZ (dfM κ n)) =
        ∑ n ∈ v.modeM.support, DirectSum.lof K G (fun h ↦ extGrading κ degE degO GZ h) g
          (if hn : n ∈ v.modeM.support then
            v.modeM n • ⟨dfM κ n, hdegM n hn ▸ dfM_mem_extGrading κ degE degO GZ n⟩
          else 0) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp only [hn, ↓reduceDIte]
      rw [extDecomp_dfM, lof_congr (extGrading κ degE degO GZ) (hdegM n hn) (dfM κ n) _,
        ← map_smul]
    rw [h1, ← map_sum]
    refine congrArg (DirectSum.lof K G (fun h ↦ extGrading κ degE degO GZ h) g) (Subtype.ext ?_)
    rw [Submodule.coe_sum]
    exact Finset.sum_congr rfl fun n hn ↦ by simp [hn]
  have hsumY : (∑ n ∈ v.modeY.support, v.modeY n • extDecomp κ degE degO GZ (dfY κ n)) =
      DirectSum.lof K G (fun h ↦ extGrading κ degE degO GZ h) g
        ⟨∑ n ∈ v.modeY.support, v.modeY n • dfY κ n,
          (extGrading κ degE degO GZ g).sum_mem fun n hn ↦
            (extGrading κ degE degO GZ g).smul_mem _
              (hdegY n hn ▸ dfY_mem_extGrading κ degE degO GZ n)⟩ := by
    have h1 : (∑ n ∈ v.modeY.support, v.modeY n • extDecomp κ degE degO GZ (dfY κ n)) =
        ∑ n ∈ v.modeY.support, DirectSum.lof K G (fun h ↦ extGrading κ degE degO GZ h) g
          (if hn : n ∈ v.modeY.support then
            v.modeY n • ⟨dfY κ n, hdegY n hn ▸ dfY_mem_extGrading κ degE degO GZ n⟩
          else 0) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp only [hn, ↓reduceDIte]
      rw [extDecomp_dfY, lof_congr (extGrading κ degE degO GZ) (hdegY n hn) (dfY κ n) _,
        ← map_smul]
    rw [h1, ← map_sum]
    refine congrArg (DirectSum.lof K G (fun h ↦ extGrading κ degE degO GZ h) g) (Subtype.ext ?_)
    rw [Submodule.coe_sum]
    exact Finset.sum_congr rfl fun n hn ↦ by simp [hn]
  have hC : extDecomp κ degE degO GZ (dfCentral κ v.central) =
      DirectSum.lof K G (fun h ↦ extGrading κ degE degO GZ h) g
        ⟨dfCentral κ v.central, dfCentral_mem_extGrading κ degE degO GZ hvZ⟩ := by
    change (dfCentral κ v.central).modeL.sum _ + (dfCentral κ v.central).modeM.sum _ +
      (dfCentral κ v.central).modeY.sum _ + centralLift κ degE degO GZ
        (DirectSum.decomposeLinearEquiv GZ (dfCentral κ v.central).central) = _
    simp only [dfCentral_modeL, dfCentral_modeM, dfCentral_modeY, dfCentral_central,
      Finsupp.sum_zero_index, zero_add, DirectSum.decomposeLinearEquiv_apply,
      DirectSum.decompose_of_mem GZ hvZ, ← DirectSum.lof_eq_of K, centralLift,
      DirectSum.toModule_lof, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
  rw [hsumL, hsumM, hsumY, hC, ← map_add, ← map_add, ← map_add]
  refine congrArg (DirectSum.lof K G (fun h ↦ extGrading κ degE degO GZ h) g) (Subtype.ext ?_)
  exact hv_eq.symm

private lemma mem_extGrading_bracket_right {K Z G : Type*} [CommRing K] [Algebra ℚ K]
    [AddCommGroup Z] [Module K Z] {lam mu : K} (κ : DeformativeCocycle K lam mu Z)
    (degE degO : ℤ → G) (GZ : G → Submodule K Z) [AddCommMonoid G] {i j : G}
    (u : DeformativeExt κ)
    (hL : ∀ n : ℤ, degE n = j → ⁅u, dfL κ n⁆ ∈ extGrading κ degE degO GZ (i + j))
    (hM : ∀ n : ℤ, degE n = j → ⁅u, dfM κ n⁆ ∈ extGrading κ degE degO GZ (i + j))
    (hY : ∀ n : ℤ, degO n = j → ⁅u, dfY κ n⁆ ∈ extGrading κ degE degO GZ (i + j))
    {y : DeformativeExt κ} (hy : y ∈ extGrading κ degE degO GZ j) :
    ⁅u, y⁆ ∈ extGrading κ degE degO GZ (i + j) := by
  obtain ⟨hyEM, hyO, _⟩ := (mem_extGrading_iff κ degE degO GZ).mp hy
  let S := extGrading κ degE degO GZ (i + j)
  have huy : ⁅u, y⁆ =
      (y.modeL.sum fun n r ↦ r • ⁅u, dfL κ n⁆) +
        (y.modeM.sum fun n r ↦ r • ⁅u, dfM κ n⁆) +
        y.modeY.sum fun n r ↦ r • ⁅u, dfY κ n⁆ := by
    conv_lhs => rw [eq_sum_generators y]
    simp only [Finsupp.sum, lie_add, lie_sum, lie_smul, df_lie_central_right, add_zero]
  rw [huy, Finsupp.sum, Finsupp.sum, Finsupp.sum]
  refine S.add_mem (S.add_mem (S.sum_mem fun n hn ↦ S.smul_mem _ (hL n ?_))
    (S.sum_mem fun n hn ↦ S.smul_mem _ (hM n ?_)))
    (S.sum_mem fun n hn ↦ S.smul_mem _ (hY n ?_))
  · exact by_contra fun h ↦ (Finsupp.mem_support_iff.mp hn) (hyEM n h).1
  · exact by_contra fun h ↦ (Finsupp.mem_support_iff.mp hn) (hyEM n h).2
  · exact by_contra fun h ↦ (Finsupp.mem_support_iff.mp hn) (hyO n h)

/-- Build a `GradedLieAlgebra` instance on `DeformativeExt κ` for `extGrading κ degE degO GZ`. -/
@[instance_reducible]
noncomputable def extGradedLieAlgebra {K Z G : Type*} [CommRing K] [Algebra ℚ K]
    [AddCommGroup Z] [Module K Z] {lam mu : K} (κ : DeformativeCocycle K lam mu Z)
    (degE degO : ℤ → G) (GZ : G → Submodule K Z) [DecidableEq G] [AddCommMonoid G]
    [DirectSum.Decomposition GZ]
    (hEE : ∀ m n : ℤ, degE (m + n) = degE m + degE n)
    (hEO : ∀ m n : ℤ, degO (m + n) = degE m + degO n)
    (hOO : ∀ m n : ℤ, degE (m + n + 1) = degO m + degO n)
    (hLL : ∀ m n : ℤ, κ.LL m n ∈ GZ (degE m + degE n))
    (hLM : ∀ m n : ℤ, κ.LM m n ∈ GZ (degE m + degE n))
    (hLY : ∀ m n : ℤ, κ.LY m n ∈ GZ (degE m + degO n))
    (hMY : ∀ m n : ℤ, κ.MY m n ∈ GZ (degE m + degO n))
    (hYY : ∀ m n : ℤ, κ.YY m n ∈ GZ (degO m + degO n)) :
    GradedLieAlgebra (extGrading κ degE degO GZ) where
  decompose' := extDecomp κ degE degO GZ
  left_inv x := by
    rw [coeAddMonoidHom_apply]
    exact extDecomp_left_inv κ degE degO GZ x
  right_inv y := by
    exact extDecomp_right_inv κ degE degO GZ y
  bracket_mem {i j x y} hx hy := by
    rw [vadd_eq_add]
    obtain ⟨hxEM, hxO, _⟩ := (mem_extGrading_iff κ degE degO GZ).mp hx
    let S := extGrading κ degE degO GZ (i + j)
    have hxy : ⁅x, y⁆ =
        (x.modeL.sum fun m r ↦ r • ⁅dfL κ m, y⁆) +
          (x.modeM.sum fun m r ↦ r • ⁅dfM κ m, y⁆) +
          x.modeY.sum fun m r ↦ r • ⁅dfY κ m, y⁆ := by
      conv_lhs => rw [eq_sum_generators x]
      simp only [Finsupp.sum, add_lie, sum_lie, smul_lie, df_lie_central_left, add_zero]
    rw [hxy, Finsupp.sum, Finsupp.sum, Finsupp.sum]
    refine S.add_mem (S.add_mem (S.sum_mem fun m hm ↦ S.smul_mem _ ?_)
      (S.sum_mem fun m hm ↦ S.smul_mem _ ?_))
      (S.sum_mem fun m hm ↦ S.smul_mem _ ?_)
    · have hmE : degE m = i := by_contra fun h ↦ (Finsupp.mem_support_iff.mp hm) (hxEM m h).1
      refine mem_extGrading_bracket_right κ degE degO GZ (dfL κ m) (fun n hn ↦ ?_)
        (fun n hn ↦ ?_) (fun n hn ↦ ?_) hy
      · rw [df_lie_L_L]
        refine S.add_mem (S.smul_mem _ ?_) (dfCentral_mem_extGrading _ _ _ _ ?_)
        · change dfL κ (m + n) ∈ extGrading κ degE degO GZ (i + j)
          rw [← (show degE (m + n) = i + j by rw [hEE, hmE, hn])]
          exact dfL_mem_extGrading κ degE degO GZ _
        · rw [← hmE, ← hn]; exact hLL m n
      · rw [df_lie_L_M_alg]
        refine S.add_mem (S.smul_mem _ ?_) (dfCentral_mem_extGrading _ _ _ _ ?_)
        · change dfM κ (m + n) ∈ extGrading κ degE degO GZ (i + j)
          rw [← (show degE (m + n) = i + j by rw [hEE, hmE, hn])]
          exact dfM_mem_extGrading κ degE degO GZ _
        · rw [← hmE, ← hn]; exact hLM m n
      · rw [df_lie_L_Y_alg]
        refine S.add_mem (S.smul_mem _ ?_) (dfCentral_mem_extGrading _ _ _ _ ?_)
        · change dfY κ (m + n) ∈ extGrading κ degE degO GZ (i + j)
          rw [← (show degO (m + n) = i + j by rw [hEO, hmE, hn])]
          exact dfY_mem_extGrading κ degE degO GZ _
        · rw [← hmE, ← hn]; exact hLY m n
    · have hmE : degE m = i := by_contra fun h ↦ (Finsupp.mem_support_iff.mp hm) (hxEM m h).2
      refine mem_extGrading_bracket_right κ degE degO GZ (dfM κ m) (fun n hn ↦ ?_)
        (fun _ _ ↦ by rw [df_lie_M_M]; exact S.zero_mem) (fun n hn ↦ ?_) hy
      · rw [df_lie_M_L_alg]
        refine S.neg_mem (S.add_mem (S.smul_mem _ ?_) (dfCentral_mem_extGrading _ _ _ _ ?_))
        · change dfM κ (n + m) ∈ extGrading κ degE degO GZ (i + j)
          rw [← (show degE (n + m) = i + j by rw [hEE, hmE, hn, add_comm])]
          exact dfM_mem_extGrading κ degE degO GZ _
        · rw [← hmE, ← hn, add_comm]; exact hLM n m
      · rw [df_lie_M_Y]
        exact dfCentral_mem_extGrading _ _ _ _ (by rw [← hmE, ← hn]; exact hMY m n)
    · have hmO : degO m = i := by_contra fun h ↦ (Finsupp.mem_support_iff.mp hm) (hxO m h)
      refine mem_extGrading_bracket_right κ degE degO GZ (dfY κ m) (fun n hn ↦ ?_)
        (fun n hn ↦ ?_) (fun n hn ↦ ?_) hy
      · rw [df_lie_Y_L_alg]
        refine S.neg_mem (S.add_mem (S.smul_mem _ ?_) (dfCentral_mem_extGrading _ _ _ _ ?_))
        · change dfY κ (n + m) ∈ extGrading κ degE degO GZ (i + j)
          rw [← (show degO (n + m) = i + j by rw [hEO, hn, hmO, add_comm])]
          exact dfY_mem_extGrading κ degE degO GZ _
        · rw [← hn, ← hmO, add_comm]; exact hLY n m
      · rw [df_lie_Y_M]
        exact S.neg_mem (dfCentral_mem_extGrading _ _ _ _
          (by rw [← hn, ← hmO, add_comm]; exact hMY n m))
      · rw [df_lie_Y_Y]
        refine S.add_mem (S.smul_mem _ ?_) (dfCentral_mem_extGrading _ _ _ _ ?_)
        · change dfM κ (m + n + 1) ∈ extGrading κ degE degO GZ (i + j)
          rw [← (show degE (m + n + 1) = i + j by rw [hOO, hmO, hn])]
          exact dfM_mem_extGrading κ degE degO GZ _
        · rw [← hmO, ← hn]; exact hYY m n

/-- Scaled `ℤ`-grading on `DeformativeExt κ` (`L_n, M_n` at `2n`, `Y_{n+1/2}` at `2n+1`). -/
abbrev intGrading {K Z : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup Z] [Module K Z]
    {lam mu : K} (κ : DeformativeCocycle K lam mu Z) (GZ : ℤ → Submodule K Z) :
    ℤ → Submodule K (DeformativeExt κ) :=
  extGrading κ (fun n ↦ 2 * n) (fun n ↦ 2 * n + 1) GZ

/-- Build a `GradedLieAlgebra` instance for `intGrading κ GZ`. -/
@[instance_reducible]
noncomputable def intGradedLieAlgebra {K Z : Type*} [CommRing K] [Algebra ℚ K]
    [AddCommGroup Z] [Module K Z] {lam mu : K} (κ : DeformativeCocycle K lam mu Z)
    (GZ : ℤ → Submodule K Z) [DirectSum.Decomposition GZ]
    (hLL : ∀ m n : ℤ, κ.LL m n ∈ GZ (2 * m + 2 * n))
    (hLM : ∀ m n : ℤ, κ.LM m n ∈ GZ (2 * m + 2 * n))
    (hLY : ∀ m n : ℤ, κ.LY m n ∈ GZ (2 * m + (2 * n + 1)))
    (hMY : ∀ m n : ℤ, κ.MY m n ∈ GZ (2 * m + (2 * n + 1)))
    (hYY : ∀ m n : ℤ, κ.YY m n ∈ GZ ((2 * m + 1) + (2 * n + 1))) :
    GradedLieAlgebra (intGrading κ GZ) :=
  extGradedLieAlgebra κ (fun n ↦ 2 * n) (fun n ↦ 2 * n + 1) GZ
    (fun m n ↦ by omega) (fun m n ↦ by omega) (fun m n ↦ by omega) hLL hLM hLY hMY hYY

/-- `ZMod 2`-parity grading on `DeformativeExt κ` (`L_n, M_n` even `0`, `Y_{n+1/2}` odd `1`). -/
abbrev extParityGrading {K Z : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup Z] [Module K Z]
    {lam mu : K} (κ : DeformativeCocycle K lam mu Z) (GZ : ZMod 2 → Submodule K Z) :
    ZMod 2 → Submodule K (DeformativeExt κ) :=
  extGrading κ (fun _ ↦ 0) (fun _ ↦ 1) GZ

/-- Build a `GradedLieAlgebra` instance for `extParityGrading κ GZ`. -/
@[instance_reducible]
noncomputable def extParityGradedLieAlgebra {K Z : Type*} [CommRing K] [Algebra ℚ K]
    [AddCommGroup Z] [Module K Z] {lam mu : K} (κ : DeformativeCocycle K lam mu Z)
    (GZ : ZMod 2 → Submodule K Z) [DirectSum.Decomposition GZ]
    (hLL : ∀ m n : ℤ, κ.LL m n ∈ GZ 0)
    (hLM : ∀ m n : ℤ, κ.LM m n ∈ GZ 0)
    (hLY : ∀ m n : ℤ, κ.LY m n ∈ GZ 1)
    (hMY : ∀ m n : ℤ, κ.MY m n ∈ GZ 1)
    (hYY : ∀ m n : ℤ, κ.YY m n ∈ GZ 0) :
    GradedLieAlgebra (extParityGrading κ GZ) :=
  extGradedLieAlgebra κ (fun _ ↦ 0) (fun _ ↦ 1) GZ
    (fun _ _ ↦ by decide) (fun _ _ ↦ by decide) (fun _ _ ↦ by decide)
    (fun m n ↦ by simpa using hLL m n) (fun m n ↦ by simpa using hLM m n)
    (fun m n ↦ by simpa using hLY m n) (fun m n ↦ by simpa using hMY m n)
    (fun m n ↦ by simpa [show (1 + 1 : ZMod 2) = 0 by decide] using hYY m n)

end ExtGrading

section FiniteGeneration

private lemma inv_smul_eq_of_ne_zero {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {a : K} (ha : a ≠ 0) (v : M) : a⁻¹ • (a • v) = v := by
  rw [smul_smul, inv_mul_cancel₀ ha, one_smul]

/-- Every `DeformativeExt κ` over a characteristic-zero field `K` whose central module `Z` is
finitely spanned is finitely generated as a `K`-Lie algebra. -/
theorem exists_finset_lieSpan_eq_top {K Z : Type*} [Field K] [CharZero K]
    [AddCommGroup Z] [Module K Z] {lam mu : K} (κ : DeformativeCocycle K lam mu Z)
    (SZ : Finset Z) (hSZ : Submodule.span K (SZ : Set Z) = ⊤) :
    ∃ S : Finset (DeformativeExt κ),
      LieSubalgebra.lieSpan K (DeformativeExt κ) (S : Set (DeformativeExt κ)) = ⊤ := by
  classical
  let badRoot : K → Finset ℤ := fun c ↦
    if h : ∃ n : ℤ, (n : K) + c = 0 then {Classical.choose h} else ∅
  have hnotRoot : ∀ {c : K} {n : ℤ}, n ∉ badRoot c → (n : K) + c ≠ 0 := by
    intro c n hn heq
    have hex : ∃ m : ℤ, (m : K) + c = 0 := ⟨n, heq⟩
    simp only [badRoot, hex, ↓reduceDIte, Finset.mem_singleton] at hn
    exact hn <| Int.cast_injective
      (add_right_cancel ((Classical.choose_spec hex).trans heq.symm)).symm
  let badM : Finset ℤ :=
    ({0} : Finset ℤ) ∪ badRoot (-1 - lam + 2 * mu) ∪ badRoot (1 + lam + 2 * mu)
  let badY : Finset ℤ :=
    ({0} : Finset ℤ) ∪ badRoot (-1 + (2 : K)⁻¹ - (lam + 1) * (2 : K)⁻¹ + mu) ∪
      badRoot (1 + (2 : K)⁻¹ + (lam + 1) * (2 : K)⁻¹ + mu)
  let S : Finset (DeformativeExt κ) :=
    {dfL κ (-2), dfL κ (-1), dfL κ 1, dfL κ 2} ∪
      badM.image (dfM κ) ∪ badY.image (dfY κ) ∪ SZ.image (dfCentral κ)
  refine ⟨S, ?_⟩
  set L := LieSubalgebra.lieSpan K (DeformativeExt κ) (S : Set (DeformativeExt κ))
  have hLm1 : dfL κ (-1) ∈ L := LieSubalgebra.subset_lieSpan (by simp [S])
  have hL1 : dfL κ 1 ∈ L := LieSubalgebra.subset_lieSpan (by simp [S])
  have hL2 : dfL κ 2 ∈ L := LieSubalgebra.subset_lieSpan (by simp [S])
  have hLm2 : dfL κ (-2) ∈ L := LieSubalgebra.subset_lieSpan (by simp [S])
  have hC_all : ∀ z : Z, dfCentral κ z ∈ L := by
    intro z
    have hz : z ∈ Submodule.span K (SZ : Set Z) := hSZ ▸ Submodule.mem_top
    refine Submodule.span_induction (fun w hw ↦ LieSubalgebra.subset_lieSpan ?_)
      (by rw [dfCentral_zero]; exact L.zero_mem)
      (fun u v _ _ hu hv ↦ by rw [dfCentral_add]; exact L.add_mem hu hv)
      (fun r u _ hu ↦ by rw [dfCentral_smul]; exact L.smul_mem r hu) hz
    simp only [S, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image]
    right; exact ⟨w, hw, rfl⟩
  have hL0 : dfL κ 0 ∈ L := by
    have hbr : ⁅dfL κ (-1), dfL κ 1⁆ - dfCentral κ (κ.LL (-1) 1) = (2 : K) • dfL κ 0 := by
      rw [df_lie_L_L]
      simp [show (-1 : ℤ) + 1 = 0 by omega]
    rw [← inv_smul_eq_of_ne_zero (two_ne_zero : (2 : K) ≠ 0) (dfL κ 0), ← hbr]
    exact L.smul_mem _ (L.sub_mem (L.lie_mem hLm1 hL1) (hC_all _))
  have hL_pos : ∀ k : ℕ, dfL κ ((k : ℤ) + 1) ∈ L := fun k ↦ by
    induction k with
    | zero => simpa using hL1
    | succ k ih =>
      cases k with
      | zero => simpa using hL2
      | succ m =>
        have hne : (((m : ℤ) + 2 - 1 : ℤ) : K) ≠ 0 := by
          exact_mod_cast (by omega : (m : ℤ) + 2 - 1 ≠ 0)
        have hbr : ⁅dfL κ 1, dfL κ ((m : ℤ) + 2)⁆ - dfCentral κ (κ.LL 1 ((m : ℤ) + 2)) =
            (((m : ℤ) + 2 - 1 : ℤ) : K) • dfL κ ((m : ℤ) + 3) := by
          rw [df_lie_L_L, show (1 : ℤ) + ((m : ℤ) + 2) = (m : ℤ) + 3 by omega]; abel
        rw [show ((m + 1 + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 3 by push_cast; omega]
        rw [← inv_smul_eq_of_ne_zero hne (dfL κ ((m : ℤ) + 3)), ← hbr]
        exact L.smul_mem _ (L.sub_mem (L.lie_mem hL1 (by simpa [add_assoc] using ih)) (hC_all _))
  have hL_neg : ∀ k : ℕ, dfL κ (-((k : ℤ) + 1)) ∈ L := fun k ↦ by
    induction k with
    | zero => simpa using hLm1
    | succ k ih =>
      cases k with
      | zero => simpa using hLm2
      | succ m =>
        have hne : ((-((m : ℤ) + 2) - (-1) : ℤ) : K) ≠ 0 := by
          exact_mod_cast (by omega : -((m : ℤ) + 2) - (-1) ≠ 0)
        have hbr : ⁅dfL κ (-1), dfL κ (-((m : ℤ) + 2))⁆ -
              dfCentral κ (κ.LL (-1) (-((m : ℤ) + 2))) =
            ((-((m : ℤ) + 2) - (-1) : ℤ) : K) • dfL κ (-((m : ℤ) + 3)) := by
          rw [df_lie_L_L, show (-1 : ℤ) + -((m : ℤ) + 2) = -((m : ℤ) + 3) by omega]; abel
        rw [show -(((m + 1 + 1 : ℕ) : ℤ) + 1) = -((m : ℤ) + 3) by push_cast; omega]
        rw [← inv_smul_eq_of_ne_zero hne (dfL κ (-((m : ℤ) + 3))), ← hbr]
        exact L.smul_mem _ (L.sub_mem (L.lie_mem hLm1 (by
          simpa [neg_add, add_assoc] using ih)) (hC_all _))
  have hL_all : ∀ n : ℤ, dfL κ n ∈ L := fun n ↦ by
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · rw [show n = -(((-n - 1).toNat : ℤ) + 1) by omega]; exact hL_neg _
    · exact hL0
    · rw [show n = (((n - 1).toNat : ℤ) + 1) by omega]; exact hL_pos _
  have hM0 : dfM κ 0 ∈ L := LieSubalgebra.subset_lieSpan (by
    simp only [S, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image]
    left; left; right; exact ⟨0, by simp [badM], rfl⟩)
  have hM_pos : ∀ k : ℕ, dfM κ (k : ℤ) ∈ L := fun k ↦ by
    induction k with
    | zero => simpa using hM0
    | succ k ih =>
      by_cases hmem : ((k : ℤ) + 1) ∈ badM
      · exact LieSubalgebra.subset_lieSpan (by
          simp only [S, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image]
          left; left; right; exact ⟨_, by simpa [add_comm, add_assoc] using hmem, rfl⟩)
      · have hnr : ((k : ℤ) + 1) ∉ badRoot (-1 - lam + 2 * mu) :=
          fun h ↦ hmem (Finset.mem_union_left _ (Finset.mem_union_right _ h))
        have hne : (((k : ℤ) + 1 : ℤ) : K) + (-1 - lam + 2 * mu) ≠ 0 := hnotRoot hnr
        have hbr : ⁅dfL κ 1, dfM κ (k : ℤ)⁆ - dfCentral κ (κ.LM 1 (k : ℤ)) =
            ((((k : ℤ) + 1 : ℤ) : K) + (-1 - lam + 2 * mu)) • dfM κ ((k : ℤ) + 1) := by
          rw [df_lie_L_M, show (1 : ℤ) + (k : ℤ) = (k : ℤ) + 1 by omega, add_sub_cancel_right]
          congr 1; push_cast; ring
        rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; omega]
        rw [← inv_smul_eq_of_ne_zero hne (dfM κ ((k : ℤ) + 1)), ← hbr]
        exact L.smul_mem _ (L.sub_mem (L.lie_mem (hL_all 1) ih) (hC_all _))
  have hM_neg : ∀ k : ℕ, dfM κ (-(k : ℤ)) ∈ L := fun k ↦ by
    induction k with
    | zero => simpa using hM0
    | succ k ih =>
      by_cases hmem : -((k : ℤ) + 1) ∈ badM
      · exact LieSubalgebra.subset_lieSpan (by
          simp only [S, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image]
          left; left; right
          exact ⟨_, by simpa [neg_add] using hmem, rfl⟩)
      · have hnr : -((k : ℤ) + 1) ∉ badRoot (1 + lam + 2 * mu) :=
          fun h ↦ hmem (Finset.mem_union_right _ h)
        have hne : ((-((k : ℤ) + 1) : ℤ) : K) + (1 + lam + 2 * mu) ≠ 0 := hnotRoot hnr
        have hbr : ⁅dfL κ (-1), dfM κ (-(k : ℤ))⁆ - dfCentral κ (κ.LM (-1) (-(k : ℤ))) =
            (((-((k : ℤ) + 1) : ℤ) : K) + (1 + lam + 2 * mu)) • dfM κ (-((k : ℤ) + 1)) := by
          rw [df_lie_L_M, show (-1 : ℤ) + -(k : ℤ) = -((k : ℤ) + 1) by omega, add_sub_cancel_right]
          congr 1; push_cast; ring
        rw [show -((k + 1 : ℕ) : ℤ) = -((k : ℤ) + 1) by push_cast; omega]
        rw [← inv_smul_eq_of_ne_zero hne (dfM κ (-((k : ℤ) + 1))), ← hbr]
        exact L.smul_mem _ (L.sub_mem (L.lie_mem (hL_all (-1)) ih) (hC_all _))
  have hM_all : ∀ n : ℤ, dfM κ n ∈ L := fun n ↦ by
    rcases le_or_gt 0 n with hn | hn
    · rw [← Int.toNat_of_nonneg hn]; exact hM_pos _
    · rw [show n = -(((-n).toNat : ℤ)) by omega]; exact hM_neg _
  have hY0 : dfY κ 0 ∈ L := LieSubalgebra.subset_lieSpan (by
    simp only [S, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image]
    left; right; exact ⟨0, by simp [badY], rfl⟩)
  have hY_pos : ∀ k : ℕ, dfY κ (k : ℤ) ∈ L := fun k ↦ by
    induction k with
    | zero => simpa using hY0
    | succ k ih =>
      by_cases hmem : ((k : ℤ) + 1) ∈ badY
      · exact LieSubalgebra.subset_lieSpan (by
          simp only [S, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image]
          left; right; exact ⟨_, by simpa [add_comm, add_assoc] using hmem, rfl⟩)
      · have hnr : ((k : ℤ) + 1) ∉ badRoot (-1 + (2 : K)⁻¹ - (lam + 1) * (2 : K)⁻¹ + mu) :=
          fun h ↦ hmem (Finset.mem_union_left _ (Finset.mem_union_right _ h))
        have hne : (((k : ℤ) + 1 : ℤ) : K) + (-1 + (2 : K)⁻¹ - (lam + 1) * (2 : K)⁻¹ + mu) ≠ 0 :=
          hnotRoot hnr
        have hbr : ⁅dfL κ 1, dfY κ (k : ℤ)⁆ - dfCentral κ (κ.LY 1 (k : ℤ)) =
            ((((k : ℤ) + 1 : ℤ) : K) + (-1 + (2 : K)⁻¹ - (lam + 1) * (2 : K)⁻¹ + mu)) •
              dfY κ ((k : ℤ) + 1) := by
          rw [df_lie_L_Y, show (1 : ℤ) + (k : ℤ) = (k : ℤ) + 1 by omega, add_sub_cancel_right]
          congr 1; push_cast; ring
        rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; omega]
        rw [← inv_smul_eq_of_ne_zero hne (dfY κ ((k : ℤ) + 1)), ← hbr]
        exact L.smul_mem _ (L.sub_mem (L.lie_mem (hL_all 1) ih) (hC_all _))
  have hY_neg : ∀ k : ℕ, dfY κ (-(k : ℤ)) ∈ L := fun k ↦ by
    induction k with
    | zero => simpa using hY0
    | succ k ih =>
      by_cases hmem : -((k : ℤ) + 1) ∈ badY
      · exact LieSubalgebra.subset_lieSpan (by
          simp only [S, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image]
          left; right
          exact ⟨_, by simpa [neg_add] using hmem, rfl⟩)
      · have hnr : -((k : ℤ) + 1) ∉ badRoot (1 + (2 : K)⁻¹ + (lam + 1) * (2 : K)⁻¹ + mu) :=
          fun h ↦ hmem (Finset.mem_union_right _ h)
        have hne : ((-((k : ℤ) + 1) : ℤ) : K) + (1 + (2 : K)⁻¹ + (lam + 1) * (2 : K)⁻¹ + mu) ≠ 0 :=
          hnotRoot hnr
        have hbr : ⁅dfL κ (-1), dfY κ (-(k : ℤ))⁆ - dfCentral κ (κ.LY (-1) (-(k : ℤ))) =
            (((-((k : ℤ) + 1) : ℤ) : K) + (1 + (2 : K)⁻¹ + (lam + 1) * (2 : K)⁻¹ + mu)) •
              dfY κ (-((k : ℤ) + 1)) := by
          rw [df_lie_L_Y, show (-1 : ℤ) + -(k : ℤ) = -((k : ℤ) + 1) by omega, add_sub_cancel_right]
          congr 1; push_cast; ring
        rw [show -((k + 1 : ℕ) : ℤ) = -((k : ℤ) + 1) by push_cast; omega]
        rw [← inv_smul_eq_of_ne_zero hne (dfY κ (-((k : ℤ) + 1))), ← hbr]
        exact L.smul_mem _ (L.sub_mem (L.lie_mem (hL_all (-1)) ih) (hC_all _))
  have hY_all : ∀ n : ℤ, dfY κ n ∈ L := fun n ↦ by
    rcases le_or_gt 0 n with hn | hn
    · rw [← Int.toNat_of_nonneg hn]; exact hY_pos _
    · rw [show n = -(((-n).toNat : ℤ)) by omega]; exact hY_neg _
  rw [eq_top_iff]; intro x _
  rw [eq_sum_generators x, Finsupp.sum, Finsupp.sum, Finsupp.sum]
  exact L.add_mem (L.add_mem (L.add_mem
    (sum_mem fun n _ ↦ L.smul_mem _ (hL_all n)) (sum_mem fun n _ ↦ L.smul_mem _ (hM_all n)))
    (sum_mem fun n _ ↦ L.smul_mem _ (hY_all n))) (hC_all x.central)

end FiniteGeneration

end Papers.arxiv_2408_14160
