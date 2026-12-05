module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshiyuki Abe, "Harada's conjecture II and
   Gramian determinants", arXiv:2408.16242 (v1), https://arxiv.org/abs/2408.16242. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_16242.CentralBasis

import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Section 4.1: Generalized Harada Invariants for Finite Abelian Groups

This module formalizes Section 4.1 (Proposition 4.1, `\label{abel}`, and equation `(4.1)`,
`\label{eqn4-111}`) of Toshiyuki Abe, *Harada's conjecture II and Gramian determinants*
(`arXiv:2408.16242v1`).

For any finite commutative group $A$, any subgroup $Z \le A$, and any multiplicative character
$\phi : Z \to^* \mathbb{C}^\times$, every $Z$-orbit in $\mathrm{Conj}(A)$ has trivial stabilizer,
the Gramian matrix of $\mathcal{B}(A)_\phi$ (with respect to a normalized section
$s : A / Z \to A$) is diagonal with diagonal entries $|A / Z|$, and consequently
$\gamma_\phi(A) = |A / Z|^{|A / Z|} = c_\phi(A)$ and $\mu_\phi(A) = 1$.

## Main declarations

* `Papers.«arxiv-2408.16242».orbitAnnZ_eq_bot_of_isMulCommutative`:
  every $Z$-orbit in $\mathrm{Conj}(A)$ has trivial stabilizer $\mathrm{Ann}_Z(q) = \bot$.
* `Papers.«arxiv-2408.16242».orbitIndexCard_bot_of_isMulCommutative` and
  `Papers.«arxiv-2408.16242».orbitIndexCard_eq_zero_of_ne_bot_of_isMulCommutative`:
  $|I(A : Z)_{\{1\}}| = |A / Z|$ and $|I(A : Z)_N| = 0$ for $N \neq \bot$.
* `Papers.«arxiv-2408.16242».gammaPhi_of_isMulCommutative`:
  equation `(4.1)` (`\label{eqn4-111}`), $\gamma_\phi(A) = |A / Z|^{|A / Z|}$.
* `Papers.«arxiv-2408.16242».cPhi_of_isMulCommutative`:
  $c_\phi(A) = |A / Z|^{|A / Z|}$.
* `Papers.«arxiv-2408.16242».muPhi_of_isMulCommutative`:
  Proposition 4.1 (`\label{abel}`), $\mu_\phi(A) = 1$.

## Source correspondence

* `main.tex` (`arXiv:2408.16242v1`), Section 4.1 (lines 1306–1348):
  * Proposition 4.1 (`\label{abel}`): `muPhi_of_isMulCommutative`.
  * Equation `(4.1)` (`\label{eqn4-111}`): `gammaPhi_of_isMulCommutative`.
-/

public section

namespace Papers.arxiv_2408_16242

open scoped BigOperators Matrix

universe u

section Abelian

variable {A : Type u} [Group A] [IsMulCommutative A]

private theorem mul_comm_A (a b : A) : a * b = b * a :=
  IsMulCommutative.is_comm.comm a b

private theorem isConj_iff_eq_of_isMulCommutative (a b : A) : IsConj a b ↔ a = b := by
  rw [isConj_iff]
  constructor
  · rintro ⟨u, hu⟩
    rw [mul_comm_A u a, mul_assoc, mul_inv_cancel, mul_one] at hu
    exact hu
  · rintro rfl
    exact ⟨1, by simp⟩

private theorem conjClasses_mk_inj_of_isMulCommutative :
    Function.Injective (ConjClasses.mk : A → ConjClasses A) := by
  intro a b hab
  exact (isConj_iff_eq_of_isMulCommutative a b).mp (ConjClasses.mk_eq_mk_iff_isConj.mp hab)

private theorem isMulCommutative_quot (Z : Subgroup A) [Z.Normal] :
    IsMulCommutative (A ⧸ Z) :=
  ⟨⟨fun u v ↦ by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective Z u
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective Z v
    rw [← map_mul, ← map_mul, mul_comm_A a b]⟩⟩

private theorem conjClasses_mk_quot_inj (Z : Subgroup A) [Z.Normal] :
    Function.Injective (ConjClasses.mk : (A ⧸ Z) → ConjClasses (A ⧸ Z)) := by
  let _ : IsMulCommutative (A ⧸ Z) := isMulCommutative_quot Z
  exact conjClasses_mk_inj_of_isMulCommutative

/-- Equivalence `A ⧸ Z ≃ ConjClasses (A ⧸ Z)` sending each coset to its singleton conjugacy
class. -/
private noncomputable def quotEquivConjClasses (Z : Subgroup A) [Z.Normal] :
    (A ⧸ Z) ≃ ConjClasses (A ⧸ Z) :=
  Equiv.ofBijective ConjClasses.mk ⟨conjClasses_mk_quot_inj Z, ConjClasses.exists_rep⟩

@[simp]
private theorem quotEquivConjClasses_apply (Z : Subgroup A) [Z.Normal] (u : A ⧸ Z) :
    quotEquivConjClasses Z u = ConjClasses.mk u :=
  (rfl)

/-- Every subgroup of a commutative group is central. -/
theorem le_center_of_isMulCommutative (Z : Subgroup A) : Z ≤ Subgroup.center A := by
  intro z _
  rw [Subgroup.mem_center_iff]
  intro a
  exact mul_comm_A a z

/-- For a commutative group `A` and any subgroup `Z ≤ Z(A)`, every `Z`-orbit in `Conj(A)` has
trivial stabilizer: `Ann_Z(q) = ⊥`. -/
@[simp]
theorem orbitAnnZ_eq_bot_of_isMulCommutative {Z : Subgroup A} [Z.Normal]
    (hZ : Z ≤ Subgroup.center A) (q : ConjClasses (A ⧸ Z)) :
    orbitAnnZ hZ q = ⊥ := by
  obtain ⟨u, rfl⟩ := ConjClasses.exists_rep q
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective Z u
  rw [← ConjClasses.map_mk, orbitAnnZ_map_mk]
  ext z
  simp only [mem_annZ_iff, zMulClass_mk, ConjClasses.mk_eq_mk_iff_isConj,
    isConj_iff_eq_of_isMulCommutative, mul_eq_right, Subgroup.mem_bot]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ Z.one_mem, h⟩⟩

/-- For a commutative group `A` and subgroup `Z ≤ Z(A)`, `|I(A : Z)_{1}| = |A / Z|`. -/
theorem orbitIndexCard_bot_of_isMulCommutative {Z : Subgroup A} [Z.Normal]
    (hZ : Z ≤ Subgroup.center A) :
    orbitIndexCard hZ ⊥ = Nat.card (A ⧸ Z) := by
  rw [orbitIndexCard_def]
  let e : {q : ConjClasses (A ⧸ Z) // orbitAnnZ hZ q = ⊥} ≃ (A ⧸ Z) :=
    { toFun := fun q ↦ (quotEquivConjClasses Z).symm q.1
      invFun := fun u ↦ ⟨quotEquivConjClasses Z u, orbitAnnZ_eq_bot_of_isMulCommutative hZ _⟩
      left_inv := fun q ↦ Subtype.ext ((quotEquivConjClasses Z).apply_symm_apply q.1)
      right_inv := fun u ↦ (quotEquivConjClasses Z).symm_apply_apply u }
  exact Nat.card_congr e

/-- For a commutative group `A` and nontrivial subgroup `N ≠ ⊥`, `|I(A : Z)_N| = 0`. -/
theorem orbitIndexCard_eq_zero_of_ne_bot_of_isMulCommutative {Z : Subgroup A} [Z.Normal]
    (hZ : Z ≤ Subgroup.center A) {N : Subgroup A} (hN : N ≠ ⊥) :
    orbitIndexCard hZ N = 0 := by
  rw [orbitIndexCard_def]
  have : IsEmpty {q : ConjClasses (A ⧸ Z) // orbitAnnZ hZ q = N} :=
    ⟨fun q ↦ hN ((orbitAnnZ_eq_bot_of_isMulCommutative hZ q.1).symm.trans q.2).symm⟩
  exact Nat.card_eq_zero.mpr (Or.inl this)

private theorem classSumCenter_mk_of_isMulCommutative [Fintype A] [DecidableEq A] (a : A) :
    (TauCeti.classSumCenter (k := ℂ) (ConjClasses.mk a) : MonoidAlgebra ℂ A) =
      MonoidAlgebra.of ℂ A a := by
  ext x
  rw [TauCeti.classSumCenter_coe, TauCeti.classSum_coeff, MonoidAlgebra.of_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hiff : ConjClasses.mk x = ConjClasses.mk a ↔ a = x := by
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff_eq_of_isMulCommutative, eq_comm]
  simp only [hiff]

private theorem classSumCenter_mk_mul_of_isMulCommutative [Fintype A] [DecidableEq A] (a b : A) :
    TauCeti.classSumCenter (k := ℂ) (ConjClasses.mk a) *
        TauCeti.classSumCenter (k := ℂ) (ConjClasses.mk b) =
      TauCeti.classSumCenter (k := ℂ) (ConjClasses.mk (a * b)) := by
  apply Subtype.ext
  rw [MulMemClass.coe_mul, classSumCenter_mk_of_isMulCommutative,
    classSumCenter_mk_of_isMulCommutative, classSumCenter_mk_of_isMulCommutative, map_mul]

/-- For any finite commutative group `A`, subgroup `Z ≤ Z(A)`, and character `φ : Z →* ℂˣ`,
`γ_φ(A) = |A / Z|^{|A / Z|}`. -/
theorem gammaPhi_of_isMulCommutative [Finite A] {Z : Subgroup A} [Z.Normal]
    (hZ : Z ≤ Subgroup.center A) (φ : Z →* ℂˣ) :
    gammaPhi hZ φ = (Nat.card (A ⧸ Z) : ℝ) ^ Nat.card (A ⧸ Z) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype (A ⧸ Z) := Fintype.ofFinite (A ⧸ Z)
  let _ : Fintype {q : ConjClasses (A ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ} :=
    Fintype.ofFinite _
  -- Choose a section `s : A ⧸ Z → A` with `s 1 = 1`.
  have hsurj : ∀ u : A ⧸ Z, ∃ a : A, QuotientGroup.mk' Z a = u :=
    fun u ↦ QuotientGroup.mk'_surjective Z u
  let s : A ⧸ Z → A := fun u ↦ if u = 1 then 1 else (hsurj u).choose
  have hs_mk : ∀ u : A ⧸ Z, QuotientGroup.mk' Z (s u) = u := fun u ↦ by
    dsimp only [s]
    split_ifs with hu
    · subst hu; exact map_one _
    · exact (hsurj u).choose_spec
  have hs_one : s 1 = 1 := by simp [s]
  -- Define the 2-cocycle `α(u, v) = s u * s v * (s (u * v))⁻¹ ∈ Z`.
  have hα_mem : ∀ u v : A ⧸ Z, s u * s v * (s (u * v))⁻¹ ∈ Z := fun u v ↦ by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' Z (s u * s v * (s (u * v))⁻¹) = 1
    rw [map_mul, map_mul, map_inv, hs_mk, hs_mk, hs_mk, mul_inv_cancel]
  let α : A ⧸ Z → A ⧸ Z → Z := fun u v ↦ ⟨s u * s v * (s (u * v))⁻¹, hα_mem u v⟩
  -- Orbit representatives `rep q := ConjClasses.mk (s (e⁻¹ q))`.
  let rep : ConjClasses (A ⧸ Z) → ConjClasses A :=
    fun q ↦ ConjClasses.mk (s ((quotEquivConjClasses Z).symm q))
  have hrep : ∀ q : ConjClasses (A ⧸ Z), ConjClasses.map (QuotientGroup.mk' Z) (rep q) = q := by
    intro q
    dsimp only [rep]
    rw [ConjClasses.map_mk, hs_mk, ← quotEquivConjClasses_apply,
      (quotEquivConjClasses Z).apply_symm_apply]
  -- Index equivalence `A ⧸ Z ≃ {q // orbitAnnZ hZ q ≤ centralKer hZ φ}`.
  let eIdx : (A ⧸ Z) ≃ {q : ConjClasses (A ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ} :=
    { toFun := fun u ↦ ⟨quotEquivConjClasses Z u, by
        rw [orbitAnnZ_eq_bot_of_isMulCommutative]; exact bot_le⟩
      invFun := fun q ↦ (quotEquivConjClasses Z).symm q.1
      left_inv := fun u ↦ (quotEquivConjClasses Z).symm_apply_apply u
      right_inv := fun q ↦ Subtype.ext ((quotEquivConjClasses Z).apply_symm_apply q.1) }
  -- Basis vectors `v u = e_φ [s u]`.
  let v : (A ⧸ Z) → Subalgebra.center ℂ (MonoidAlgebra ℂ A) :=
    fun u ↦ centralIdempotent hZ φ * TauCeti.classSumCenter (k := ℂ) (ConjClasses.mk (s u))
  have hv_eq : ∀ u : A ⧸ Z, phiBasisVec hZ φ rep (eIdx u) = v u := fun u ↦ by
    simp only [phiBasisVec_apply, rep, eIdx, Equiv.coe_fn_mk, Equiv.symm_apply_apply, v]
  -- Multiplication rule: `e_φ [s u] * e_φ [s w] = φ(α u w) • e_φ [s (u * w)]`.
  have hv_mul : ∀ u w : A ⧸ Z, v u * v w = (φ (α u w) : ℂ) • v (u * w) := fun u w ↦ by
    have hsw : s u * s w = (α u w : A) * s (u * w) := by
      change s u * s w = (s u * s w * (s (u * w))⁻¹) * s (u * w)
      group
    dsimp only [v]
    calc
      (centralIdempotent hZ φ * TauCeti.classSumCenter (k := ℂ) (ConjClasses.mk (s u))) *
          (centralIdempotent hZ φ * TauCeti.classSumCenter (k := ℂ) (ConjClasses.mk (s w)))
          = (centralIdempotent hZ φ * centralIdempotent hZ φ) *
              (TauCeti.classSumCenter (k := ℂ) (ConjClasses.mk (s u)) *
                TauCeti.classSumCenter (k := ℂ) (ConjClasses.mk (s w))) := by ring
      _ = centralIdempotent hZ φ *
            TauCeti.classSumCenter (k := ℂ) (ConjClasses.mk (s u * s w)) := by
          rw [centralIdempotent_mul_self, classSumCenter_mk_mul_of_isMulCommutative]
      _ = centralIdempotent hZ φ *
            TauCeti.classSumCenter (k := ℂ)
              (zMulClass hZ (α u w) (ConjClasses.mk (s (u * w)))) := by
          rw [zMulClass_mk, ← hsw]
      _ = (φ (α u w) : ℂ) •
            (centralIdempotent hZ φ *
              TauCeti.classSumCenter (k := ℂ) (ConjClasses.mk (s (u * w)))) :=
          centralIdempotent_mul_classSumCenter_zMulClass hZ φ (α u w) _
  -- Build a `ℂ`-basis `b` of `phiIdeal hZ φ` indexed by `A ⧸ Z` with `b u = v u`.
  have hv_mem : ∀ u : A ⧸ Z, v u ∈ phiIdeal hZ φ := fun u ↦
    centralIdempotent_mul_mem_phiIdeal hZ φ _
  have hrep_z : ∀ q : ConjClasses (A ⧸ Z), ∃ z : Z, zMulClass hZ z (orbitRep hZ q) = rep q :=
    fun q ↦ (map_mk_eq_iff_exists_zMulClass hZ (orbitRep hZ q) (rep q)).mp
      ((map_mk_orbitRep hZ q).trans (hrep q).symm)
  choose zf hzf using hrep_z
  let b : Module.Basis (A ⧸ Z) ℂ (phiIdeal hZ φ) :=
    ((phiBasis hZ φ).reindex eIdx.symm).unitsSMul (fun u ↦ φ (zf (eIdx u).1))
  have hb_apply : ∀ u : A ⧸ Z, (b u : Subalgebra.center ℂ (MonoidAlgebra ℂ A)) = v u := fun u ↦ by
    simp only [b, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
      Units.smul_def, SetLike.val_smul, phiBasis_apply]
    rw [← hv_eq u, phiBasisVec_apply, phiBasisVec_apply,
      ← centralIdempotent_mul_classSumCenter_zMulClass, hzf (eIdx u).1]
  -- Trace on `phiIdeal`: `tr (e_φ [s u]) = δ_{u, 1} * |A / Z|`.
  have htr : ∀ u : A ⧸ Z,
      LinearMap.trace ℂ (Subalgebra.center ℂ (MonoidAlgebra ℂ A)) (Algebra.lmul ℂ _ (v u)) =
        if u = 1 then (Nat.card (A ⧸ Z) : ℂ) else 0 := fun u ↦ by
    rw [trace_lmul_of_basis_phiIdeal hZ φ b (hv_mem u)]
    have hterm : ∀ w : A ⧸ Z,
        b.repr ⟨v u * (b w).1, mul_mem_phiIdeal_left hZ φ (hv_mem u) (b w).1⟩ w =
          if u = 1 then 1 else 0 := fun w ↦ by
      have helem : (⟨v u * (b w).1, mul_mem_phiIdeal_left hZ φ (hv_mem u) (b w).1⟩ :
          phiIdeal hZ φ) = (φ (α u w) : ℂ) • b (u * w) := by
        apply Subtype.ext
        change v u * (b w).1 = (φ (α u w) : ℂ) • (b (u * w)).1
        rw [hb_apply, hb_apply, hv_mul]
      rw [helem, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
        smul_eq_mul]
      by_cases hu : u = 1
      · subst hu
        have hα1 : α 1 w = 1 := by
          apply Subtype.ext
          change s 1 * s w * (s (1 * w))⁻¹ = 1
          rw [hs_one, one_mul, one_mul, mul_inv_cancel]
        rw [one_mul, hα1, map_one, Units.val_one]
        simp
      · have hne : u * w ≠ w := fun h ↦ hu (mul_right_cancel (h.trans (one_mul w).symm))
        simp [hu, hne]
    simp_rw [hterm]
    split_ifs with hu
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        Fintype.card_eq_nat_card]
    · simp
  -- Conjugation of `v u`: `centerConj A (v u) = (φ (α u⁻¹ u))⁻¹ • v u⁻¹`.
  have hconj : ∀ u : A ⧸ Z,
      centerConj A (v u) = (((φ (α u⁻¹ u))⁻¹ : ℂˣ) : ℂ) • v u⁻¹ := fun u ↦ by
    have hinv : (s u)⁻¹ = ((α u⁻¹ u)⁻¹ : Z).1 * s u⁻¹ := by
      have h1 : (α u⁻¹ u : A) = s u⁻¹ * s u := by
        change s u⁻¹ * s u * (s (u⁻¹ * u))⁻¹ = s u⁻¹ * s u
        rw [inv_mul_cancel, hs_one, inv_one, mul_one]
      have h2 : ((α u⁻¹ u)⁻¹ : Z).1 = (s u⁻¹ * s u)⁻¹ := by
        change (α u⁻¹ u : A)⁻¹ = _; rw [h1]
      rw [h2, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    dsimp only [v]
    rw [centerConj_mul, centerConj_centralIdempotent, centerConj_classSumCenter,
      ConjClasses.inv_mk, hinv, ← zMulClass_mk hZ (α u⁻¹ u)⁻¹ (s u⁻¹),
      centralIdempotent_mul_classSumCenter_zMulClass, map_inv]
  -- Inner product `⟨v u | v w⟩ = δ_{u, w} * |A / Z|`.
  have hinner : ∀ u w : A ⧸ Z,
      traceForm (centerConj A) (v u) (v w) =
        if u = w then (Nat.card (A ⧸ Z) : ℂ) else 0 := fun u w ↦ by
    rw [traceForm_def, hconj u, Algebra.smul_mul_assoc, hv_mul u⁻¹ w, smul_smul, map_smul,
      map_smul, htr (u⁻¹ * w), smul_eq_mul]
    by_cases huw : u = w
    · subst huw
      rw [inv_mul_cancel, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      simp
    · have hne : u⁻¹ * w ≠ 1 := fun h ↦ huw (by
        have h1 : w = u := by simpa using congrArg (u * ·) h
        exact h1.symm)
      simp [huw, hne]
  -- Evaluate `gammaPhi` via the diagonal Gram matrix.
  rw [gammaPhi_eq_gramDet_of_reps hZ φ rep hrep,
    ← gramDet_reindex (centerConj A) (phiBasisVec hZ φ rep) eIdx, gramDet_def]
  have hmat : gramMatrix (centerConj A) (phiBasisVec hZ φ rep ∘ eIdx) =
      Matrix.diagonal (fun _ : A ⧸ Z ↦ (Nat.card (A ⧸ Z) : ℂ)) := by
    ext u w
    rw [gramMatrix_apply, Function.comp_apply, Function.comp_apply, hv_eq, hv_eq, hinner,
      Matrix.diagonal_apply]
  rw [hmat, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card,
    norm_pow, Complex.norm_natCast]

/-- For any finite commutative group `A`, subgroup `Z ≤ Z(A)`, and character `φ : Z →* ℂˣ`,
`c_φ(A) = |A / Z|^{|A / Z|}`. -/
theorem cPhi_of_isMulCommutative [Finite A] {Z : Subgroup A} [Z.Normal]
    (hZ : Z ≤ Subgroup.center A) (φ : Z →* ℂˣ) :
    cPhi hZ φ = Nat.card (A ⧸ Z) ^ Nat.card (A ⧸ Z) := by
  let _ : Fintype {q : ConjClasses (A ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ} :=
    Fintype.ofFinite _
  let eIdx : (A ⧸ Z) ≃ {q : ConjClasses (A ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ} :=
    { toFun := fun u ↦ ⟨quotEquivConjClasses Z u, by
        rw [orbitAnnZ_eq_bot_of_isMulCommutative]; exact bot_le⟩
      invFun := fun q ↦ (quotEquivConjClasses Z).symm q.1
      left_inv := fun u ↦ (quotEquivConjClasses Z).symm_apply_apply u
      right_inv := fun q ↦ Subtype.ext ((quotEquivConjClasses Z).apply_symm_apply q.1) }
  rw [cPhi_eq_prod]
  have hfactor : ∀ q : {q : ConjClasses (A ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ},
      orbitCentralizerCard hZ q.1 / (Nat.card Z / Nat.card (orbitAnnZ hZ q.1)) =
        Nat.card (A ⧸ Z) := fun q ↦ by
    rw [orbitAnnZ_eq_bot_of_isMulCommutative, Subgroup.card_bot, Nat.div_one]
    obtain ⟨u, hu⟩ := ConjClasses.exists_rep q.1
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective Z u
    rw [← hu, orbitCentralizerCard_mk]
    have hcent : Subgroup.centralizer ({a} : Set A) = ⊤ := by
      ext x
      simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, Subgroup.mem_top, iff_true]
      rintro m hm
      rw [hm]
      exact mul_comm_A a x
    rw [hcent, Subgroup.card_top]
    have hmul : Nat.card (A ⧸ Z) * Nat.card Z = Nat.card A := Subgroup.index_mul_card Z
    exact Nat.div_eq_of_eq_mul_left Nat.card_pos hmul.symm
  simp_rw [hfactor]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card, Nat.card_congr eIdx.symm]

/-- For any finite commutative group `A`, subgroup `Z ≤ Z(A)`, and character `φ : Z →* ℂˣ`,
`μ_φ(A) = 1`. -/
theorem muPhi_of_isMulCommutative [Finite A] {Z : Subgroup A} [Z.Normal]
    (hZ : Z ≤ Subgroup.center A) (φ : Z →* ℂˣ) :
    muPhi hZ φ = 1 := by
  rw [muPhi_def, gammaPhi_of_isMulCommutative hZ φ, cPhi_of_isMulCommutative hZ φ, Nat.cast_pow]
  exact div_self (pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))

end Abelian

end Papers.arxiv_2408_16242
