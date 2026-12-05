module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehran Motiee, "A proof for a part of
   noncrossed product theorem", arXiv:2408.12711, https://arxiv.org/abs/2408.12711. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12711.MalcevNeumannCenter

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Normalizer Exact Diagram, Proposition 3, and Torsion Bounds for Iterated Laurent Algebras

Formalization of the normalizer exact diagram and Galois-group structure results for
`IteratedLaurentDivAlg k n ζ` from Mehran Motiee, *A proof for a part of noncrossed product
theorem* (`arXiv:2408.12711`), proved under standard Lean axioms:

1. **Residue characteristic non-divisibility**: `not_ringChar_dvd_prod` and
   `not_ringChar_residueField_dvd_prod` show $\mathrm{char}(k) = \mathrm{char}(\overline{F})
   \nmid \prod_{i=1}^r n_i$.
2. **Subfield unit normalizer and Skolem--Noether action**: `subfieldUnitsSubgroup`,
   `centerUnitsSubgroup`, `normalizerSubfieldUnits` ($H = N_{D^*}(K^*)$),
   `principalUnitsInNormalizer` ($H \cap (1 + \mathfrak{m}_D)$), `reducedNormalizerKernel`
   ($F^*(H \cap (1 + \mathfrak{m}_D)) \trianglelefteq H$), and `conjToGalHom`
   ($H \twoheadrightarrow \mathrm{Gal}(K/F)$ with kernel $K^*$).
3. **Proposition 3 and `\eqref{ee}`**: `rowHom`, `colHom`,
   `prop3_exact_diagram`, and `isGCrossedProduct_comm_and_quotient_of_subgroup`.
4. **`p`-torsion comparison bounds**: `isGCrossedProduct_prime_tuple_torsion_card_ge` and
   `isGCrossedProduct_prime_tuple_mulEquiv_zmod` for $D_1 = \Delta_{2r}(k; p_1, \dots, p_r)$,
   and `isGCrossedProduct_single_factor_torsion_card_le` for $D_2 = \Delta_2(k; N)$.

## Source correspondence

* `main.tex`: lines 224--244 (`\label{p1}`, `\eqref{ee}`) and
  lines 251--259 (crossed-product structure for `D_1` and `D_2`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_12711

open Module IsLocalRing
open scoped DirectSum Pointwise

universe u

/-! ### 1. Residue characteristic non-divisibility -/

section ResidueCharacteristic

open IteratedLaurentDivAlg

/-- If `k` contains a primitive $\mathrm{lcm}(n_1, \dots, n_r)$-th root of unity $\zeta$ with
$n_i > 0$ for all $i$, then $\mathrm{char}(k) \nmid \prod_{i=1}^r n_i$. -/
theorem not_ringChar_dvd_prod {k : Type u} [Field k] {r : ℕ} {n : Fin r → ℕ} {ζ : kˣ}
    (hn : ∀ i, 0 < n i) (hζ : IsPrimitiveRoot (ζ : k) (Finset.univ.lcm n)) :
    ¬ (ringChar k ∣ ∏ i : Fin r, n i) := by
  intro hdvd
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | h0
  · have hm_pos : 0 < Finset.univ.lcm n := Nat.pos_of_ne_zero fun hlcm0 ↦ by
      obtain ⟨j, -, hj⟩ := Finset.lcm_eq_zero_iff.mp hlcm0; exact (hn j).ne' hj
    obtain ⟨i, -, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
    have hpm : ringChar k ∣ Finset.univ.lcm n := hpi.trans (Finset.dvd_lcm (Finset.mem_univ i))
    let q := Finset.univ.lcm n / ringChar k
    have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hm_pos hpm) hp.pos
    have hq_lt : q < Finset.univ.lcm n := Nat.div_lt_self hm_pos hp.one_lt
    have _ : CharP k (ringChar k) := ringChar.of_eq rfl
    let _ : Fact (ringChar k).Prime := ⟨hp⟩
    have hpow : (((ζ : k) ^ q - 1) : k) ^ ringChar k + (1 : k) ^ ringChar k = 1 := by
      rw [← add_pow_char, sub_add_cancel, ← pow_mul, Nat.div_mul_cancel hpm, hζ.pow_eq_one]
    rw [one_pow, add_eq_right] at hpow
    have hmq : Finset.univ.lcm n ∣ q :=
      (hζ.pow_eq_one_iff_dvd q).mp (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow))
    exact (Nat.le_of_dvd hq_pos hmq).not_gt hq_lt
  · rw [h0, zero_dvd_iff] at hdvd; exact (Finset.prod_pos fun i _ ↦ hn i).ne' hdvd

/-- Variant of `not_ringChar_dvd_prod` under $n_i \ge 2$ for all $i$. -/
theorem not_ringChar_dvd_prod_of_two_le {k : Type u} [Field k] {r : ℕ} {n : Fin r → ℕ} {ζ : kˣ}
    (hn : ∀ i, 2 ≤ n i) (hζ : IsPrimitiveRoot (ζ : k) (Finset.univ.lcm n)) :
    ¬ (ringChar k ∣ ∏ i : Fin r, n i) :=
  not_ringChar_dvd_prod (fun i ↦ by have := hn i; omega) hζ

/-- The residue field of `centerValuationSubring` on `IteratedLaurentCenter k n ζ hζu` has the
same characteristic as `k`. -/
theorem ringChar_residueField_center_eq {k : Type u} [Field k] {r : ℕ} {n : Fin r → ℕ} {ζ : kˣ}
    (hn : ∀ i, 0 < n i) (hζu : ζ ^ Finset.univ.lcm n = 1) :
    ringChar (ResidueField (centerValuationSubring (IteratedLaurentCenter k n ζ hζu)
      (minSuppVal (k := k) (n := n) (ζ := ζ)))) = ringChar k :=
  (ringChar.eq_iff.mpr ((RingHom.charP_iff_charP (residueFieldCenterEquiv hn hζu).toRingHom
    (ringChar _)).mp (ringChar.of_eq rfl))).symm

/-- The residue characteristic of `IteratedLaurentCenter k n ζ hζu` does not divide
$\prod_{i=1}^r n_i$. -/
theorem not_ringChar_residueField_dvd_prod {k : Type u} [Field k] {r : ℕ} {n : Fin r → ℕ}
    {ζ : kˣ} (hn : ∀ i, 0 < n i) (hζ : IsPrimitiveRoot (ζ : k) (Finset.univ.lcm n))
    {hζu : ζ ^ Finset.univ.lcm n = 1} :
    ¬ (ringChar (ResidueField (centerValuationSubring (IteratedLaurentCenter k n ζ hζu)
      (minSuppVal (k := k) (n := n) (ζ := ζ)))) ∣ ∏ i : Fin r, n i) := by
  rw [ringChar_residueField_center_eq hn hζu]; exact not_ringChar_dvd_prod hn hζ

/-- Variant of `not_ringChar_residueField_dvd_prod` under $n_i \ge 2$ for all $i$. -/
theorem not_ringChar_residueField_dvd_prod_of_two_le {k : Type u} [Field k] {r : ℕ}
    {n : Fin r → ℕ} {ζ : kˣ} (hn : ∀ i, 2 ≤ n i)
    (hζ : IsPrimitiveRoot (ζ : k) (Finset.univ.lcm n)) {hζu : ζ ^ Finset.univ.lcm n = 1} :
    ¬ (ringChar (ResidueField (centerValuationSubring (IteratedLaurentCenter k n ζ hζu)
      (minSuppVal (k := k) (n := n) (ζ := ζ)))) ∣ ∏ i : Fin r, n i) :=
  not_ringChar_residueField_dvd_prod (fun i ↦ by have := hn i; omega) hζ

end ResidueCharacteristic

/-! ### 2. Subfield units, normalizer `H = N_{D^*}(K^*)`, and Skolem--Noether action -/

section NormalizerAndConjugation

/-- The central unit subgroup `F^*` embedded into `Dˣ`. -/
def centerUnitsSubgroup (F D : Type*) [Field F] [DivisionRing D] [Algebra F D] : Subgroup Dˣ :=
  (Units.map (algebraMap F D).toMonoidHom).range

/-- Definitional unfolding of `centerUnitsSubgroup`. -/
theorem centerUnitsSubgroup_def (F D : Type*) [Field F] [DivisionRing D] [Algebra F D] :
    centerUnitsSubgroup F D = (Units.map (algebraMap F D).toMonoidHom).range := rfl

/-- Membership characterization of `centerUnitsSubgroup`. -/
@[simp, grind =]
theorem mem_centerUnitsSubgroup_iff (F D : Type*) [Field F] [DivisionRing D] [Algebra F D]
    {u : Dˣ} : u ∈ centerUnitsSubgroup F D ↔ ∃ c : Fˣ, (u : D) = algebraMap F D (c : F) :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨c, by rw [← hc]; rfl⟩, fun ⟨c, hc⟩ ↦ ⟨c, Units.ext hc.symm⟩⟩

variable {F : Type*} [Field F] {D : Type*} [DivisionRing D] [Algebra F D]

/-- The subgroup `K^*` inside `Dˣ` of units whose value and inverse lie in `K`. -/
def subfieldUnitsSubgroup (K : Subalgebra F D) : Subgroup Dˣ where
  carrier := {u : Dˣ | (u : D) ∈ K ∧ (↑u⁻¹ : D) ∈ K}
  one_mem' := ⟨K.one_mem, by simp [K.one_mem]⟩
  mul_mem' {u v} hu hv := ⟨K.mul_mem hu.1 hv.1, by
    simpa [mul_inv_rev, Units.val_mul] using K.mul_mem hv.2 hu.2⟩
  inv_mem' {u} hu := ⟨hu.2, by simpa using hu.1⟩

/-- Definitional characterization of `subfieldUnitsSubgroup`. -/
theorem subfieldUnitsSubgroup_def (K : Subalgebra F D) :
    (subfieldUnitsSubgroup K : Set Dˣ) = {u : Dˣ | (u : D) ∈ K ∧ (↑u⁻¹ : D) ∈ K} := rfl

/-- Membership characterization of `subfieldUnitsSubgroup`. -/
@[simp, grind =]
theorem mem_subfieldUnitsSubgroup_iff (K : Subalgebra F D) {u : Dˣ} :
    u ∈ subfieldUnitsSubgroup K ↔ (u : D) ∈ K ∧ (↑u⁻¹ : D) ∈ K := Iff.rfl

/-- When every nonzero element of `K` is a unit in `K`, `u ∈ K^*` iff `(u : D) ∈ K`. -/
theorem mem_subfieldUnitsSubgroup_iff_of_isUnit {K : Subalgebra F D}
    (hunit : ∀ x : K, x ≠ 0 → IsUnit x) {u : Dˣ} :
    u ∈ subfieldUnitsSubgroup K ↔ (u : D) ∈ K := by
  refine ⟨fun h ↦ h.1, fun hu ↦ ⟨hu, ?_⟩⟩
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp
    (hunit ⟨(u : D), hu⟩ fun h0 ↦ u.ne_zero (congrArg Subtype.val h0))
  have hmul : (u : D) * (y : D) = 1 := congrArg Subtype.val hy
  have hy_eq : (y : D) = (↑u⁻¹ : D) := calc
    (y : D) = (↑u⁻¹ : D) * (u : D) * (y : D) := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    _ = (↑u⁻¹ : D) := by rw [mul_assoc, hmul, mul_one]
  exact hy_eq ▸ y.2

/-- Every central unit lies in `subfieldUnitsSubgroup K`. -/
theorem centerUnitsSubgroup_le_subfieldUnitsSubgroup (K : Subalgebra F D) :
    centerUnitsSubgroup F D ≤ subfieldUnitsSubgroup K := by
  rintro u ⟨c, rfl⟩; exact ⟨K.algebraMap_mem (c : F), K.algebraMap_mem ((c⁻¹ : Fˣ) : F)⟩

/-- The normalizer `H = N_{D^*}(K^*)` of `K^*` in `D^*`. -/
def normalizerSubfieldUnits (K : Subalgebra F D) : Subgroup Dˣ :=
  Subgroup.normalizer (subfieldUnitsSubgroup K : Set Dˣ)

/-- Definitional unfolding of `normalizerSubfieldUnits`. -/
theorem normalizerSubfieldUnits_def (K : Subalgebra F D) :
    normalizerSubfieldUnits K = Subgroup.normalizer (subfieldUnitsSubgroup K : Set Dˣ) := rfl

/-- Sufficient condition for membership in `normalizerSubfieldUnits K`. -/
theorem mem_normalizerSubfieldUnits_of_conj_mem {K : Subalgebra F D} {u : Dˣ}
    (hconj : ∀ x ∈ K, (u : D) * x * (↑u⁻¹ : D) ∈ K ∧ (↑u⁻¹ : D) * x * (u : D) ∈ K) :
    u ∈ normalizerSubfieldUnits K := by
  rw [normalizerSubfieldUnits_def, Subgroup.mem_set_normalizer_iff]; intro n
  refine ⟨fun ⟨hn1, hn2⟩ ↦ ⟨(hconj (n : D) hn1).1, by
      simpa only [mul_inv_rev, inv_inv, Units.val_mul, ← mul_assoc] using (hconj (↑n⁻¹ : D) hn2).1⟩,
    fun ⟨hun1, hun2⟩ ↦ ?_⟩
  have h1 := (hconj _ hun1).2
  have h2 := (hconj _ (by simpa only [mul_inv_rev, inv_inv, Units.val_mul, ← mul_assoc] using
    hun2)).2
  have hc : ∀ z : D, (↑u⁻¹ : D) * ((u : D) * z * (↑u⁻¹ : D)) * (u : D) = z := fun z ↦ by
    simp only [← mul_assoc]
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_assoc, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, mul_one]
  exact ⟨hc (n : D) ▸ h1, hc (↑n⁻¹ : D) ▸ h2⟩

/-- Membership characterization for `normalizerSubfieldUnits K` when nonzero elements of `K`
are invertible in `K`. -/
theorem mem_normalizerSubfieldUnits_iff_of_isUnit {K : Subalgebra F D}
    (hunit : ∀ x : K, x ≠ 0 → IsUnit x) {u : Dˣ} :
    u ∈ normalizerSubfieldUnits K ↔
      ∀ x ∈ K, (u : D) * x * (↑u⁻¹ : D) ∈ K ∧ (↑u⁻¹ : D) * x * (u : D) ∈ K := by
  refine ⟨fun hu x hx ↦ ?_, mem_normalizerSubfieldUnits_of_conj_mem⟩
  by_cases hx0 : x = 0
  · subst hx0; simp [K.zero_mem]
  let n : Dˣ := Units.mk0 x hx0
  have hn : n ∈ subfieldUnitsSubgroup K := (mem_subfieldUnitsSubgroup_iff_of_isUnit hunit).mpr hx
  rw [normalizerSubfieldUnits_def] at hu
  exact ⟨(((Subgroup.mem_set_normalizer_iff.mp hu) n).mp hn).1, by
    simpa [n] using (((Subgroup.mem_set_normalizer_iff.mp (Subgroup.inv_mem _ hu)) n).mp hn).1⟩

/-- Membership characterization for `normalizerSubfieldUnits K` for a maximal subfield `K`. -/
theorem mem_normalizerSubfieldUnits_iff {K : Subalgebra F D} (hmax : IsMaximalSubfield F K)
    {u : Dˣ} : u ∈ normalizerSubfieldUnits K ↔
      ∀ x ∈ K, (u : D) * x * (↑u⁻¹ : D) ∈ K ∧ (↑u⁻¹ : D) * x * (u : D) ∈ K :=
  mem_normalizerSubfieldUnits_iff_of_isUnit hmax.2.1

/-- `subfieldUnitsSubgroup K ≤ normalizerSubfieldUnits K`. -/
theorem subfieldUnitsSubgroup_le_normalizerSubfieldUnits (K : Subalgebra F D) :
    subfieldUnitsSubgroup K ≤ normalizerSubfieldUnits K := Subgroup.le_normalizer

/-- `centerUnitsSubgroup F D ≤ normalizerSubfieldUnits K`. -/
theorem centerUnitsSubgroup_le_normalizerSubfieldUnits (K : Subalgebra F D) :
    centerUnitsSubgroup F D ≤ normalizerSubfieldUnits K :=
  (centerUnitsSubgroup_le_subfieldUnitsSubgroup K).trans Subgroup.le_normalizer

/-- `F^*` viewed as a normal subgroup of `H = normalizerSubfieldUnits K`. -/
def centerUnitsInNormalizer (K : Subalgebra F D) : Subgroup (normalizerSubfieldUnits K) :=
  (centerUnitsSubgroup F D).comap (normalizerSubfieldUnits K).subtype

/-- Membership in `centerUnitsInNormalizer K`. -/
@[simp, grind =]
theorem mem_centerUnitsInNormalizer_iff (K : Subalgebra F D) (h : normalizerSubfieldUnits K) :
    h ∈ centerUnitsInNormalizer K ↔ (h : Dˣ) ∈ centerUnitsSubgroup F D := Iff.rfl

/-- `centerUnitsInNormalizer K` is normal in `normalizerSubfieldUnits K`. -/
instance instNormalCenterUnitsInNormalizer (K : Subalgebra F D) :
    (centerUnitsInNormalizer K).Normal := by
  refine ⟨fun x hx h ↦ ?_⟩; rw [mem_centerUnitsInNormalizer_iff] at hx ⊢
  obtain ⟨c, hxc⟩ := (mem_centerUnitsSubgroup_iff F D).mp hx
  refine (mem_centerUnitsSubgroup_iff F D).mpr ⟨c, ?_⟩
  change (h.1 : D) * (x.1 : D) * (↑(h.1)⁻¹ : D) = algebraMap F D (c : F)
  rw [hxc, (Algebra.commutes (c : F) (h.1 : D)).symm, mul_assoc, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, mul_one]

/-- `H ∩ (1 + 𝔪_D)` viewed as a normal subgroup of `H = normalizerSubfieldUnits K`. -/
def principalUnitsInNormalizer {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (K : Subalgebra F D) (v : AddValuation D (WithTop Γ)) :
    Subgroup (normalizerSubfieldUnits K) :=
  (oneAddMaximalSubgroup v).comap (normalizerSubfieldUnits K).subtype

/-- Membership in `principalUnitsInNormalizer K v`. -/
@[simp, grind =]
theorem mem_principalUnitsInNormalizer_iff {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (K : Subalgebra F D) (v : AddValuation D (WithTop Γ))
    (h : normalizerSubfieldUnits K) :
    h ∈ principalUnitsInNormalizer K v ↔ (h : Dˣ) ∈ oneAddMaximalSubgroup v := Iff.rfl

/-- `principalUnitsInNormalizer K v` is normal in `normalizerSubfieldUnits K`. -/
instance instNormalPrincipalUnitsInNormalizer {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (K : Subalgebra F D) (v : AddValuation D (WithTop Γ)) :
    (principalUnitsInNormalizer K v).Normal :=
  Subgroup.normal_comap (normalizerSubfieldUnits K).subtype

/-- The normal subgroup `F^*(H ∩ (1 + 𝔪_D))` of `H = normalizerSubfieldUnits K`. -/
def reducedNormalizerKernel {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (K : Subalgebra F D) (v : AddValuation D (WithTop Γ)) :
    Subgroup (normalizerSubfieldUnits K) :=
  centerUnitsInNormalizer K ⊔ principalUnitsInNormalizer K v

/-- Definitional unfolding of `reducedNormalizerKernel`. -/
theorem reducedNormalizerKernel_def {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (K : Subalgebra F D) (v : AddValuation D (WithTop Γ)) :
    reducedNormalizerKernel K v = centerUnitsInNormalizer K ⊔ principalUnitsInNormalizer K v := rfl

/-- Elementwise product characterization of `reducedNormalizerKernel K v` in `H`. -/
theorem mem_reducedNormalizerKernel_iff {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (K : Subalgebra F D) (v : AddValuation D (WithTop Γ))
    (h : normalizerSubfieldUnits K) :
    h ∈ reducedNormalizerKernel K v ↔
      ∃ f ∈ centerUnitsInNormalizer K, ∃ w ∈ principalUnitsInNormalizer K v, h = f * w := by
  rw [reducedNormalizerKernel_def, Subgroup.mem_sup_of_normal_left]
  exact ⟨fun ⟨f, hf, w, hw, p⟩ ↦ ⟨f, hf, w, hw, p.symm⟩,
    fun ⟨f, hf, w, hw, p⟩ ↦ ⟨f, hf, w, hw, p.symm⟩⟩

/-- `reducedNormalizerKernel K v` is normal in `normalizerSubfieldUnits K`. -/
instance instNormalReducedNormalizerKernel {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (K : Subalgebra F D) (v : AddValuation D (WithTop Γ)) :
    (reducedNormalizerKernel K v).Normal := by
  refine ⟨fun x hx g ↦ ?_⟩
  obtain ⟨f, hf, w, hw, rfl⟩ := (mem_reducedNormalizerKernel_iff K v x).mp hx
  refine (mem_reducedNormalizerKernel_iff K v _).mpr
    ⟨g * f * g⁻¹, (inferInstance : (centerUnitsInNormalizer K).Normal).conj_mem f hf g,
      g * w * g⁻¹, (inferInstance : (principalUnitsInNormalizer K v).Normal).conj_mem w hw g,
      by group⟩

/-- In `Dˣ`, the image of `reducedNormalizerKernel K v` is `F^* · (H ∩ (1 + 𝔪_D))`. -/
theorem mem_map_reducedNormalizerKernel_iff {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (K : Subalgebra F D) (v : AddValuation D (WithTop Γ)) (u : Dˣ) :
    u ∈ (reducedNormalizerKernel K v).map (normalizerSubfieldUnits K).subtype ↔
      ∃ f ∈ centerUnitsSubgroup F D,
        ∃ w ∈ normalizerSubfieldUnits K ⊓ oneAddMaximalSubgroup v, u = f * w := by
  constructor
  · rintro ⟨h, hh, rfl⟩; obtain ⟨f, hf, w, hw, rfl⟩ := (mem_reducedNormalizerKernel_iff K v h).mp hh
    exact ⟨f.1, hf, w.1, ⟨w.2, hw⟩, rfl⟩
  · rintro ⟨f, hf, w, ⟨hwH, hw1⟩, rfl⟩
    have hfH := centerUnitsSubgroup_le_normalizerSubfieldUnits K hf
    exact ⟨⟨f, hfH⟩ * ⟨w, hwH⟩,
      (mem_reducedNormalizerKernel_iff K v _).mpr ⟨⟨f, hfH⟩, hf, ⟨w, hwH⟩, hw1, rfl⟩, rfl⟩

/-- Set-level product identity `F^*(H ∩ (1 + 𝔪_D))` in `Dˣ` for `reducedNormalizerKernel K v`. -/
theorem coe_map_reducedNormalizerKernel_eq {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (K : Subalgebra F D) (v : AddValuation D (WithTop Γ)) :
    (((reducedNormalizerKernel K v).map (normalizerSubfieldUnits K).subtype : Subgroup Dˣ) :
        Set Dˣ) =
      (centerUnitsSubgroup F D : Set Dˣ) *
        ((normalizerSubfieldUnits K ⊓ oneAddMaximalSubgroup v : Subgroup Dˣ) : Set Dˣ) := by
  ext u; rw [SetLike.mem_coe, mem_map_reducedNormalizerKernel_iff, Set.mem_mul]
  exact ⟨fun ⟨f, hf, w, hw, hu⟩ ↦ ⟨f, hf, w, hw, hu.symm⟩,
    fun ⟨f, hf, w, hw, hu⟩ ↦ ⟨f, hf, w, hw, hu.symm⟩⟩

/-- Quotient group `H / F^*(H ∩ (1 + 𝔪_D))`. -/
abbrev ReducedNormalizerQuotient {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (K : Subalgebra F D) (v : AddValuation D (WithTop Γ)) : Type _ :=
  normalizerSubfieldUnits K ⧸ reducedNormalizerKernel K v

/-- Conjugation homomorphism `H →* (K ≃ₐ[F] K)` sending `h` to `x ↦ h * x * h⁻¹`. -/
def conjToGalHom (K : Subalgebra F D) (hmax : IsMaximalSubfield F K) :
    normalizerSubfieldUnits K →* (K ≃ₐ[F] K) where
  toFun h :=
    { toFun := fun x ↦ ⟨(h.1 : D) * (x : D) * (↑(h.1)⁻¹ : D),
        ((mem_normalizerSubfieldUnits_iff hmax).mp h.2 (x : D) x.2).1⟩
      invFun := fun x ↦ ⟨(↑(h.1)⁻¹ : D) * (x : D) * (h.1 : D),
        ((mem_normalizerSubfieldUnits_iff hmax).mp h.2 (x : D) x.2).2⟩
      left_inv := fun x ↦ Subtype.ext <| by
        simp only [← mul_assoc]
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_assoc, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, mul_one]
      right_inv := fun x ↦ Subtype.ext <| by
        simp only [← mul_assoc]
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, mul_assoc, ← Units.val_mul,
          mul_inv_cancel, Units.val_one, mul_one]
      map_mul' := fun x y ↦ Subtype.ext <| by
        have hinv : (↑(h.1)⁻¹ : D) * (h.1 : D) = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        calc (h.1 : D) * ((x : D) * (y : D)) * (↑(h.1)⁻¹ : D)
            = (h.1 : D) * ((x : D) * 1 * (y : D)) * (↑(h.1)⁻¹ : D) := by rw [mul_one]
          _ = ((h.1 : D) * (x : D) * (↑(h.1)⁻¹ : D)) *
                ((h.1 : D) * (y : D) * (↑(h.1)⁻¹ : D)) := by rw [← hinv]; simp only [mul_assoc]
      map_add' := fun x y ↦ Subtype.ext <| by
        change (h.1 : D) * ((x : D) + (y : D)) * (↑(h.1)⁻¹ : D) =
          (h.1 : D) * (x : D) * (↑(h.1)⁻¹ : D) + (h.1 : D) * (y : D) * (↑(h.1)⁻¹ : D)
        rw [mul_add, add_mul]
      commutes' := fun c ↦ Subtype.ext <| by
        change (h.1 : D) * algebraMap F D c * (↑(h.1)⁻¹ : D) = algebraMap F D c
        rw [← Algebra.commutes c (h.1 : D), mul_assoc, ← Units.val_mul, mul_inv_cancel,
          Units.val_one, mul_one] }
  map_one' := AlgEquiv.ext fun x ↦ Subtype.ext <| by
    change ((1 : Dˣ) : D) * (x : D) * (↑(1 : Dˣ)⁻¹ : D) = (x : D); simp
  map_mul' h₁ h₂ := AlgEquiv.ext fun x ↦ Subtype.ext <| by
    change ((h₁.1 * h₂.1 : Dˣ) : D) * (x : D) * (↑((h₁.1 * h₂.1 : Dˣ)⁻¹) : D) =
      (h₁.1 : D) * ((h₂.1 : D) * (x : D) * (↑(h₂.1)⁻¹ : D)) * (↑(h₁.1)⁻¹ : D)
    simp only [Units.val_mul, mul_inv_rev, mul_assoc]

/-- Evaluation of `conjToGalHom`. -/
@[simp, grind =]
theorem conjToGalHom_apply (K : Subalgebra F D) (hmax : IsMaximalSubfield F K)
    (h : normalizerSubfieldUnits K) (x : K) :
    ((conjToGalHom K hmax h x : K) : D) = (h.1 : D) * (x : D) * (↑(h.1)⁻¹ : D) := rfl

/-- Right conjugation `x ↦ h⁻¹ * x * h` coincides with `conjToGalHom K hmax h⁻¹`. -/
theorem conjToGalHom_inv_apply (K : Subalgebra F D) (hmax : IsMaximalSubfield F K)
    (h : normalizerSubfieldUnits K) (x : K) :
    ((conjToGalHom K hmax h⁻¹ x : K) : D) = (↑(h.1)⁻¹ : D) * (x : D) * (h.1 : D) := by
  rw [conjToGalHom_apply]; simp

/-- Surjectivity of `conjToGalHom` by the Skolem--Noether theorem. -/
theorem conjToGalHom_surjective [Algebra.IsCentral F D] [FiniteDimensional F D]
    (K : Subalgebra F D) (hmax : IsMaximalSubfield F K) :
    Function.Surjective (conjToGalHom K hmax) := by
  intro σ; let _ : IsMulCommutative K := hmax.1
  obtain ⟨u, hu⟩ := exists_unit_conj_of_algEquiv_subalgebra K σ
  have huH : u ∈ normalizerSubfieldUnits K := by
    refine (mem_normalizerSubfieldUnits_iff hmax).mpr fun x hx ↦ ⟨?_, ?_⟩
    · rw [← hu ⟨x, hx⟩]; exact (σ ⟨x, hx⟩).2
    · let y := σ.symm ⟨x, hx⟩
      have hxy : (x : D) = (u : D) * (y : D) * (↑u⁻¹ : D) := by
        simpa [y, σ.apply_symm_apply] using hu y
      have hy_eq : (↑u⁻¹ : D) * x * (u : D) = (y : D) := by
        rw [hxy]; simp only [← mul_assoc]
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_assoc, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, mul_one]
      exact hy_eq ▸ y.2
  exact ⟨⟨u, huH⟩, AlgEquiv.ext fun x ↦ Subtype.ext (hu x).symm⟩

/-- Kernel characterization `ker(conjToGalHom) = K^*` via `C_D(K) = K`. -/
theorem conjToGalHom_ker [FiniteDimensional F D]
    (K : Subalgebra F D) (hmax : IsMaximalSubfield F K) :
    (conjToGalHom K hmax).ker =
      (subfieldUnitsSubgroup K).comap (normalizerSubfieldUnits K).subtype := by
  ext h
  have hcent : (h.1 : D) ∈ K ↔ (h.1 : D) ∈ Subalgebra.centralizer F (K : Set D) := by
    rw [isMaximalSubfield_iff_centralizer_eq.mp hmax]
  rw [MonoidHom.mem_ker, Subgroup.mem_comap, Subgroup.coe_subtype,
    mem_subfieldUnitsSubgroup_iff_of_isUnit hmax.2.1, hcent, Subalgebra.mem_centralizer_iff]
  constructor
  · intro hh x hx
    have hEq := congrArg (fun a : K ↦ (a : D)) (AlgEquiv.congr_fun hh ⟨x, hx⟩)
    rw [conjToGalHom_apply, AlgEquiv.one_apply] at hEq
    calc x * (h.1 : D) = ((h.1 : D) * x * (↑(h.1)⁻¹ : D)) * (h.1 : D) := by rw [hEq]
      _ = (h.1 : D) * x := by
        rw [mul_assoc, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  · intro hh; refine AlgEquiv.ext fun x ↦ Subtype.ext ?_
    rw [conjToGalHom_apply, AlgEquiv.one_apply, ← hh (x : D) x.2, mul_assoc, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, mul_one]

/-- Induced isomorphism `H / K^* ≃* (K ≃ₐ[F] K)`. -/
noncomputable def normalizerQuotSubfieldUnitsEquivGal [Algebra.IsCentral F D]
    [FiniteDimensional F D] (K : Subalgebra F D) (hmax : IsMaximalSubfield F K)
    [(((subfieldUnitsSubgroup K).comap (normalizerSubfieldUnits K).subtype)).Normal] :
    (normalizerSubfieldUnits K ⧸
        (subfieldUnitsSubgroup K).comap (normalizerSubfieldUnits K).subtype) ≃* (K ≃ₐ[F] K) :=
  (QuotientGroup.quotientMulEquivOfEq (conjToGalHom_ker K hmax).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (conjToGalHom K hmax)
      (conjToGalHom_surjective K hmax))

end NormalizerAndConjugation

/-! ### 3. Exact diagram `\eqref{ee}` and Proposition 3 -/

section ExactDiagramProp3

open IteratedLaurentDivAlg

private theorem ringChar_residueField_eq_of_comap_eq {F K : Type*} [Field F] [Field K]
    [Algebra F K] {OF : ValuationSubring F} {OK : ValuationSubring K}
    (hcomap : OK.comap (algebraMap F K) = OF) :
    ringChar (ResidueField OK) = ringChar (ResidueField OF) := by
  let ι : OF →+* OK :=
    { toFun := fun x ↦ ⟨algebraMap F K x.1, ValuationSubring.mem_comap.mp (hcomap.symm ▸ x.2)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  have _ : IsLocalHom ι := ⟨fun x hx ↦ by
    rw [← IsLocalRing.notMem_maximalIdeal] at hx ⊢; intro hx_max; apply hx
    rw [← ValuationSubring.coe_mem_nonunits_iff] at hx_max ⊢
    have hx_non : x.1 ∈ (OK.comap (algebraMap F K)).nonunits := hcomap ▸ hx_max
    rw [ValuationSubring.mem_nonunits_iff_or] at hx_non ⊢
    rcases hx_non with hx0 | hxinv
    · exact Or.inl (by change algebraMap F K x.1 = 0; rw [hx0, map_zero])
    · exact Or.inr fun hmem ↦ hxinv (by rw [ValuationSubring.mem_comap, map_inv₀]; exact hmem)⟩
  exact ringChar.eq_iff.mpr ((RingHom.charP_iff_charP (IsLocalRing.ResidueField.map ι)
    (ringChar (ResidueField OF))).mp (ringChar.of_eq rfl))

private lemma fd_divAlg {k : Type u} [Field k] {r : ℕ} {n : Fin r → ℕ} {ζ : kˣ}
    (hn : ∀ i, 0 < n i) (hζu : ζ ^ Finset.univ.lcm n = 1) :
    @FiniteDimensional (IteratedLaurentCenter k n ζ hζu) (IteratedLaurentDivAlg k n ζ)
      (inferInstance : Field (IteratedLaurentCenter k n ζ hζu)).toDivisionRing
      (inferInstance : DivisionRing (IteratedLaurentDivAlg k n ζ)).toAddCommGroup
      Algebra.toModule := finiteDimensional_iteratedLaurentDivAlg hn hζu

variable {k : Type u} [Field k] {r : ℕ} {n : Fin r → ℕ} {ζ : kˣ}

/-- The valuation homomorphism from `H = normalizerSubfieldUnits K` to
$\prod_{i=1}^r (\mathbb{Z}_{n_i} \times \mathbb{Z}_{n_i})$. -/
noncomputable def normalizerValHom (hn : ∀ i, 0 < n i) {hζu : ζ ^ Finset.univ.lcm n = 1}
    (K : Subalgebra (IteratedLaurentCenter k n ζ hζu) (IteratedLaurentDivAlg k n ζ)) :
    normalizerSubfieldUnits K →* Multiplicative (∀ i : Fin r, ZMod (n i) × ZMod (n i)) :=
  (((valueGroupQuotientEquiv n hn).toAddMonoidHom.comp
    (QuotientAddGroup.mk' (centerValueSubgroup n))).toMultiplicative).comp
    ((unitAddVal (minSuppVal (k := k) (n := n) (ζ := ζ))).comp
      (normalizerSubfieldUnits K).subtype)

/-- Evaluation of `normalizerValHom`. -/
@[simp]
theorem normalizerValHom_apply (hn : ∀ i, 0 < n i) {hζu : ζ ^ Finset.univ.lcm n = 1}
    (K : Subalgebra (IteratedLaurentCenter k n ζ hζu) (IteratedLaurentDivAlg k n ζ))
    (h : normalizerSubfieldUnits K) :
    normalizerValHom hn K h = Multiplicative.ofAdd (valueGroupQuotientEquiv n hn
      (QuotientAddGroup.mk' (centerValueSubgroup n)
        (unitVal (minSuppVal (k := k) (n := n) (ζ := ζ)) h.1))) := rfl

/-- Exactness of the row kernel: `normalizerValHom.ker = F^*(H ∩ (1 + 𝔪_D))`. -/
theorem normalizerValHom_ker (hn : ∀ i, 0 < n i) {hζu : ζ ^ Finset.univ.lcm n = 1}
    (K : Subalgebra (IteratedLaurentCenter k n ζ hζu) (IteratedLaurentDivAlg k n ζ)) :
    (normalizerValHom hn K).ker =
      reducedNormalizerKernel K (minSuppVal (k := k) (n := n) (ζ := ζ)) := by
  let v := minSuppVal (k := k) (n := n) (ζ := ζ); ext h
  rw [MonoidHom.mem_ker, normalizerValHom_apply, ← ofAdd_zero,
    Multiplicative.ofAdd.injective.eq_iff, ← (valueGroupQuotientEquiv n hn).map_zero,
    (valueGroupQuotientEquiv n hn).injective.eq_iff, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_zero_iff]
  constructor
  · intro hα; let α := unitVal v h.1
    have hm_mem : (monomialOne α : IteratedLaurentDivAlg k n ζ) ∈
        IteratedLaurentCenter k n ζ hζu := by
      rw [mem_iteratedLaurentCenter_iff, support_monomialOne]
      exact Set.singleton_subset_iff.mpr hα
    let fF : (IteratedLaurentCenter k n ζ hζu)ˣ := Units.mk0 ⟨monomialOne α, hm_mem⟩
      (fun h0 ↦ monomialOne_ne_zero α (congrArg Subtype.val h0))
    let fD : (IteratedLaurentDivAlg k n ζ)ˣ := Units.map
      (algebraMap (IteratedLaurentCenter k n ζ hζu) (IteratedLaurentDivAlg k n ζ)).toMonoidHom fF
    have hfD_uv : unitVal v fD = α :=
      WithTop.coe_injective ((coe_unitVal v fD).trans (minSuppVal_monomialOne α))
    let u : (IteratedLaurentDivAlg k n ζ)ˣ := fD⁻¹ * h.1
    have hu_val : v (u : IteratedLaurentDivAlg k n ζ) = 0 := by
      rw [← coe_unitVal v u, show unitVal v u = 0 by simp [u, hfD_uv, α], WithTop.coe_zero]
    obtain ⟨c, w, hw_pos, hu_eq⟩ := (exists_unit_minSuppVal_eq_zero_iff u).mp hu_val
    let cF := Units.map (algebraMap k (IteratedLaurentCenter k n ζ hζu)).toMonoidHom c
    let cD := Units.map (algebraMap (IteratedLaurentCenter k n ζ hζu)
      (IteratedLaurentDivAlg k n ζ)).toMonoidHom cF
    let gD : (IteratedLaurentDivAlg k n ζ)ˣ := fD * cD
    have hgD_mem : gD ∈ centerUnitsSubgroup (IteratedLaurentCenter k n ζ hζu)
        (IteratedLaurentDivAlg k n ζ) := Subgroup.mul_mem _ ⟨fF, rfl⟩ ⟨cF, rfl⟩
    have hgD_H := centerUnitsSubgroup_le_normalizerSubfieldUnits K hgD_mem
    have hucw : u = cD * w := Units.ext hu_eq
    have hw_eq : w = gD⁻¹ * h.1 := calc
      w = cD⁻¹ * u := by rw [hucw, inv_mul_cancel_left]
      _ = (fD * cD)⁻¹ * h.1 := by dsimp [u]; rw [mul_inv_rev, mul_assoc]
    have hw_H : w ∈ normalizerSubfieldUnits K :=
      hw_eq ▸ Subgroup.mul_mem _ (Subgroup.inv_mem _ hgD_H) h.2
    have hh_eq : h = ⟨gD, hgD_H⟩ * ⟨w, hw_H⟩ := Subtype.ext <| by
      change h.1 = gD * w; rw [hw_eq, mul_inv_cancel_left]
    exact hh_eq ▸ (mem_reducedNormalizerKernel_iff K v _).mpr
      ⟨⟨gD, hgD_H⟩, hgD_mem, ⟨w, hw_H⟩, hw_pos, rfl⟩
  · intro hh; obtain ⟨f, hf, w, hw, rfl⟩ := (mem_reducedNormalizerKernel_iff K v h).mp hh
    rw [Subgroup.coe_mul, unitVal_mul]; refine AddSubgroup.add_mem _ ?_ ?_
    · obtain ⟨c, hfc⟩ := (mem_centerUnitsSubgroup_iff _ _).mp hf
      change (f.1 : IteratedLaurentDivAlg k n ζ) =
        algebraMap (IteratedLaurentCenter k n ζ hζu) _ (c : _) at hfc
      have hmin : (algebraMap (IteratedLaurentCenter k n ζ hζu) (IteratedLaurentDivAlg k n ζ)
          (c : IteratedLaurentCenter k n ζ hζu)).support ⊆ centerValueSubgroup n :=
        (mem_iteratedLaurentCenter_iff hζu _).mp (c : IteratedLaurentCenter k n ζ hζu).2
      have hne : algebraMap (IteratedLaurentCenter k n ζ hζu) (IteratedLaurentDivAlg k n ζ)
          (c : IteratedLaurentCenter k n ζ hζu) ≠ 0 := hfc ▸ f.1.ne_zero
      have hval : unitVal v f.1 = (algebraMap (IteratedLaurentCenter k n ζ hζu)
          (IteratedLaurentDivAlg k n ζ) (c : IteratedLaurentCenter k n ζ hζu)).minSupp :=
        WithTop.coe_injective (by rw [coe_unitVal, hfc, minSuppVal_of_ne_zero hne])
      exact hval ▸ hmin (minSupp_mem_support hne)
    · have h0 : unitVal v w.1 = 0 := unitVal_eq_zero_of_mem_oneAddMaximalSubgroup v hw
      change unitVal v w.1 ∈ centerValueSubgroup n; rw [h0]; exact AddSubgroup.zero_mem _

/-- Descended injective homomorphism on `H / F^*(H ∩ (1 + 𝔪_D))` forming the row of `\eqref{ee}`.
-/
noncomputable def rowHom (hn : ∀ i, 0 < n i) {hζu : ζ ^ Finset.univ.lcm n = 1}
    (K : Subalgebra (IteratedLaurentCenter k n ζ hζu) (IteratedLaurentDivAlg k n ζ)) :
    ReducedNormalizerQuotient K (minSuppVal (k := k) (n := n) (ζ := ζ)) →*
      Multiplicative (∀ i : Fin r, ZMod (n i) × ZMod (n i)) :=
  QuotientGroup.lift (reducedNormalizerKernel K (minSuppVal (k := k) (n := n) (ζ := ζ)))
    (normalizerValHom hn K) (normalizerValHom_ker hn K).symm.le

/-- Evaluation of `rowHom` on coset representatives. -/
@[simp]
theorem rowHom_mk (hn : ∀ i, 0 < n i) {hζu : ζ ^ Finset.univ.lcm n = 1}
    (K : Subalgebra (IteratedLaurentCenter k n ζ hζu) (IteratedLaurentDivAlg k n ζ))
    (h : normalizerSubfieldUnits K) : rowHom hn K (QuotientGroup.mk h) = normalizerValHom hn K h :=
  rfl

/-- `rowHom` is injective (exactness of the row of `\eqref{ee}`). -/
theorem rowHom_injective (hn : ∀ i, 0 < n i) {hζu : ζ ^ Finset.univ.lcm n = 1}
    (K : Subalgebra (IteratedLaurentCenter k n ζ hζu) (IteratedLaurentDivAlg k n ζ)) :
    Function.Injective (rowHom hn K) := by
  rw [injective_iff_map_eq_one]; intro x hx
  induction x using QuotientGroup.induction_on with
  | H h =>
    rw [rowHom_mk, ← MonoidHom.mem_ker, normalizerValHom_ker hn K] at hx
    exact (QuotientGroup.eq_one_iff h).mpr hx

/-- The kernel of `rowHom` is trivial (`⊥`). -/
theorem rowHom_ker (hn : ∀ i, 0 < n i) {hζu : ζ ^ Finset.univ.lcm n = 1}
    (K : Subalgebra (IteratedLaurentCenter k n ζ hζu) (IteratedLaurentDivAlg k n ζ)) :
    (rowHom hn K).ker = ⊥ :=
  (MonoidHom.ker_eq_bot_iff (rowHom hn K)).mpr (rowHom_injective hn K)

/-- Key inclusion `F^*(H ∩ (1 + 𝔪_D)) ≤ K^* = ker(conjToGalHom)` via Henselian root lifting in
`1 + 𝔪_K` and root uniqueness in `1 + 𝔪_D`. -/
theorem reducedNormalizerKernel_le_conjToGalHom_ker (hn : ∀ i, 0 < n i)
    (hζ : IsPrimitiveRoot (ζ : k) (Finset.univ.lcm n)) {hζu : ζ ^ Finset.univ.lcm n = 1}
    (K : Subalgebra (IteratedLaurentCenter k n ζ hζu) (IteratedLaurentDivAlg k n ζ))
    (hmax : IsMaximalSubfield (IteratedLaurentCenter k n ζ hζu) K)
    (hgal : let _ : Field K := commSubalgebraField hmax.1 hmax.2.1
      IsGalois (IteratedLaurentCenter k n ζ hζu) K) :
    reducedNormalizerKernel K (minSuppVal (k := k) (n := n) (ζ := ζ)) ≤
      (conjToGalHom K hmax).ker := by
  let v := minSuppVal (k := k) (n := n) (ζ := ζ)
  let _ : Algebra.IsCentral (IteratedLaurentCenter k n ζ hζu) (IteratedLaurentDivAlg k n ζ) :=
    isCentral_of_center hn hζ
  let _ := fd_divAlg hn hζu
  let _ : Field K := commSubalgebraField hmax.1 hmax.2.1
  let _ : IsGalois (IteratedLaurentCenter k n ζ hζu) K := hgal
  let _ : FiniteDimensional (IteratedLaurentCenter k n ζ hζu) K :=
    @FiniteDimensional.of_injective (IteratedLaurentCenter k n ζ hζu) K _ _ _
      (IteratedLaurentDivAlg k n ζ)
      (inferInstance : DivisionRing (IteratedLaurentDivAlg k n ζ)).toAddCommGroup _
      K.val.toLinearMap Subtype.val_injective (fd_divAlg hn hζu)
  let _ : Algebra.IsAlgebraic (IteratedLaurentCenter k n ζ hζu) K :=
    Algebra.IsAlgebraic.of_finite _ K
  have hker := conjToGalHom_ker K hmax; rw [reducedNormalizerKernel_def, sup_le_iff]
  refine ⟨fun h hh ↦ ?_, fun h hh ↦ ?_⟩
  · rw [hker, Subgroup.mem_comap, Subgroup.coe_subtype]
    exact centerUnitsSubgroup_le_subfieldUnitsSubgroup K hh
  · rw [mem_principalUnitsInNormalizer_iff] at hh
    rw [hker, Subgroup.mem_comap, Subgroup.coe_subtype,
      mem_subfieldUnitsSubgroup_iff_of_isUnit hmax.2.1]
    let N := ∏ i : Fin r, n i
    have hcard : Nat.card (K ≃ₐ[IteratedLaurentCenter k n ζ hζu] K) = N := by
      rw [IsGalois.card_aut_eq_finrank]
      exact (isMaximalSubfield_iff_finrank_eq_deg.mp hmax).2.trans (deg_iteratedLaurentDivAlg hn hζ)
    have hpow_ker : h ^ N ∈ (conjToGalHom K hmax).ker := by
      rw [MonoidHom.mem_ker, map_pow, ← hcard, pow_card_eq_one']
    rw [hker, Subgroup.mem_comap, Subgroup.coe_subtype] at hpow_ker
    have hhN_memK :
        ((h.1 ^ N : (IteratedLaurentDivAlg k n ζ)ˣ) : IteratedLaurentDivAlg k n ζ) ∈ K := by
      simpa using hpow_ker.1
    have hhN_one : h.1 ^ N ∈ oneAddMaximalSubgroup v :=
      Subgroup.pow_mem (oneAddMaximalSubgroup v) hh N
    let vK : AddValuation K (WithTop (RlexIntVec r)) := v.comap K.val.toRingHom
    have hK_hens : IsHenselianValuedField vK :=
      (isHenselianValuedField_centerValuation hn hζu).comap_algebraic vK (by ext c; rfl)
    have hcharK : ringChar (ResidueField vK.toValuation.valuationSubring) =
        ringChar (ResidueField (centerValuationSubring (IteratedLaurentCenter k n ζ hζu) v)) :=
      ringChar_residueField_eq_of_comap_eq (by ext c; rfl)
    have hn_char := not_ringChar_residueField_dvd_prod hn hζ (hζu := hζu)
    let aK : Kˣ := Units.mk0 ⟨_, hhN_memK⟩ fun h0 ↦ (h.1 ^ N).ne_zero (congrArg Subtype.val h0)
    obtain ⟨bK, hbK_mem, hbK_pow⟩ :=
      oneAddMaximalSubgroup_pow_surjective vK hK_hens (hcharK ▸ hn_char) (hhN_one : aK ∈ _)
    let b : (IteratedLaurentDivAlg k n ζ)ˣ := Units.map K.val.toMonoidHom bK
    have hb_pow : b ^ N = h.1 ^ N := Units.ext <| by
      simpa [b, aK] using congrArg (fun u : Kˣ ↦ ((u : K) : IteratedLaurentDivAlg k n ζ)) hbK_pow
    obtain ⟨r₀, _, hr₀_uniq⟩ := lemma2_unique_nth_root v
      (isHenselianValuedField_centerValuation hn hζu) (index_iteratedLaurentDivAlg hn hζ)
      hn_char (h.1 ^ N) hhN_one
    exact ((hr₀_uniq h.1 ⟨hh, rfl⟩).trans (hr₀_uniq b ⟨hbK_mem, hb_pow⟩).symm) ▸ (bK : K).2

/-- Descended homomorphism `H / F^*(H ∩ (1 + 𝔪_D)) →* Gal(K/F)` forming the column of `\eqref{ee}`.
-/
noncomputable def colHom (hn : ∀ i, 0 < n i) (hζ : IsPrimitiveRoot (ζ : k) (Finset.univ.lcm n))
    {hζu : ζ ^ Finset.univ.lcm n = 1}
    (K : Subalgebra (IteratedLaurentCenter k n ζ hζu) (IteratedLaurentDivAlg k n ζ))
    (hmax : IsMaximalSubfield (IteratedLaurentCenter k n ζ hζu) K)
    (hgal : let _ : Field K := commSubalgebraField hmax.1 hmax.2.1
      IsGalois (IteratedLaurentCenter k n ζ hζu) K) :
    ReducedNormalizerQuotient K (minSuppVal (k := k) (n := n) (ζ := ζ)) →*
      (K ≃ₐ[IteratedLaurentCenter k n ζ hζu] K) :=
  QuotientGroup.lift (reducedNormalizerKernel K (minSuppVal (k := k) (n := n) (ζ := ζ)))
    (conjToGalHom K hmax) (reducedNormalizerKernel_le_conjToGalHom_ker hn hζ K hmax hgal)

/-- Evaluation of `colHom` on coset representatives. -/
@[simp]
theorem colHom_mk (hn : ∀ i, 0 < n i) (hζ : IsPrimitiveRoot (ζ : k) (Finset.univ.lcm n))
    {hζu : ζ ^ Finset.univ.lcm n = 1}
    (K : Subalgebra (IteratedLaurentCenter k n ζ hζu) (IteratedLaurentDivAlg k n ζ))
    (hmax : IsMaximalSubfield (IteratedLaurentCenter k n ζ hζu) K)
    (hgal : let _ : Field K := commSubalgebraField hmax.1 hmax.2.1
      IsGalois (IteratedLaurentCenter k n ζ hζu) K) (h : normalizerSubfieldUnits K) :
    colHom hn hζ K hmax hgal (QuotientGroup.mk h) = conjToGalHom K hmax h := rfl

/-- `colHom` is surjective (exactness of the column of `\eqref{ee}`). -/
theorem colHom_surjective (hn : ∀ i, 0 < n i) (hζ : IsPrimitiveRoot (ζ : k) (Finset.univ.lcm n))
    {hζu : ζ ^ Finset.univ.lcm n = 1}
    (K : Subalgebra (IteratedLaurentCenter k n ζ hζu) (IteratedLaurentDivAlg k n ζ))
    (hmax : IsMaximalSubfield (IteratedLaurentCenter k n ζ hζu) K)
    (hgal : let _ : Field K := commSubalgebraField hmax.1 hmax.2.1
      IsGalois (IteratedLaurentCenter k n ζ hζu) K) :
    Function.Surjective (colHom hn hζ K hmax hgal) := by
  let _ : Algebra.IsCentral (IteratedLaurentCenter k n ζ hζu) (IteratedLaurentDivAlg k n ζ) :=
    isCentral_of_center hn hζ
  let _ := fd_divAlg hn hζu
  intro σ; obtain ⟨h, hh⟩ := conjToGalHom_surjective K hmax σ; exact ⟨QuotientGroup.mk h, hh⟩

/-- The range of `colHom` is `⊤`. -/
theorem colHom_range (hn : ∀ i, 0 < n i) (hζ : IsPrimitiveRoot (ζ : k) (Finset.univ.lcm n))
    {hζu : ζ ^ Finset.univ.lcm n = 1}
    (K : Subalgebra (IteratedLaurentCenter k n ζ hζu) (IteratedLaurentDivAlg k n ζ))
    (hmax : IsMaximalSubfield (IteratedLaurentCenter k n ζ hζu) K)
    (hgal : let _ : Field K := commSubalgebraField hmax.1 hmax.2.1
      IsGalois (IteratedLaurentCenter k n ζ hζu) K) :
    (colHom hn hζ K hmax hgal).range = ⊤ :=
  MonoidHom.range_eq_top.mpr (colHom_surjective hn hζ K hmax hgal)

/-- The quotient `H / F^*(H ∩ (1 + 𝔪_D))` is abelian. -/
theorem reducedNormalizerQuotient_mul_comm (hn : ∀ i, 0 < n i) {hζu : ζ ^ Finset.univ.lcm n = 1}
    (K : Subalgebra (IteratedLaurentCenter k n ζ hζu) (IteratedLaurentDivAlg k n ζ))
    (x y : ReducedNormalizerQuotient K (minSuppVal (k := k) (n := n) (ζ := ζ))) :
    x * y = y * x := by
  apply rowHom_injective hn K; rw [map_mul, map_mul, mul_comm]

/-- The Galois group `K ≃ₐ[F] K` of a maximal Galois subfield `K` of `IteratedLaurentDivAlg k n ζ`
is abelian. -/
theorem galoisGroup_mul_comm (hn : ∀ i, 0 < n i) (hζ : IsPrimitiveRoot (ζ : k) (Finset.univ.lcm n))
    {hζu : ζ ^ Finset.univ.lcm n = 1}
    (K : Subalgebra (IteratedLaurentCenter k n ζ hζu) (IteratedLaurentDivAlg k n ζ))
    (hmax : IsMaximalSubfield (IteratedLaurentCenter k n ζ hζu) K)
    (hgal : let _ : Field K := commSubalgebraField hmax.1 hmax.2.1
      IsGalois (IteratedLaurentCenter k n ζ hζu) K)
    (σ τ : K ≃ₐ[IteratedLaurentCenter k n ζ hζu] K) : σ * τ = τ * σ := by
  obtain ⟨x, rfl⟩ := colHom_surjective hn hζ K hmax hgal σ
  obtain ⟨y, rfl⟩ := colHom_surjective hn hζ K hmax hgal τ
  rw [← map_mul, ← map_mul, reducedNormalizerQuotient_mul_comm hn K x y]

/-- Exact diagram of group homomorphisms: `rowHom` is injective, `colHom` is surjective, and both
`ReducedNormalizerQuotient` and `K ≃ₐ[F] K` are abelian. -/
theorem prop3_exact_diagram (hn : ∀ i, 0 < n i) (hζ : IsPrimitiveRoot (ζ : k) (Finset.univ.lcm n))
    {hζu : ζ ^ Finset.univ.lcm n = 1}
    (K : Subalgebra (IteratedLaurentCenter k n ζ hζu) (IteratedLaurentDivAlg k n ζ))
    (hmax : IsMaximalSubfield (IteratedLaurentCenter k n ζ hζu) K)
    (hgal : let _ : Field K := commSubalgebraField hmax.1 hmax.2.1
      IsGalois (IteratedLaurentCenter k n ζ hζu) K) :
    Function.Injective (rowHom hn K) ∧ (rowHom hn K).ker = ⊥ ∧
      Function.Surjective (colHom hn hζ K hmax hgal) ∧ (colHom hn hζ K hmax hgal).range = ⊤ ∧
      (∀ x y : ReducedNormalizerQuotient K (minSuppVal (k := k) (n := n) (ζ := ζ)),
        x * y = y * x) ∧
      (∀ σ τ : K ≃ₐ[IteratedLaurentCenter k n ζ hζu] K, σ * τ = τ * σ) :=
  ⟨rowHom_injective hn K, rowHom_ker hn K, colHom_surjective hn hζ K hmax hgal,
    colHom_range hn hζ K hmax hgal, reducedNormalizerQuotient_mul_comm hn K,
    galoisGroup_mul_comm hn hζ K hmax hgal⟩

/-- Variant of `prop3_exact_diagram` under $n_i \ge 2$ for all $i$. -/
theorem prop3_exact_diagram_of_two_le (hn : ∀ i, 2 ≤ n i)
    (hζ : IsPrimitiveRoot (ζ : k) (Finset.univ.lcm n)) {hζu : ζ ^ Finset.univ.lcm n = 1}
    (K : Subalgebra (IteratedLaurentCenter k n ζ hζu) (IteratedLaurentDivAlg k n ζ))
    (hmax : IsMaximalSubfield (IteratedLaurentCenter k n ζ hζu) K)
    (hgal : let _ : Field K := commSubalgebraField hmax.1 hmax.2.1
      IsGalois (IteratedLaurentCenter k n ζ hζu) K) :
    Function.Injective (rowHom (fun i ↦ by have := hn i; omega) K) ∧
      (rowHom (fun i ↦ by have := hn i; omega) K).ker = ⊥ ∧
      Function.Surjective (colHom (fun i ↦ by have := hn i; omega) hζ K hmax hgal) ∧
      (colHom (fun i ↦ by have := hn i; omega) hζ K hmax hgal).range = ⊤ ∧
      (∀ x y : ReducedNormalizerQuotient K (minSuppVal (k := k) (n := n) (ζ := ζ)),
        x * y = y * x) ∧
      (∀ σ τ : K ≃ₐ[IteratedLaurentCenter k n ζ hζu] K, σ * τ = τ * σ) :=
  prop3_exact_diagram (fun i ↦ by have := hn i; omega) hζ K hmax hgal

/-- Corollary for `IsGCrossedProduct`: any crossed-product Galois group `G` of
`IteratedLaurentDivAlg k n ζ` is abelian and is a homomorphic image of a subgroup of
`Multiplicative (∀ i : Fin r, ZMod (n i) × ZMod (n i))`. -/
theorem isGCrossedProduct_comm_and_quotient_of_subgroup (hn : ∀ i, 0 < n i)
    (hζ : IsPrimitiveRoot (ζ : k) (Finset.univ.lcm n)) {hζu : ζ ^ Finset.univ.lcm n = 1}
    {G : Type*} [Group G]
    (hG : IsGCrossedProduct (IteratedLaurentCenter k n ζ hζu) (IteratedLaurentDivAlg k n ζ) G) :
    (∀ g₁ g₂ : G, g₁ * g₂ = g₂ * g₁) ∧
      ∃ (Q : Subgroup (Multiplicative (∀ i : Fin r, ZMod (n i) × ZMod (n i))))
        (φ : Q →* G), Function.Surjective φ := by
  obtain ⟨K, hmax, hgal, ⟨eG⟩⟩ := hG
  have hcomm : ∀ g₁ g₂ : G, g₁ * g₂ = g₂ * g₁ := fun g₁ g₂ ↦ by
    obtain ⟨σ₁, rfl⟩ := eG.surjective g₁; obtain ⟨σ₂, rfl⟩ := eG.surjective g₂
    rw [← map_mul, ← map_mul, galoisGroup_mul_comm hn hζ K hmax hgal σ₁ σ₂]
  let eRow := MonoidHom.ofInjective (rowHom_injective hn K)
  exact ⟨hcomm, (rowHom hn K).range,
    eG.toMonoidHom.comp ((colHom hn hζ K hmax hgal).comp eRow.symm.toMonoidHom),
    eG.surjective.comp ((colHom_surjective hn hζ K hmax hgal).comp eRow.symm.surjective)⟩

/-- Variant of `isGCrossedProduct_comm_and_quotient_of_subgroup` under $n_i \ge 2$ for all $i$. -/
theorem isGCrossedProduct_comm_and_quotient_of_subgroup_of_two_le (hn : ∀ i, 2 ≤ n i)
    (hζ : IsPrimitiveRoot (ζ : k) (Finset.univ.lcm n)) {hζu : ζ ^ Finset.univ.lcm n = 1}
    {G : Type*} [Group G]
    (hG : IsGCrossedProduct (IteratedLaurentCenter k n ζ hζu) (IteratedLaurentDivAlg k n ζ) G) :
    (∀ g₁ g₂ : G, g₁ * g₂ = g₂ * g₁) ∧
      ∃ (Q : Subgroup (Multiplicative (∀ i : Fin r, ZMod (n i) × ZMod (n i))))
        (φ : Q →* G), Function.Surjective φ :=
  isGCrossedProduct_comm_and_quotient_of_subgroup (fun i ↦ by have := hn i; omega) hζ hG

end ExactDiagramProp3

/-! ### 4. Abelian `p`-torsion comparison lemmas for `D₁` and `D₂` -/

section TorsionRankComparison

open IteratedLaurentDivAlg

private theorem card_pow_eq_one_eq_card_quotient_range (M : Type*) [CommGroup M] [Finite M]
    (p : ℕ) :
    Nat.card {x : M // x ^ p = 1} = Nat.card (M ⧸ (powMonoidHom (α := M) p).range) := by
  let f : M →* M := powMonoidHom p
  have h1 : Nat.card M = Nat.card (M ⧸ f.ker) * Nat.card f.ker := by
    rw [mul_comm]; exact (Subgroup.card_mul_index f.ker).symm
  have h2 : Nat.card M = Nat.card (M ⧸ f.range) * Nat.card f.range := by
    rw [mul_comm]; exact (Subgroup.card_mul_index f.range).symm
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv] at h1
  have heq : Nat.card f.ker * Nat.card f.range = Nat.card (M ⧸ f.range) * Nat.card f.range := by
    rw [mul_comm (Nat.card f.ker), ← h1, h2]
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos heq

private theorem card_pow_eq_one_le_of_surjective {Q G : Type*} [CommGroup Q] [Finite Q]
    [CommGroup G] [Finite G] (φ : Q →* G) (hφ : Function.Surjective φ) (p : ℕ) :
    Nat.card {g : G // g ^ p = 1} ≤ Nat.card {q : Q // q ^ p = 1} := by
  rw [card_pow_eq_one_eq_card_quotient_range G p, card_pow_eq_one_eq_card_quotient_range Q p]
  let π : G →* G ⧸ (powMonoidHom (α := G) p).range := QuotientGroup.mk' _
  have hle : (powMonoidHom (α := Q) p).range ≤ (π.comp φ).ker := by
    rintro _ ⟨q, rfl⟩
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    exact ⟨φ q, (φ.map_pow q p).symm⟩
  refine Nat.card_le_card_of_surjective (QuotientGroup.lift _ (π.comp φ) hle) fun y ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ y; obtain ⟨q, rfl⟩ := hφ g
  exact ⟨QuotientGroup.mk q, rfl⟩

private theorem card_zmod_nsmul_eq_zero {p N : ℕ} (hp : p.Prime) (hN : 0 < N) (hdvd : p ∣ N) :
    Nat.card {a : ZMod N // p • a = 0} = p := by
  have _ : NeZero N := ⟨hN.ne'⟩; let d := N / p
  have hpd : p * d = N := Nat.mul_div_cancel' hdvd
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd hN hdvd) hp.pos
  let e : Fin p ≃ {a : ZMod N // p • a = 0} :=
    { toFun := fun i ↦ ⟨((i.1 * d : ℕ) : ZMod N), by
        rw [nsmul_eq_mul, ← Nat.cast_mul, show p * (i.1 * d) = (p * d) * i.1 by ring, hpd,
          Nat.cast_mul, ZMod.natCast_self, zero_mul]⟩
      invFun := fun a ↦ ⟨a.1.val / d, Nat.div_lt_of_lt_mul (by
        rw [mul_comm, hpd]; exact ZMod.val_lt a.1)⟩
      left_inv := fun i ↦ Fin.ext <| by
        have hid : i.1 * d < N := hpd ▸ Nat.mul_lt_mul_of_pos_right i.2 hd_pos
        dsimp only; rw [ZMod.val_natCast_of_lt hid, Nat.mul_div_cancel _ hd_pos]
      right_inv := fun a ↦ Subtype.ext <| by
        have h0 : ((p * a.1.val : ℕ) : ZMod N) = 0 := by simpa [nsmul_eq_mul] using a.2
        have hNdvd : p * d ∣ p * a.1.val :=
          hpd.symm ▸ (ZMod.natCast_eq_zero_iff (p * a.1.val) N).mp h0
        dsimp only; rw [Nat.div_mul_cancel ((Nat.mul_dvd_mul_iff_left hp.pos).mp hNdvd),
          ZMod.natCast_zmod_val] }
  rw [Nat.card_congr e.symm, Nat.card_fin]

private theorem not_prime_sq_dvd_prod_primeFactors {p N : ℕ} (hp : p.Prime) :
    ¬ (p ^ 2 ∣ ∏ q ∈ N.primeFactors, q) := by
  intro hsq
  by_cases hp_mem : p ∈ N.primeFactors
  · rw [← Finset.mul_prod_erase N.primeFactors (fun q ↦ q) hp_mem] at hsq
    have hdvd : p ∣ ∏ q ∈ N.primeFactors.erase p, q :=
      (Nat.mul_dvd_mul_iff_left hp.pos).mp (by simpa [sq] using hsq)
    obtain ⟨q, hq_mem, hq_dvd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
    exact (Finset.mem_erase.mp hq_mem).1 ((Nat.prime_dvd_prime_iff_eq hp
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq_mem))).mp hq_dvd).symm
  · obtain ⟨q, hq_mem, hq_dvd⟩ :=
      (hp.prime.dvd_finsetProd_iff _).mp ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq)
    exact hp_mem (((Nat.prime_dvd_prime_iff_eq hp
      (Nat.prime_of_mem_primeFactors hq_mem)).mp hq_dvd) ▸ hq_mem)

private theorem equiv_of_finset_map_eq {α β : Type*} {f : α → ℕ} {g : β → ℕ}
    (A : Finset α) (B : Finset β) (hmap : A.val.map f = B.val.map g) :
    ∃ e : A ≃ B, ∀ x : A, f x.1 = g (e x).1 := by
  classical
  induction A using Finset.induction_on generalizing B with
  | empty =>
    have hB : B = ∅ := Finset.val_eq_zero.mp (Multiset.map_eq_zero.mp hmap.symm)
    subst hB; exact ⟨Equiv.equivOfIsEmpty _ _, fun x ↦ isEmptyElim x⟩
  | @insert a s has ih =>
    have hfa_mem : f a ∈ B.val.map g := by
      rw [← hmap, Finset.insert_val_of_notMem has, Multiset.map_cons]
      exact Multiset.mem_cons_self _ _
    obtain ⟨b, hbB, hgb⟩ := Multiset.mem_map.mp hfa_mem
    have hsmap : s.val.map f = (B.erase b).val.map g := (Multiset.cons_inj_right (f a)).mp <| by
      rw [← Multiset.map_cons, ← Finset.insert_val_of_notMem has, hmap, ← hgb,
        ← Multiset.map_cons, ← Finset.insert_val_of_notMem (Finset.notMem_erase b B),
        Finset.insert_erase hbB]
    obtain ⟨e', he'⟩ := ih (B.erase b) hsmap
    refine ⟨{
      toFun := fun x ↦ if hx : x.1 = a then ⟨b, hbB⟩ else
        ⟨(e' ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩).1, Finset.mem_of_mem_erase (e' _).2⟩
      invFun := fun y ↦ if hy : y.1 = b then ⟨a, Finset.mem_insert_self a s⟩ else
        ⟨(e'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).1, Finset.mem_insert_of_mem (e'.symm _).2⟩
      left_inv := fun x ↦ Subtype.ext <| by
        by_cases hx : x.1 = a
        · simp [hx]
        · have hyb :=
            (Finset.mem_erase.mp (e' ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩).2).1
          simp [hx, hyb]
      right_inv := fun y ↦ Subtype.ext <| by
        by_cases hy : y.1 = b
        · simp [hy]
        · have hxa : (e'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).1 ≠ a :=
            fun h0 ↦ has (h0 ▸ (e'.symm _).2)
          simp [hy, hxa] }, fun x ↦ ?_⟩
    by_cases hx : x.1 = a
    · simp [hx, hgb]
    · simp only [Equiv.coe_fn_mk, dite_eq_right hx]
      exact he' ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩

private theorem pow_eq_one_of_surjective_zmod_prod {r : ℕ} {n : Fin r → ℕ} {G : Type*} [Group G]
    (Q : Subgroup (Multiplicative (∀ i : Fin r, ZMod (n i) × ZMod (n i))))
    (φ : Q →* G) (hφ : Function.Surjective φ) {M : ℕ} (hM : ∀ i, n i ∣ M) (g : G) :
    g ^ M = 1 := by
  obtain ⟨q, rfl⟩ := hφ g; rw [← map_pow]
  have hq : q ^ M = 1 := Subtype.ext <| by
    apply Multiplicative.toAdd.injective
    rw [SubmonoidClass.coe_pow, Subgroup.coe_one, toAdd_pow, toAdd_one]
    ext i <;> simp [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff M (n i)).mpr (hM i)]
  rw [hq, map_one]

/-- In the prime-tuple case $D_1 = \Delta_{2r}(k; p_1, \dots, p_r)$, if $p^3 \mid \prod_i p_i$
and $D_1$ is a $G$-crossed product, then $|\{g \in G : g^p = 1\}| \ge p^3$. -/
theorem isGCrossedProduct_prime_tuple_torsion_card_ge {k : Type u} [Field k] {r : ℕ}
    {n : Fin r → ℕ} {ζ : kˣ} (hn : ∀ i, (n i).Prime)
    (hζ : IsPrimitiveRoot (ζ : k) (Finset.univ.lcm n)) {hζu : ζ ^ Finset.univ.lcm n = 1}
    {G : Type*} [Group G]
    (hG : IsGCrossedProduct (IteratedLaurentCenter k n ζ hζu) (IteratedLaurentDivAlg k n ζ) G)
    {p : ℕ} (hp : p.Prime) (hp3 : p ^ 3 ∣ ∏ i : Fin r, n i) :
    p ^ 3 ≤ Nat.card {g : G // g ^ p = 1} := by
  have hn_pos : ∀ i, 0 < n i := fun i ↦ (hn i).pos
  let _ : Algebra.IsCentral (IteratedLaurentCenter k n ζ hζu) (IteratedLaurentDivAlg k n ζ) :=
    isCentral_of_center hn_pos hζ
  let _ := fd_divAlg hn_pos hζu
  obtain ⟨_, hcard⟩ := card_eq_deg_of_isGCrossedProduct hG
  have hcard_eq : Nat.card G = ∏ i : Fin r, n i :=
    hcard.trans (deg_iteratedLaurentDivAlg hn_pos hζ)
  obtain ⟨hcomm, Q, φ, hφ⟩ := isGCrossedProduct_comm_and_quotient_of_subgroup hn_pos hζ hG
  let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := hcomm }
  let N := ∏ i : Fin r, n i
  have hN_ne : N ≠ 0 := (Finset.prod_pos fun i _ ↦ hn_pos i).ne'
  let a := N.factorization p; let m' := N / p ^ a
  have ha_ge : 3 ≤ a := (hp.pow_dvd_iff_le_factorization hN_ne).mp hp3
  have hpa_m' : p ^ a * m' = N := Nat.mul_div_cancel' (Nat.ordProj_dvd N p)
  have hnot_pm' : ¬ (p ∣ m') := by
    rintro ⟨t, ht⟩
    exact Nat.lt_irrefl a ((hp.pow_dvd_iff_le_factorization hN_ne).mp
      ⟨t, by rw [pow_succ, mul_assoc, ← ht, hpa_m']⟩)
  have hdiv_all : ∀ i : Fin r, n i ∣ p * m' := fun i ↦ by
    have hni_dvd : n i ∣ p ^ a * m' :=
      hpa_m'.symm ▸ (Finset.dvd_prod_of_mem n (Finset.mem_univ i) : n i ∣ N)
    rcases (hn i).dvd_mul.mp hni_dvd with hpa | hm'
    · exact ((Nat.prime_dvd_prime_iff_eq (hn i) hp).mp ((hn i).dvd_of_dvd_pow hpa)) ▸
        dvd_mul_right p m'
    · exact hm'.trans (dvd_mul_left m' p)
  have hpow_pm' := pow_eq_one_of_surjective_zmod_prod Q φ hφ hdiv_all
  let μ : G →* G := powMonoidHom m'
  have him_le : ∀ y ∈ μ.range, y ^ p = 1 := by
    rintro _ ⟨g, rfl⟩; change (g ^ m') ^ p = 1; rw [← pow_mul, mul_comm m' p, hpow_pm']
  have hker_not_dvd : ¬ (p ∣ Nat.card μ.ker) := fun hpk ↦ by
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hpk
    exact hnot_pm' (hx ▸ orderOf_dvd_of_pow_eq_one (Subtype.ext (x.2 : (x : G) ^ m' = 1)))
  have hcop : Nat.Coprime (p ^ a) (Nat.card μ.ker) :=
    (hp.coprime_iff_not_dvd.mpr hker_not_dvd).pow_left a
  have hlag : Nat.card G = Nat.card μ.range * Nat.card μ.ker := by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange μ).toEquiv, mul_comm]
    exact (Subgroup.card_mul_index μ.ker).symm
  have hpa_dvd : p ^ a ∣ Nat.card μ.range := by
    refine hcop.dvd_of_dvd_mul_right ?_
    rw [← hlag, hcard_eq]; change p ^ a ∣ N; rw [← hpa_m']; exact dvd_mul_right _ _
  have hrange_le : Nat.card μ.range ≤ Nat.card {g : G // g ^ p = 1} :=
    Nat.card_le_card_of_injective (fun y : μ.range ↦ ⟨y.1, him_le y.1 y.2⟩)
      fun _ _ hab ↦ Subtype.ext (congrArg (fun z : {g : G // g ^ p = 1} ↦ z.1) hab)
  exact (Nat.pow_le_pow_right hp.pos ha_ge).trans
    ((Nat.le_of_dvd Nat.card_pos hpa_dvd).trans hrange_le)

/-- In the prime-tuple case $D_1 = \Delta_{2r}(k; p_1, \dots, p_r)$, any crossed-product Galois
group $G$ satisfies $G \cong \bigoplus_{i=1}^r \mathbb{Z}_{p_i}$. -/
theorem isGCrossedProduct_prime_tuple_mulEquiv_zmod {k : Type u} [Field k] {r : ℕ}
    {n : Fin r → ℕ} {ζ : kˣ} (hn : ∀ i, (n i).Prime)
    (hζ : IsPrimitiveRoot (ζ : k) (Finset.univ.lcm n)) {hζu : ζ ^ Finset.univ.lcm n = 1}
    {G : Type*} [Group G]
    (hG : IsGCrossedProduct (IteratedLaurentCenter k n ζ hζu) (IteratedLaurentDivAlg k n ζ) G) :
    Nonempty (G ≃* Multiplicative (∀ i : Fin r, ZMod (n i))) := by
  have hn_pos : ∀ i, 0 < n i := fun i ↦ (hn i).pos
  let _ : Algebra.IsCentral (IteratedLaurentCenter k n ζ hζu) (IteratedLaurentDivAlg k n ζ) :=
    isCentral_of_center hn_pos hζ
  let _ := fd_divAlg hn_pos hζu
  obtain ⟨_, hcard⟩ := card_eq_deg_of_isGCrossedProduct hG
  have hcard_eq : Nat.card G = ∏ i : Fin r, n i :=
    hcard.trans (deg_iteratedLaurentDivAlg hn_pos hζ)
  obtain ⟨hcomm, Q, φ, hφ⟩ := isGCrossedProduct_comm_and_quotient_of_subgroup hn_pos hζ hG
  let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := hcomm }
  let N := ∏ i : Fin r, n i
  have hN_ne : N ≠ 0 := (Finset.prod_pos fun i _ ↦ hn_pos i).ne'
  let M := ∏ q ∈ N.primeFactors, q
  have hdiv_all : ∀ i : Fin r, n i ∣ M := fun i ↦ Finset.dvd_prod_of_mem id
    (Nat.mem_primeFactors.mpr ⟨hn i, Finset.dvd_prod_of_mem n (Finset.mem_univ i), hN_ne⟩)
  have hpow_M := pow_eq_one_of_surjective_zmod_prod Q φ hφ hdiv_all
  obtain ⟨ι, hι, q, hq, e_exp, ⟨eG⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite (Additive G)
  let ι' := {j : ι // e_exp j ≠ 0}
  let eProd : (⨁ j : ι, ZMod (q j ^ e_exp j)) ≃+ (∀ j : ι', ZMod (q j.1 ^ e_exp j.1)) :=
    (DirectSum.addEquivProd _).trans
      { toFun := fun f j ↦ f j.1
        invFun := fun f j ↦ if hj : e_exp j = 0 then 0 else f ⟨j, hj⟩
        left_inv := fun f ↦ funext fun j ↦ by
          by_cases hj : e_exp j = 0
          · have _ : Subsingleton (ZMod (q j ^ e_exp j)) := by
              rw [hj, pow_zero]; exact ZMod.subsingleton_iff.mpr rfl
            exact Subsingleton.elim _ _
          · simp [hj]
        right_inv := fun f ↦ funext fun j ↦ by dsimp only; rw [dite_eq_right j.2]
        map_add' := fun _ _ ↦ rfl }
  let eA := eG.trans eProd
  have he_one : ∀ j : ι', e_exp j.1 = 1 := fun j ↦ by
    classical
    let v : ∀ l : ι', ZMod (q l.1 ^ e_exp l.1) := Pi.single j 1
    have hMv : M • v = 0 := by
      have h0 : M • eA.symm v = 0 := hpow_M (Multiplicative.ofAdd (Additive.toMul (eA.symm v)))
      simpa using congrArg eA h0
    have hMj : (M : ZMod (q j.1 ^ e_exp j.1)) = 0 := by
      simpa [v, Pi.single_eq_same, nsmul_eq_mul] using congrFun hMv j
    by_contra hne
    exact not_prime_sq_dvd_prod_primeFactors (hq j.1)
      ((pow_dvd_pow (q j.1) (by have := j.2; omega : 2 ≤ e_exp j.1)).trans
        ((ZMod.natCast_eq_zero_iff M _).mp hMj))
  let eA1 : Additive G ≃+ (∀ j : ι', ZMod (q j.1)) := eA.trans
    (AddEquiv.piCongrRight fun j ↦ (ZMod.ringEquivCongr (by rw [he_one j, pow_one])).toAddEquiv)
  have hprod_eq : ∏ i : Fin r, n i = ∏ j : ι', q j.1 := by
    have h1 : Nat.card G = Nat.card (∀ j : ι', ZMod (q j.1)) := Nat.card_congr eA1.toEquiv
    rw [hcard_eq, Nat.card_pi] at h1
    refine h1.trans (Finset.prod_congr rfl fun j _ ↦ ?_)
    have _ : NeZero (q j.1) := ⟨(hq j.1).ne_zero⟩; exact Nat.card_zmod (q j.1)
  have hperm : ((Finset.univ : Finset (Fin r)).val.map n) =
      ((Finset.univ : Finset ι').val.map (fun j : ι' ↦ q j.1)) := by
    let l₁ := (Finset.univ : Finset (Fin r)).toList.map n
    let l₂ := (Finset.univ : Finset ι').toList.map (fun j : ι' ↦ q j.1)
    have hl₁ : l₁.prod = N := by
      dsimp only [l₁]; rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    have hl₂ : l₂.prod = N := by
      dsimp only [l₂]; rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
      exact hprod_eq.symm
    have hp₁ := Nat.primeFactorsList_unique hl₁
      (fun p hp ↦ by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp; exact hn i)
    have hp₂ := Nat.primeFactorsList_unique hl₂
      (fun p hp ↦ by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp; exact hq j.1)
    have hcoe : (l₁ : Multiset ℕ) = (l₂ : Multiset ℕ) := Quotient.sound (hp₁.trans hp₂.symm)
    dsimp only [l₁, l₂] at hcoe
    rwa [← Multiset.map_coe, ← Multiset.map_coe, Finset.coe_toList, Finset.coe_toList] at hcoe
  obtain ⟨σ, hσ⟩ := equiv_of_finset_map_eq Finset.univ Finset.univ hperm
  let σ₀ : Fin r ≃ ι' :=
    { toFun := fun i ↦ (σ ⟨i, Finset.mem_univ i⟩).1
      invFun := fun j ↦ (σ.symm ⟨j, Finset.mem_univ j⟩).1
      left_inv := fun i ↦ congrArg Subtype.val (σ.left_inv ⟨i, Finset.mem_univ i⟩)
      right_inv := fun j ↦ congrArg Subtype.val (σ.right_inv ⟨j, Finset.mem_univ j⟩) }
  have hσ₀ : ∀ i : Fin r, n i = q (σ₀ i).1 := fun i ↦ hσ ⟨i, Finset.mem_univ i⟩
  let eZ : (∀ j : ι', ZMod (q j.1)) ≃+ (∀ i : Fin r, ZMod (n i)) :=
    (RingEquiv.piCongrLeft (fun j ↦ ZMod (q j.1)) σ₀).symm.toAddEquiv.trans
      (AddEquiv.piCongrRight fun i ↦ (ZMod.ringEquivCongr (hσ₀ i).symm).toAddEquiv)
  exact ⟨MulEquiv.toAdditive.symm (eA1.trans eZ)⟩

/-- In the single-factor case $D_2 = \Delta_2(k; N)$ (`r = 1`), if $p$ is a prime dividing
$n_0$ and $D_2$ is a $G$-crossed product, then $|\{g \in G : g^p = 1\}| \le p^2$. -/
theorem isGCrossedProduct_single_factor_torsion_card_le {k : Type u} [Field k]
    {n : Fin 1 → ℕ} {ζ : kˣ} (hn : 0 < n 0)
    (hζ : IsPrimitiveRoot (ζ : k) (Finset.univ.lcm n)) {hζu : ζ ^ Finset.univ.lcm n = 1}
    {G : Type*} [Group G]
    (hG : IsGCrossedProduct (IteratedLaurentCenter k n ζ hζu) (IteratedLaurentDivAlg k n ζ) G)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ n 0) :
    Nat.card {g : G // g ^ p = 1} ≤ p ^ 2 := by
  have hn_pos : ∀ i : Fin 1, 0 < n i := fun i ↦ by fin_cases i; exact hn
  let _ : Algebra.IsCentral (IteratedLaurentCenter k n ζ hζu) (IteratedLaurentDivAlg k n ζ) :=
    isCentral_of_center hn_pos hζ
  let _ := fd_divAlg hn_pos hζu
  obtain ⟨_, _⟩ := card_eq_deg_of_isGCrossedProduct hG
  obtain ⟨hcomm, Q, φ, hφ⟩ := isGCrossedProduct_comm_and_quotient_of_subgroup hn_pos hζ hG
  let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := hcomm }
  have _ : ∀ i : Fin 1, NeZero (n i) := fun i ↦ by fin_cases i; exact ⟨hn.ne'⟩
  have hleQ := card_pow_eq_one_le_of_surjective φ hφ p
  let ι : {q : Q // q ^ p = 1} →
      {a : ZMod (n 0) // p • a = 0} × {b : ZMod (n 0) // p • b = 0} := fun q ↦
    let v := Multiplicative.toAdd (q.1 : Multiplicative (∀ i : Fin 1, ZMod (n i) × ZMod (n i)))
    have hv : p • v = 0 := by
      have hq : ((q.1 ^ p : Q) : Multiplicative (∀ i : Fin 1, ZMod (n i) × ZMod (n i))) = 1 := by
        rw [q.2, Subgroup.coe_one]
      rw [Subgroup.coe_pow] at hq; simpa [v, toAdd_pow] using congrArg Multiplicative.toAdd hq
    (⟨(v 0).1, congrArg Prod.fst (congrFun hv 0)⟩, ⟨(v 0).2, congrArg Prod.snd (congrFun hv 0)⟩)
  have hι_inj : Function.Injective ι := fun a b hab ↦ by
    apply Subtype.ext; apply Subtype.ext; apply Multiplicative.toAdd.injective
    refine funext fun i ↦ ?_; fin_cases i; refine Prod.ext ?_ ?_
    · simpa [ι] using congrArg (fun z ↦ z.1.1) hab
    · simpa [ι] using congrArg (fun z ↦ z.2.1) hab
  have hprod : Nat.card ({a : ZMod (n 0) // p • a = 0} × {b : ZMod (n 0) // p • b = 0}) = p ^ 2 :=
    by rw [Nat.card_prod, card_zmod_nsmul_eq_zero hp hn hdvd, sq]
  exact hleQ.trans ((Nat.card_le_card_of_injective ι hι_inj).trans hprod.le)

/-- Variant of `isGCrossedProduct_single_factor_torsion_card_le` for arbitrary `r : ℕ` with
`hr : r = 1`. -/
theorem isGCrossedProduct_r_eq_one_torsion_card_le {k : Type u} [Field k] {r : ℕ} (hr : r = 1)
    {n : Fin r → ℕ} {ζ : kˣ} (hn : ∀ i, 0 < n i)
    (hζ : IsPrimitiveRoot (ζ : k) (Finset.univ.lcm n)) {hζu : ζ ^ Finset.univ.lcm n = 1}
    {G : Type*} [Group G]
    (hG : IsGCrossedProduct (IteratedLaurentCenter k n ζ hζu) (IteratedLaurentDivAlg k n ζ) G)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ n ⟨0, hr ▸ Nat.zero_lt_one⟩) :
    Nat.card {g : G // g ^ p = 1} ≤ p ^ 2 := by
  subst hr; exact isGCrossedProduct_single_factor_torsion_card_le (hn 0) hζ hG hp hdvd

end TorsionRankComparison

end Papers.arxiv_2408_12711
