module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningxin Zhang, "Characteristic Polynomials
   of Deformations of Coxeter Arrangements Via Levels of Regions", arXiv:2411.03756,
   https://arxiv.org/abs/2411.03756, DOI: https://doi.org/10.1007/s00454-026-00826-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03756.Applications
public import Papers.arxiv_2411_03756.MCatalanEnumeration

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weyl-Chamber Symmetry and Subdiagonal Bijection for $m$-Catalan Arrangements

$S_n$ Weyl-chamber symmetry and the bijection between fundamental-chamber regions of the
$m$-Catalan arrangement $\mathcal{C}_{n,[m]}$ and $m$-subdiagonal monotone integer sequences,
supporting the region-level formula in Section 3.3 of `arXiv:2411.03756` (Ningxin Zhang,
*Characteristic Polynomials of Deformations of Coxeter Arrangements Via Levels of Regions*),
proved under standard Lean axioms.

## Main declarations

- **Constant-sign convexity and chamber symmetry**: `sub_lt_of_mem_region_of_mem`,
  `lt_sub_of_mem_region_of_mem`, `ChamberRegion`, `instFintypeChamberRegion`,
  `regionEquivPermChamber`, `regionLevel_regionEquivPermChamber_symm`,
  `regionLevelCount_mCatalanArrangement_eq_factorial_mul`.
- **Bijection with $m$-subdiagonal sequences**: `pointSubdiagFun`, `card_fin_filter_lt`,
  `pointSubdiagFun_eq_filter_lt`, `pointSubdiagFun_zero`, `regionToSubdiagHit`,
  `regionToSubdiagHit_apply`, `mCatalan_ne_shift`, `chamberRegionEquivSubdiagHit`,
  `chamberRegionEquivSubdiagHit_apply`.

## Source correspondence

- `main.tex` Section 3.3 (lines 427–437): symmetry reduction to the
  fundamental Weyl chamber and bijection with $m$-subdiagonal hit sequences for
  $\mathcal{C}_{n,[m]}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_03756

open scoped Finset
open HyperplaneArrangement

/-! ### 1. Constant-sign convexity helper and $S_n$ Weyl-chamber symmetry -/

section ChamberSymmetry

/-- If `x i - x j < a` at some point `x` in region `R` and the hyperplane `x_i - x_j = a`
belongs to `A`, then `y i - y j < a` holds for every `y ∈ R`. -/
theorem sub_lt_of_mem_region_of_mem {n : ℕ}
    {A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    {R : Region A} {i j : Fin n} (hij : i ≠ j) {a : ℝ}
    (hH : typeAHyperplane n i j hij a ∈ A) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ R) (hy : y ∈ R) (hxlt : x i - x j < a) : y i - y j < a := by
  by_contra hle
  push Not at hle
  have hy_ne : y i - y j ≠ a := by
    have hnot : y ∉ typeAHyperplane n i j hij a :=
      (mem_setAffineComplement_iff.mp (R.subset_setAffineComplement hy)) _ hH
    simpa [mem_typeAHyperplane_iff] using hnot
  have hylt : a < y i - y j := lt_of_le_of_ne hle hy_ne.symm
  let d : ℝ := (y i - y j) - (x i - x j)
  have hd_pos : 0 < d := by dsimp only [d]; linarith
  have hd_ne : d ≠ 0 := hd_pos.ne'
  let s : ℝ := (y i - y j - a) / d
  let t : ℝ := (a - (x i - x j)) / d
  have hs : 0 ≤ s := div_nonneg (by linarith) hd_pos.le
  have ht : 0 ≤ t := div_nonneg (by linarith) hd_pos.le
  have hst : s + t = 1 := by
    dsimp only [s, t]
    rw [← add_div, show (y i - y j - a) + (a - (x i - x j)) = d by dsimp only [d]; ring,
      div_self hd_ne]
  have hz : s • x + t • y ∈ R := R.convex hx hy hs ht hst
  have hz_ne : (s • x + t • y) i - (s • x + t • y) j ≠ a := by
    have hnot : s • x + t • y ∉ typeAHyperplane n i j hij a :=
      (mem_setAffineComplement_iff.mp (R.subset_setAffineComplement hz)) _ hH
    simpa [mem_typeAHyperplane_iff] using hnot
  apply hz_ne
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  dsimp only [s, t]
  rw [show (y i - y j - a) / d * x i + (a - (x i - x j)) / d * y i -
        ((y i - y j - a) / d * x j + (a - (x i - x j)) / d * y j) =
      ((y i - y j - a) * (x i - x j) + (a - (x i - x j)) * (y i - y j)) / d by ring,
    show (y i - y j - a) * (x i - x j) + (a - (x i - x j)) * (y i - y j) = a * d by
      dsimp only [d]; ring,
    mul_div_cancel_right₀ _ hd_ne]

/-- If `a < x i - x j` at some point `x` in region `R` and the hyperplane `x_i - x_j = a`
belongs to `A`, then `a < y i - y j` holds for every `y ∈ R`. -/
theorem lt_sub_of_mem_region_of_mem {n : ℕ}
    {A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    {R : Region A} {i j : Fin n} (hij : i ≠ j) {a : ℝ}
    (hH : typeAHyperplane n i j hij a ∈ A) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ R) (hy : y ∈ R) (hxgt : a < x i - x j) : a < y i - y j := by
  have hH' : typeAHyperplane n j i hij.symm (-a) ∈ A := by
    rwa [typeAHyperplane_swap hij a]
  have hlt := sub_lt_of_mem_region_of_mem hij.symm hH' hx hy (by linarith : x j - x i < -a)
  linarith

private noncomputable def permLinearEquiv (n : ℕ) (π : Equiv.Perm (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 fun i ↦ x (π i)
  invFun x := WithLp.toLp 2 fun i ↦ x (π.symm i)
  map_add' x y := by ext i; rfl
  map_smul' r x := by ext i; rfl
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

private lemma permLinearEquiv_apply (n : ℕ) (π : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    permLinearEquiv n π x i = x (π i) := by
  rfl

private lemma permLinearEquiv_symm_apply (n : ℕ) (π : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (permLinearEquiv n π).symm x i = x (π.symm i) := by
  rfl

private lemma map_typeAHyperplane_perm (n : ℕ) (π : Equiv.Perm (Fin n))
    {i j : Fin n} (hij : i ≠ j) (a : ℝ) :
    (typeAHyperplane n i j hij a).map (permLinearEquiv n π).toAffineEquiv =
      typeAHyperplane n (π.symm i) (π.symm j) (π.symm.injective.ne hij) a := by
  ext q
  rw [AffineHyperplane.mem_map_iff, mem_typeAHyperplane_iff, mem_typeAHyperplane_iff]
  rfl

private lemma mapAffine_perm_mCatalanArrangement (n m : ℕ) (π : Equiv.Perm (Fin n)) :
    mapAffine (permLinearEquiv n π).toAffineEquiv (mCatalanArrangement n m) =
      mCatalanArrangement n m := by
  ext H
  rw [mem_mapAffine_iff_exists]
  constructor
  · rintro ⟨H₀, hH₀, rfl⟩
    obtain ⟨i, j, hij, a, ha, rfl⟩ := mem_mCatalanArrangement_iff.mp hH₀
    rw [map_typeAHyperplane_perm]
    exact mem_mCatalanArrangement_iff.mpr
      ⟨π.symm i, π.symm j, π.symm.injective.ne hij, a, ha, rfl⟩
  · intro hH
    obtain ⟨i, j, hij, a, ha, rfl⟩ := mem_mCatalanArrangement_iff.mp hH
    refine ⟨typeAHyperplane n (π i) (π j) (π.injective.ne hij) a, ?_, ?_⟩
    · exact mem_mCatalanArrangement_iff.mpr ⟨π i, π j, π.injective.ne hij, a, ha, rfl⟩
    · rw [map_typeAHyperplane_perm]
      ext q
      simp [mem_typeAHyperplane_iff]

private def regionCast {n : ℕ}
    {A B : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))} (h : A = B) :
    Region A ≃ Region B :=
  Equiv.cast (congrArg Region h)

private lemma mem_regionCast_iff {n : ℕ}
    {A B : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))} (h : A = B)
    (R : Region A) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ regionCast h R ↔ x ∈ R := by
  subst h
  rfl

private lemma regionLevel_regionCast {n : ℕ}
    {A B : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))} (h : A = B)
    (R : Region A) :
    regionLevel (regionCast h R) = regionLevel R := by
  subst h
  rfl

private noncomputable def permRegionEquiv (n m : ℕ) (π : Equiv.Perm (Fin n)) :
    Region (mCatalanArrangement n m) ≃ Region (mCatalanArrangement n m) :=
  (regionEquivMapAffine (permLinearEquiv n π).toAffineEquiv (mCatalanArrangement n m)).trans
    (regionCast (mapAffine_perm_mCatalanArrangement n m π))

private lemma mem_permRegionEquiv_iff (n m : ℕ) (π : Equiv.Perm (Fin n))
    (R : Region (mCatalanArrangement n m)) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ permRegionEquiv n m π R ↔ (permLinearEquiv n π).symm x ∈ R := by
  simp only [permRegionEquiv, Equiv.trans_apply, mem_regionCast_iff]
  change x ∈ (regionEquivMapAffine (permLinearEquiv n π).toAffineEquiv
      (mCatalanArrangement n m) R : Set _) ↔ _
  rw [coe_regionEquivMapAffine]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨(permLinearEquiv n π).symm x, hx, by simp⟩

private lemma mem_permRegionEquiv_symm_iff (n m : ℕ) (π : Equiv.Perm (Fin n))
    (R : Region (mCatalanArrangement n m)) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ (permRegionEquiv n m π).symm R ↔ permLinearEquiv n π x ∈ R := by
  have h := mem_permRegionEquiv_iff n m π ((permRegionEquiv n m π).symm R)
    (permLinearEquiv n π x)
  simpa using h.symm

private lemma regionLevel_permRegionEquiv (n m : ℕ) (π : Equiv.Perm (Fin n))
    (R : Region (mCatalanArrangement n m)) :
    regionLevel (permRegionEquiv n m π R) = regionLevel R := by
  simp only [permRegionEquiv, Equiv.trans_apply, regionLevel_regionCast,
    regionLevel_regionEquivMapAffine]

private lemma regionLevel_permRegionEquiv_symm (n m : ℕ) (π : Equiv.Perm (Fin n))
    (R : Region (mCatalanArrangement n m)) :
    regionLevel ((permRegionEquiv n m π).symm R) = regionLevel R := by
  have h := regionLevel_permRegionEquiv n m π ((permRegionEquiv n m π).symm R)
  simpa using h.symm

/-- Regions of the `m`-Catalan arrangement lying in the fundamental Weyl chamber
`x_0 < x_1 < ... < x_{n-1}`. -/
@[expose]
def ChamberRegion (n m : ℕ) : Type :=
  {R : Region (mCatalanArrangement n m) //
    ∀ x ∈ R, ∀ i j : Fin n, i < j → x i < x j}

/-- `ChamberRegion n m` is finite as a subtype of `Region (mCatalanArrangement n m)`. -/
noncomputable instance instFintypeChamberRegion (n m : ℕ) : Fintype (ChamberRegion n m) := by
  classical
  exact Subtype.fintype _

private lemma fin_val_le_of_strictMono {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f)
    (i : Fin n) : i.val ≤ (f i).val := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => exact Nat.zero_le _
  | succ k' ih =>
    have hlt : (f ⟨k', by omega⟩).val < (f ⟨k' + 1, hk⟩).val :=
      hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k'))
    have hle : k' ≤ (f ⟨k', by omega⟩).val := ih (by omega)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt hle hlt)

private lemma perm_eq_of_strictMono_comp {n : ℕ} {f : Fin n → ℝ}
    {π₁ π₂ : Equiv.Perm (Fin n)}
    (h₁ : StrictMono fun i ↦ f (π₁ i)) (h₂ : StrictMono fun i ↦ f (π₂ i)) :
    π₁ = π₂ := by
  let σ : Equiv.Perm (Fin n) := π₂.trans π₁.symm
  have hσ : StrictMono σ := by
    intro a b hab
    have hlt : f (π₁ (σ a)) < f (π₁ (σ b)) := by
      simpa [σ] using h₂ hab
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · exact absurd (congrArg (fun k ↦ f (π₁ k)) heq) hlt.ne'
    · exact lt_asymm hlt (h₁ hgt)
  have hσs : StrictMono σ.symm := by
    intro a b hab
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · have := congrArg σ heq
      simp only [Equiv.apply_symm_apply] at this
      exact hab.ne this.symm
    · have hlt := hσ hgt
      simp only [Equiv.apply_symm_apply] at hlt
      exact lt_asymm hab hlt
  ext i
  have h1 : (π₂ i).val = (π₁ (σ i)).val := by simp [σ]
  have hle1 : i.val ≤ (σ i).val := fin_val_le_of_strictMono hσ i
  have hle2 : (σ i).val ≤ (σ.symm (σ i)).val := fin_val_le_of_strictMono hσs (σ i)
  simp only [Equiv.symm_apply_apply] at hle2
  have hσi : σ i = i := Fin.ext (le_antisymm hle2 hle1)
  have hpi : π₁ (σ i) = π₂ i := by simp [σ]
  rw [hσi] at hpi
  exact congrArg Fin.val hpi

private lemma coord_injective_of_mem_mCatalan {n m : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ setAffineComplement (mCatalanArrangement n m)) :
    Function.Injective (fun i : Fin n ↦ x i) := by
  intro i j hij
  by_contra hne
  have hH : typeAHyperplane n i j hne 0 ∈ mCatalanArrangement n m :=
    mem_mCatalanArrangement_iff.mpr ⟨i, j, hne, 0, Or.inl rfl, rfl⟩
  have hnot := (mem_setAffineComplement_iff.mp hx) _ hH
  rw [mem_typeAHyperplane_iff, sub_eq_zero] at hnot
  exact hnot hij

private noncomputable def regionSortPerm {n m : ℕ}
    (R : Region (mCatalanArrangement n m)) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun i : Fin n ↦ R.nonempty.some i)

private lemma strictMono_regionSortPerm {n m : ℕ} (R : Region (mCatalanArrangement n m))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ R) :
    StrictMono (fun i : Fin n ↦ x (regionSortPerm R i)) := by
  let x₀ := R.nonempty.some
  have hx₀ : x₀ ∈ R := R.nonempty.some_mem
  let π := regionSortPerm R
  have hmono₀ : Monotone (fun i : Fin n ↦ x₀ (π i)) := Tuple.monotone_sort (fun i ↦ x₀ i)
  have hinj₀ : Function.Injective (fun i : Fin n ↦ x₀ (π i)) :=
    (coord_injective_of_mem_mCatalan (R.subset_setAffineComplement hx₀)).comp π.injective
  have hstrict₀ : StrictMono (fun i : Fin n ↦ x₀ (π i)) := hmono₀.strictMono_of_injective hinj₀
  intro i j hij
  have hne : π i ≠ π j := π.injective.ne hij.ne
  have hH : typeAHyperplane n (π i) (π j) hne 0 ∈ mCatalanArrangement n m :=
    mem_mCatalanArrangement_iff.mpr ⟨π i, π j, hne, 0, Or.inl rfl, rfl⟩
  have hlt := sub_lt_of_mem_region_of_mem hne hH hx₀ hx (sub_lt_zero.mpr (hstrict₀ hij))
  linarith

/-- Decomposition of regions of `\mathcal{C}_{n,[m]}` into a coordinate permutation and a
fundamental-chamber region. -/
noncomputable def regionEquivPermChamber (n m : ℕ) :
    Region (mCatalanArrangement n m) ≃ Equiv.Perm (Fin n) × ChamberRegion n m where
  toFun R :=
    let π := regionSortPerm R
    (π, ⟨permRegionEquiv n m π R, fun y hy i j hij ↦ by
      have hy' : (permLinearEquiv n π).symm y ∈ R := (mem_permRegionEquiv_iff n m π R y).mp hy
      have hlt := strictMono_regionSortPerm R hy' hij
      simpa [permLinearEquiv_symm_apply, π] using hlt⟩)
  invFun p := (permRegionEquiv n m p.1).symm p.2.1
  left_inv R := by
    simp
  right_inv p := by
    rcases p with ⟨π, R₀⟩
    let R := (permRegionEquiv n m π).symm R₀.1
    have hπ_eq : regionSortPerm R = π := by
      let x₀ := R.nonempty.some
      have hx₀ : x₀ ∈ R := R.nonempty.some_mem
      have h1 : StrictMono (fun i ↦ x₀ (regionSortPerm R i)) := strictMono_regionSortPerm R hx₀
      have h2 : StrictMono (fun i ↦ x₀ (π i)) := by
        intro i j hij
        have hmem : permLinearEquiv n π x₀ ∈ R₀.1 :=
          (mem_permRegionEquiv_symm_iff n m π R₀.1 x₀).mp hx₀
        simpa [permLinearEquiv_apply] using R₀.2 _ hmem i j hij
      exact perm_eq_of_strictMono_comp h1 h2
    refine Prod.ext hπ_eq (Subtype.ext ?_)
    change permRegionEquiv n m (regionSortPerm R) R = R₀.1
    rw [hπ_eq]
    exact Equiv.apply_symm_apply (permRegionEquiv n m π) R₀.1

/-- The Weyl-chamber decomposition preserves region levels. -/
theorem regionLevel_regionEquivPermChamber_symm (n m : ℕ)
    (p : Equiv.Perm (Fin n) × ChamberRegion n m) :
    regionLevel ((regionEquivPermChamber n m).symm p) = regionLevel p.2.1 := by
  exact regionLevel_permRegionEquiv_symm n m p.1 p.2.1

/-- Symmetry reduction of `r_k(\mathcal{C}_{n,[m]})` to the fundamental Weyl chamber. -/
theorem regionLevelCount_mCatalanArrangement_eq_factorial_mul (n m k : ℕ) :
    regionLevelCount (mCatalanArrangement n m) k =
      n.factorial * Fintype.card {R : ChamberRegion n m // regionLevel R.1 = k} := by
  classical
  rw [regionLevelCount_def, Nat.card_eq_fintype_card]
  let e : {R : Region (mCatalanArrangement n m) // regionLevel R = k} ≃
      Equiv.Perm (Fin n) × {R : ChamberRegion n m // regionLevel R.1 = k} :=
    { toFun := fun R ↦
        let p := regionEquivPermChamber n m R.1
        (p.1, ⟨p.2, by
          have h := regionLevel_regionEquivPermChamber_symm n m p
          rw [Equiv.symm_apply_apply] at h
          rw [← h, R.2]⟩)
      invFun := fun q ↦
        ⟨(regionEquivPermChamber n m).symm (q.1, q.2.1), by
          rw [regionLevel_regionEquivPermChamber_symm, q.2.2]⟩
      left_inv := fun R ↦ Subtype.ext (Equiv.symm_apply_apply _ R.1)
      right_inv := fun q ↦ by
        rcases q with ⟨π, ⟨R₀, hR₀⟩⟩
        have heq := Equiv.apply_symm_apply (regionEquivPermChamber n m) (π, R₀)
        refine Prod.ext ?_ (Subtype.ext ?_)
        · dsimp only
          exact congrArg Prod.fst heq
        · dsimp only
          exact congrArg Prod.snd heq }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]

end ChamberSymmetry

/-! ### 2. Bijection between fundamental-chamber regions and subdiagonal hit sequences -/

section RegionBijection

/-- For a point `x ∈ ℝⁿ` and coordinate `j`, the number of pairs `(i, r) ∈ Fin n × Fin m`
satisfying `x_i + (r + 1) < x_j`. -/
noncomputable def pointSubdiagFun (n m : ℕ) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n × Fin m)).filter
    fun p ↦ x p.1 + ((p.2.val + 1 : ℕ) : ℝ) < x j).card

/-- Number of indices in `Fin n` strictly less than `j`. -/
theorem card_fin_filter_lt {n : ℕ} (j : Fin n) :
    (Finset.univ.filter fun i : Fin n ↦ i < j).card = j.val := by
  have heq : (Finset.univ.filter fun i : Fin n ↦ i < j) =
      (Finset.univ : Finset (Fin j.val)).map
        ⟨fun a ↦ ⟨a.val, lt_trans a.isLt j.isLt⟩,
          fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact a.isLt
  rw [heq, Finset.card_map, Finset.card_fin]

/-- On strictly increasing points `x`, `pointSubdiagFun n m x j` counts only pairs `(i, r)` with
`i < j`. -/
theorem pointSubdiagFun_eq_filter_lt {n m : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i j : Fin n, i < j → x i < x j) (j : Fin n) :
    pointSubdiagFun n m x j =
      ((Finset.univ.filter fun p : Fin n × Fin m ↦ p.1 < j).filter
        fun p ↦ x p.1 + ((p.2.val + 1 : ℕ) : ℝ) < x j).card := by
  classical
  rw [pointSubdiagFun]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hlt
    refine ⟨?_, hlt⟩
    by_contra hle
    push Not at hle
    have hpos : (0 : ℝ) < ((p.2.val + 1 : ℕ) : ℝ) := by positivity
    rcases eq_or_lt_of_le hle with rfl | hgt
    · linarith
    · have := hx j p.1 hgt
      linarith
  · exact fun h ↦ h.2

/-- At index `0`, `pointSubdiagFun` vanishes on strictly increasing points. -/
theorem pointSubdiagFun_zero {n m : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i j : Fin n, i < j → x i < x j) (hn : 0 < n) :
    pointSubdiagFun n m x ⟨0, hn⟩ = 0 := by
  classical
  rw [pointSubdiagFun_eq_filter_lt hx]
  have hempty : ((Finset.univ.filter fun p : Fin n × Fin m ↦ p.1 < ⟨0, hn⟩).filter
      fun p ↦ x p.1 + ((p.2.val + 1 : ℕ) : ℝ) < x ⟨0, hn⟩) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun p hp ↦ ?_
    have hlt : p.1.val < 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    omega
  rw [hempty, Finset.card_empty]

private lemma pointSubdiagFun_mono {n m : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i j : Fin n, i < j → x i < x j) :
    Monotone (pointSubdiagFun n m x) := by
  classical
  intro j₁ j₂ hj
  rw [pointSubdiagFun, pointSubdiagFun]
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  rcases eq_or_lt_of_le hj with rfl | hlt
  · exact hp
  · exact lt_trans hp (hx j₁ j₂ hlt)

private lemma pointSubdiagFun_le {n m : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i j : Fin n, i < j → x i < x j) (j : Fin n) :
    pointSubdiagFun n m x j ≤ m * j.val := by
  classical
  rw [pointSubdiagFun_eq_filter_lt hx]
  have hsub : ((Finset.univ.filter fun p : Fin n × Fin m ↦ p.1 < j).filter
      fun p ↦ x p.1 + ((p.2.val + 1 : ℕ) : ℝ) < x j) ⊆
      (Finset.univ.filter fun i : Fin n ↦ i < j) ×ˢ (Finset.univ : Finset (Fin m)) := by
    intro p hp
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, Finset.mem_univ _⟩
  calc
    _ ≤ ((Finset.univ.filter fun i : Fin n ↦ i < j) ×ˢ (Finset.univ : Finset (Fin m))).card :=
      Finset.card_le_card hsub
    _ = j.val * m := by rw [Finset.card_product, card_fin_filter_lt, Finset.card_fin]
    _ = m * j.val := Nat.mul_comm _ _

private lemma pointSubdiagFun_congr_of_mem {n m : ℕ} (R : ChamberRegion n m)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ R.1) (hy : y ∈ R.1) :
    pointSubdiagFun n m x = pointSubdiagFun n m y := by
  classical
  funext j
  rw [pointSubdiagFun, pointSubdiagFun]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hEq : p.1 = j
  · subst hEq
    have hpos : (0 : ℝ) < ((p.2.val + 1 : ℕ) : ℝ) := by positivity
    constructor <;> intro h <;> linarith
  · have hH : typeAHyperplane n p.1 j hEq (-((p.2.val + 1 : ℕ) : ℝ)) ∈
        mCatalanArrangement n m :=
      mem_mCatalanArrangement_iff.mpr
        ⟨p.1, j, hEq, -((p.2.val + 1 : ℕ) : ℝ), Or.inr ⟨p.2, Or.inr rfl⟩, rfl⟩
    constructor
    · intro hlt
      have := sub_lt_of_mem_region_of_mem hEq hH hx hy (by linarith)
      linarith
    · intro hlt
      have := sub_lt_of_mem_region_of_mem hEq hH hy hx (by linarith)
      linarith

/-- Map sending each fundamental-chamber region `R` of `\mathcal{C}_{n,[m]}` to its
subdiagonal hit sequence. -/
noncomputable def regionToSubdiagHit {n m : ℕ} (R : ChamberRegion n m) : SubdiagHitSeq n m :=
  let x₀ := R.1.nonempty.some
  have hx₀ : x₀ ∈ R.1 := R.1.nonempty.some_mem
  ⟨pointSubdiagFun n m x₀,
    fun hn ↦ pointSubdiagFun_zero (R.2 x₀ hx₀) hn,
    pointSubdiagFun_mono (R.2 x₀ hx₀),
    fun j ↦ pointSubdiagFun_le (R.2 x₀ hx₀) j⟩

/-- Evaluating `regionToSubdiagHit R` at any point `x ∈ R`. -/
theorem regionToSubdiagHit_apply {n m : ℕ} (R : ChamberRegion n m)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ R.1) (j : Fin n) :
    (regionToSubdiagHit R).1 j = pointSubdiagFun n m x j := by
  exact congrFun (pointSubdiagFun_congr_of_mem R R.1.nonempty.some_mem hx) j

/-- Any point in the complement of `\mathcal{C}_{n,[m]}` avoids `x i + (r + 1) = x j` for
`i ≠ j` and `r : Fin m`. -/
theorem mCatalan_ne_shift {n m : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ setAffineComplement (mCatalanArrangement n m))
    {i j : Fin n} (hij : i ≠ j) (r : Fin m) :
    x i + ((r.val + 1 : ℕ) : ℝ) ≠ x j := by
  intro heq
  have hH : typeAHyperplane n i j hij (-((r.val + 1 : ℕ) : ℝ)) ∈ mCatalanArrangement n m :=
    mem_mCatalanArrangement_iff.mpr
      ⟨i, j, hij, -((r.val + 1 : ℕ) : ℝ), Or.inr ⟨r, Or.inr rfl⟩, rfl⟩
  have hnot := (mem_setAffineComplement_iff.mp hx) _ hH
  rw [mem_typeAHyperplane_iff] at hnot
  apply hnot
  linarith

private lemma same_shift_ineq_of_pointSubdiagFun_eq {n m : ℕ}
    {x y : EuclideanSpace ℝ (Fin n)}
    (hxC : x ∈ setAffineComplement (mCatalanArrangement n m))
    (hyC : y ∈ setAffineComplement (mCatalanArrangement n m))
    (hx : ∀ i j : Fin n, i < j → x i < x j)
    (hy : ∀ i j : Fin n, i < j → y i < y j)
    (hcnt : ∀ j : Fin n, pointSubdiagFun n m x j = pointSubdiagFun n m y j) :
    ∀ j : Fin n, ∀ i : Fin n, i < j → ∀ r : Fin m,
      x i + ((r.val + 1 : ℕ) : ℝ) < x j ↔ y i + ((r.val + 1 : ℕ) : ℝ) < y j := by
  classical
  intro j
  rcases j with ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let j : Fin n := ⟨k, hk⟩
    have hcomp : ∀ p q : Fin n × Fin m, p.1 < j → q.1 < j →
        (x p.1 + ((p.2.val + 1 : ℕ) : ℝ) < x q.1 + ((q.2.val + 1 : ℕ) : ℝ) ↔
          y p.1 + ((p.2.val + 1 : ℕ) : ℝ) < y q.1 + ((q.2.val + 1 : ℕ) : ℝ)) := by
      intro p q hp hq
      rcases lt_trichotomy p.1 q.1 with hpq | hpq | hqp
      · by_cases hle : p.2.val ≤ q.2.val
        · have hleR : ((p.2.val + 1 : ℕ) : ℝ) ≤ ((q.2.val + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : p.2.val + 1 ≤ q.2.val + 1)
          exact ⟨fun _ ↦ by linarith [hy p.1 q.1 hpq], fun _ ↦ by linarith [hx p.1 q.1 hpq]⟩
        · have hgt : q.2.val < p.2.val := Nat.lt_of_not_ge hle
          let r' : Fin m := ⟨p.2.val - q.2.val - 1, by omega⟩
          have hsum : ((r'.val + 1 : ℕ) : ℝ) + ((q.2.val + 1 : ℕ) : ℝ) =
              ((p.2.val + 1 : ℕ) : ℝ) := by
            have hN : r'.val + 1 + (q.2.val + 1) = p.2.val + 1 := by dsimp only [r']; omega
            exact_mod_cast hN
          have hiff := ih q.1.val hq q.1.isLt p.1 hpq r'
          constructor
          · intro h
            linarith [hiff.mp (by linarith)]
          · intro h
            linarith [hiff.mpr (by linarith)]
      · rw [hpq]
        constructor <;> intro h <;> linarith
      · by_cases hle : q.2.val ≤ p.2.val
        · have hleR : ((q.2.val + 1 : ℕ) : ℝ) ≤ ((p.2.val + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : q.2.val + 1 ≤ p.2.val + 1)
          exact ⟨fun h ↦ by linarith [hx q.1 p.1 hqp], fun h ↦ by linarith [hy q.1 p.1 hqp]⟩
        · have hgt : p.2.val < q.2.val := Nat.lt_of_not_ge hle
          let r' : Fin m := ⟨q.2.val - p.2.val - 1, by omega⟩
          have hsum : ((r'.val + 1 : ℕ) : ℝ) + ((p.2.val + 1 : ℕ) : ℝ) =
              ((q.2.val + 1 : ℕ) : ℝ) := by
            have hN : r'.val + 1 + (p.2.val + 1) = q.2.val + 1 := by dsimp only [r']; omega
            exact_mod_cast hN
          have hiff := ih p.1.val hp p.1.isLt q.1 hqp r'
          have hxne := mCatalan_ne_shift hxC hqp.ne r'
          have hyne := mCatalan_ne_shift hyC hqp.ne r'
          constructor
          · intro h
            have hnx : ¬ (x q.1 + ((r'.val + 1 : ℕ) : ℝ) < x p.1) := by linarith
            have hny : ¬ (y q.1 + ((r'.val + 1 : ℕ) : ℝ) < y p.1) := mt hiff.mpr hnx
            have hgt' : y p.1 < y q.1 + ((r'.val + 1 : ℕ) : ℝ) :=
              lt_of_le_of_ne (not_lt.mp hny) hyne.symm
            linarith
          · intro h
            have hny : ¬ (y q.1 + ((r'.val + 1 : ℕ) : ℝ) < y p.1) := by linarith
            have hnx : ¬ (x q.1 + ((r'.val + 1 : ℕ) : ℝ) < x p.1) := mt hiff.mp hny
            have hgt' : x p.1 < x q.1 + ((r'.val + 1 : ℕ) : ℝ) :=
              lt_of_le_of_ne (not_lt.mp hnx) hxne.symm
            linarith
    let Pj := Finset.univ.filter fun p : Fin n × Fin m ↦ p.1 < j
    let Ax := Pj.filter fun p ↦ x p.1 + ((p.2.val + 1 : ℕ) : ℝ) < x j
    let Ay := Pj.filter fun p ↦ y p.1 + ((p.2.val + 1 : ℕ) : ℝ) < y j
    have hcard : Ax.card = Ay.card := by
      have h1 := pointSubdiagFun_eq_filter_lt (m := m) hx j
      have h2 := pointSubdiagFun_eq_filter_lt (m := m) hy j
      have h3 := hcnt j
      exact h1.symm.trans (h3.trans h2)
    have hset : Ax = Ay := by
      by_contra hne
      have hnotSub : ¬ (Ax ⊆ Ay) := fun hsub ↦
        hne (Finset.eq_of_subset_of_card_le hsub hcard.ge)
      obtain ⟨p, hpAx, hpAy⟩ := Finset.not_subset.mp hnotSub
      have hpPj : p ∈ Pj := (Finset.mem_filter.mp hpAx).1
      have hp_lt_j : p.1 < j := (Finset.mem_filter.mp hpPj).2
      have hpx : x p.1 + ((p.2.val + 1 : ℕ) : ℝ) < x j := (Finset.mem_filter.mp hpAx).2
      have hpy_not : ¬ (y p.1 + ((p.2.val + 1 : ℕ) : ℝ) < y j) := fun h ↦
        hpAy (Finset.mem_filter.mpr ⟨hpPj, h⟩)
      have hpy_ne : y p.1 + ((p.2.val + 1 : ℕ) : ℝ) ≠ y j :=
        mCatalan_ne_shift hyC hp_lt_j.ne p.2
      have hpy_gt : y j < y p.1 + ((p.2.val + 1 : ℕ) : ℝ) :=
        lt_of_le_of_ne (not_lt.mp hpy_not) hpy_ne.symm
      have hAy_sub : Ay ⊆ Ax := by
        intro q hqAy
        have hqPj : q ∈ Pj := (Finset.mem_filter.mp hqAy).1
        have hq_lt_j : q.1 < j := (Finset.mem_filter.mp hqPj).2
        have hqy : y q.1 + ((q.2.val + 1 : ℕ) : ℝ) < y j := (Finset.mem_filter.mp hqAy).2
        have hlt_y : y q.1 + ((q.2.val + 1 : ℕ) : ℝ) < y p.1 + ((p.2.val + 1 : ℕ) : ℝ) :=
          lt_trans hqy hpy_gt
        have hlt_x : x q.1 + ((q.2.val + 1 : ℕ) : ℝ) < x p.1 + ((p.2.val + 1 : ℕ) : ℝ) :=
          (hcomp q p hq_lt_j hp_lt_j).mpr hlt_y
        exact Finset.mem_filter.mpr ⟨hqPj, lt_trans hlt_x hpx⟩
      exact hne (Finset.eq_of_subset_of_card_le hAy_sub hcard.le).symm
    intro i hi r
    have hmem : (i, r) ∈ Pj := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hiff := Finset.ext_iff.mp hset (i, r)
    simpa [Ax, Ay, hmem] using hiff

private lemma regionToSubdiagHit_injective {n m : ℕ} :
    Function.Injective (regionToSubdiagHit (n := n) (m := m)) := by
  intro R₁ R₂ hEq
  let x := R₁.1.nonempty.some
  let y := R₂.1.nonempty.some
  have hx : x ∈ R₁.1 := R₁.1.nonempty.some_mem
  have hy : y ∈ R₂.1 := R₂.1.nonempty.some_mem
  have hxC : x ∈ setAffineComplement (mCatalanArrangement n m) :=
    R₁.1.subset_setAffineComplement hx
  have hyC : y ∈ setAffineComplement (mCatalanArrangement n m) :=
    R₂.1.subset_setAffineComplement hy
  have hcnt : ∀ j : Fin n, pointSubdiagFun n m x j = pointSubdiagFun n m y j := fun j ↦ by
    have := congrArg (fun s : SubdiagHitSeq n m ↦ s.1 j) hEq
    simpa [regionToSubdiagHit_apply R₁ hx, regionToSubdiagHit_apply R₂ hy] using this
  have hsame := same_shift_ineq_of_pointSubdiagFun_eq hxC hyC (R₁.2 x hx) (R₂.2 y hy) hcnt
  let seg : Set (EuclideanSpace ℝ (Fin n)) :=
    (fun t : ℝ ↦ (1 - t) • x + t • y) '' Set.Icc (0 : ℝ) 1
  have hseg_sub : seg ⊆ setAffineComplement (mCatalanArrangement n m) := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rw [mem_setAffineComplement_iff]
    intro H hH
    obtain ⟨i, j, hij, a, ha, rfl⟩ := mem_mCatalanArrangement_iff.mp hH
    rw [mem_typeAHyperplane_iff]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hsign : (x i - x j < a ∧ y i - y j < a) ∨ (a < x i - x j ∧ a < y i - y j) := by
      rcases ha with rfl | ⟨r, rfl | rfl⟩
      · rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact Or.inl ⟨by linarith [R₁.2 x hx i j hlt], by linarith [R₂.2 y hy i j hlt]⟩
        · exact Or.inr ⟨by linarith [R₁.2 x hx j i hgt], by linarith [R₂.2 y hy j i hgt]⟩
      · have hpos : (0 : ℝ) < ((r.val + 1 : ℕ) : ℝ) := by positivity
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact Or.inl ⟨by linarith [R₁.2 x hx i j hlt], by linarith [R₂.2 y hy i j hlt]⟩
        · by_cases hlt' : x j + ((r.val + 1 : ℕ) : ℝ) < x i
          · exact Or.inr ⟨by linarith, by linarith [(hsame i j hgt r).mp hlt']⟩
          · have hnx := mCatalan_ne_shift hxC hgt.ne r
            have hny := mCatalan_ne_shift hyC hgt.ne r
            have hgt_x : x i < x j + ((r.val + 1 : ℕ) : ℝ) :=
              lt_of_le_of_ne (not_lt.mp hlt') hnx.symm
            have hgt_y : y i < y j + ((r.val + 1 : ℕ) : ℝ) :=
              lt_of_le_of_ne (not_lt.mp (mt (hsame i j hgt r).mpr hlt')) hny.symm
            exact Or.inl ⟨by linarith, by linarith⟩
      · have hpos : (0 : ℝ) < ((r.val + 1 : ℕ) : ℝ) := by positivity
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · by_cases hlt' : x i + ((r.val + 1 : ℕ) : ℝ) < x j
          · exact Or.inl ⟨by linarith, by linarith [(hsame j i hlt r).mp hlt']⟩
          · have hnx := mCatalan_ne_shift hxC hlt.ne r
            have hny := mCatalan_ne_shift hyC hlt.ne r
            have hgt_x : x j < x i + ((r.val + 1 : ℕ) : ℝ) :=
              lt_of_le_of_ne (not_lt.mp hlt') hnx.symm
            have hgt_y : y j < y i + ((r.val + 1 : ℕ) : ℝ) :=
              lt_of_le_of_ne (not_lt.mp (mt (hsame j i hlt r).mpr hlt')) hny.symm
            exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith [R₁.2 x hx j i hgt], by linarith [R₂.2 y hy j i hgt]⟩
    rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hlt : (1 - t) * x i + t * y i - ((1 - t) * x j + t * y j) < a := by
        rcases eq_or_lt_of_le ht0 with rfl | ht_pos
        · simp; linarith
        · have h1m : 0 ≤ 1 - t := by linarith
          nlinarith
      exact hlt.ne
    · have hlt : a < (1 - t) * x i + t * y i - ((1 - t) * x j + t * y j) := by
        rcases eq_or_lt_of_le ht0 with rfl | ht_pos
        · simp; linarith
        · have h1m : 0 ≤ 1 - t := by linarith
          nlinarith
      exact hlt.ne'
  have hseg_conn : IsPreconnected seg :=
    (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image _
      (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) • x + t • y).continuousOn
  have hx_seg : x ∈ seg := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have hy_seg : y ∈ seg := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  have hy_R1 : y ∈ R₁.1 := by
    have hR1_eq : (R₁.1 : Set _) =
        connectedComponentIn (setAffineComplement (mCatalanArrangement n m)) x := by
      rw [eq_regionOfPoint_of_mem hx, coe_regionOfPoint]
    rw [← SetLike.mem_coe, hR1_eq]
    exact hseg_conn.subset_connectedComponentIn hx_seg hseg_sub hy_seg
  refine Subtype.ext ?_
  by_contra hne
  exact Set.disjoint_left.mp (Region.disjoint_of_ne hne) hy_R1 hy

private lemma card_filter_lt_rank_eq (S : Finset ℝ) {t : ℕ} (ht : t ≤ S.card) :
    (S.filter fun z ↦ (S.filter (· < z)).card < t).card = t := by
  classical
  let e : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl
  have hrank : ∀ i : Fin S.card, (S.filter (· < e i)).card = i.val := by
    intro i
    have heq : S.filter (· < e i) =
        (Finset.univ.filter fun j : Fin S.card ↦ j < i).map e.toEmbedding := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
        RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨hzS, hzlt⟩
        have hmem : z ∈ Set.range e := by
          simpa [e, Finset.range_orderEmbOfFin] using hzS
        obtain ⟨j, rfl⟩ := hmem
        exact ⟨j, e.lt_iff_lt.mp hzlt, rfl⟩
      · rintro ⟨j, hjlt, rfl⟩
        exact ⟨Finset.orderEmbOfFin_mem S rfl j, e.lt_iff_lt.mpr hjlt⟩
    rw [heq, Finset.card_map, card_fin_filter_lt]
  have hset : (S.filter fun z ↦ (S.filter (· < z)).card < t) =
      (Finset.univ.filter fun i : Fin S.card ↦ i.val < t).map e.toEmbedding := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hzS, hlt⟩
      have hmem : z ∈ Set.range e := by
        simpa [e, Finset.range_orderEmbOfFin] using hzS
      obtain ⟨i, rfl⟩ := hmem
      exact ⟨i, by rwa [hrank i] at hlt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem S rfl i, by rwa [hrank i]⟩
  rw [hset, Finset.card_map]
  have hfin : (Finset.univ.filter fun i : Fin S.card ↦ i.val < t) =
      (Finset.univ : Finset (Fin t)).map
        ⟨fun a ↦ ⟨a.val, lt_of_lt_of_le a.isLt ht⟩,
          fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact a.isLt
  rw [hfin, Finset.card_map, Finset.card_fin]

private lemma exists_prefix_realization {n m : ℕ} (s : SubdiagHitSeq n m) :
    ∀ k : ℕ, ∀ hk : k ≤ n,
      ∃ x : Fin k → ℝ,
        StrictMono x ∧
        (∀ i j : Fin k, i < j → ∀ r : Fin m, x i + ((r.val + 1 : ℕ) : ℝ) ≠ x j) ∧
        (∀ j : Fin k,
          ((Finset.univ : Finset (Fin k × Fin m)).filter
            fun p ↦ x p.1 + ((p.2.val + 1 : ℕ) : ℝ) < x j).card =
            s.1 ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
  | succ k' ih =>
    intro hk
    obtain ⟨x, hxMono, hxNe, hxCnt⟩ := ih (by omega)
    let f : Fin k' × Fin m → ℝ := fun p ↦ x p.1 + ((p.2.val + 1 : ℕ) : ℝ)
    have hf_inj : Function.Injective f := by
      intro p q hpq
      dsimp only [f] at hpq
      rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
      · have hxlt : x p.1 < x q.1 := hxMono hlt
        have hgt_r : q.2.val < p.2.val := by
          by_contra hle
          have hleR : ((p.2.val + 1 : ℕ) : ℝ) ≤ ((q.2.val + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : p.2.val + 1 ≤ q.2.val + 1)
          linarith
        let r' : Fin m := ⟨p.2.val - q.2.val - 1, by omega⟩
        have hsum : ((r'.val + 1 : ℕ) : ℝ) + ((q.2.val + 1 : ℕ) : ℝ) =
            ((p.2.val + 1 : ℕ) : ℝ) := by
          have hN : r'.val + 1 + (q.2.val + 1) = p.2.val + 1 := by dsimp only [r']; omega
          exact_mod_cast hN
        exact absurd (by linarith : x p.1 + ((r'.val + 1 : ℕ) : ℝ) = x q.1) (hxNe p.1 q.1 hlt r')
      · rw [heq] at hpq
        have hr : ((p.2.val + 1 : ℕ) : ℝ) = ((q.2.val + 1 : ℕ) : ℝ) := by linarith
        have hrN : p.2.val + 1 = q.2.val + 1 := Nat.cast_inj.mp hr
        exact Prod.ext heq (Fin.ext (by omega))
      · have hxlt : x q.1 < x p.1 := hxMono hgt
        have hgt_r : p.2.val < q.2.val := by
          by_contra hle
          have hleR : ((q.2.val + 1 : ℕ) : ℝ) ≤ ((p.2.val + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : q.2.val + 1 ≤ p.2.val + 1)
          linarith
        let r' : Fin m := ⟨q.2.val - p.2.val - 1, by omega⟩
        have hsum : ((r'.val + 1 : ℕ) : ℝ) + ((p.2.val + 1 : ℕ) : ℝ) =
            ((q.2.val + 1 : ℕ) : ℝ) := by
          have hN : r'.val + 1 + (p.2.val + 1) = q.2.val + 1 := by dsimp only [r']; omega
          exact_mod_cast hN
        exact absurd (by linarith : x q.1 + ((r'.val + 1 : ℕ) : ℝ) = x p.1) (hxNe q.1 p.1 hgt r')
    let S : Finset ℝ := Finset.univ.image f
    have hS_card : S.card = m * k' := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
    let t : ℕ := s.1 ⟨k', hk⟩
    have ht_le : t ≤ S.card := by
      rw [hS_card]
      exact s.2.2.2 ⟨k', hk⟩
    let L0 : Finset ℝ := S.filter fun z ↦ (S.filter (· < z)).card < t
    let U : Finset ℝ := S.filter fun z ↦ t ≤ (S.filter (· < z)).card
    let L : Finset ℝ := if h0 : 0 < k' then insert (x ⟨k' - 1, by omega⟩) L0 else L0
    have hL_lt_U : ∀ a ∈ L, ∀ b ∈ U, a < b := by
      intro a ha b hb
      have hbS : b ∈ S := (Finset.mem_filter.mp hb).1
      have hbt : t ≤ (S.filter (· < b)).card := (Finset.mem_filter.mp hb).2
      have hL0_lt : ∀ a₀ ∈ L0, a₀ < b := by
        intro a₀ ha₀
        have hat : (S.filter (· < a₀)).card < t := (Finset.mem_filter.mp ha₀).2
        by_contra hle
        push Not at hle
        have hsub : S.filter (· < b) ⊆ S.filter (· < a₀) := by
          intro z hz
          exact Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hz).1, lt_of_lt_of_le (Finset.mem_filter.mp hz).2 hle⟩
        have := Finset.card_le_card hsub
        omega
      dsimp only [L] at ha
      split_ifs at ha with h0
      · rcases Finset.mem_insert.mp ha with rfl | ha0
        · let last : Fin k' := ⟨k' - 1, by omega⟩
          have hb_ne : b ≠ x last := by
            obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hbS
            have hp_le : p.1 ≤ last := Fin.le_def.mpr (by dsimp only [last]; omega)
            rcases eq_or_lt_of_le hp_le with hp_eq | hp_lt
            · dsimp only [f]
              rw [hp_eq]
              have hpos : (0 : ℝ) < ((p.2.val + 1 : ℕ) : ℝ) := by positivity
              linarith
            · exact hxNe p.1 last hp_lt p.2
          by_contra hle
          push Not at hle
          have hblt : b < x last := lt_of_le_of_ne hle hb_ne
          have hsub : insert b (S.filter (· < b)) ⊆ S.filter (· < x last) := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_filter.mpr ⟨hbS, hblt⟩
            · exact Finset.mem_filter.mpr
                ⟨(Finset.mem_filter.mp hz').1, lt_trans (Finset.mem_filter.mp hz').2 hblt⟩
          have hb_not : b ∉ S.filter (· < b) := by simp
          have hcard_lt : (S.filter (· < b)).card + 1 ≤ (S.filter (· < x last)).card := by
            have := Finset.card_le_card hsub
            rwa [Finset.card_insert_of_notMem hb_not] at this
          have hlast_card : (S.filter (· < x last)).card = s.1 ⟨k' - 1, by omega⟩ := by
            have heq : S.filter (· < x last) =
                (Finset.univ.filter fun p : Fin k' × Fin m ↦ f p < x last).image f := by
              ext z
              simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨⟨p, rfl⟩, hlt⟩
                exact ⟨p, hlt, rfl⟩
              · rintro ⟨p, hlt, rfl⟩
                exact ⟨⟨p, rfl⟩, hlt⟩
            rw [heq, Finset.card_image_of_injective _ hf_inj]
            exact hxCnt last
          have hmono_s : s.1 ⟨k' - 1, by omega⟩ ≤ t :=
            s.2.2.1 (Fin.mk_le_mk.mpr (by omega))
          omega
        · exact hL0_lt a ha0
      · exact hL0_lt a ha
    let xNew : ℝ :=
      if hL : L.Nonempty then
        if hU : U.Nonempty then (L.max' hL + U.min' hU) / 2 else L.max' hL + 1
      else if hU : U.Nonempty then U.min' hU - 1 else 0
    have hL_lt : ∀ a ∈ L, a < xNew := by
      intro a ha
      have hLne : L.Nonempty := ⟨a, ha⟩
      have ha_le : a ≤ L.max' hLne := Finset.le_max' L a ha
      dsimp only [xNew]
      rw [dite_eq_left hLne]
      by_cases hU : U.Nonempty
      · rw [dite_eq_left hU]
        have hlt := hL_lt_U (L.max' hLne) (Finset.max'_mem L hLne)
          (U.min' hU) (Finset.min'_mem U hU)
        linarith
      · rw [dite_eq_right hU]
        linarith
    have hU_gt : ∀ b ∈ U, xNew < b := by
      intro b hb
      have hUne : U.Nonempty := ⟨b, hb⟩
      have hb_ge : U.min' hUne ≤ b := Finset.min'_le U b hb
      dsimp only [xNew]
      by_cases hL : L.Nonempty
      · rw [dite_eq_left hL, dite_eq_left hUne]
        have hlt := hL_lt_U (L.max' hL) (Finset.max'_mem L hL)
          (U.min' hUne) (Finset.min'_mem U hUne)
        linarith
      · rw [dite_eq_right hL, dite_eq_left hUne]
        linarith
    have hS_lt_iff : ∀ z ∈ S, z < xNew ↔ z ∈ L0 := by
      intro z hz
      constructor
      · intro hlt
        by_contra hnot
        have hzU : z ∈ U := by
          simp only [L0, Finset.mem_filter, hz, true_and, not_lt] at hnot
          exact Finset.mem_filter.mpr ⟨hz, hnot⟩
        exact lt_asymm hlt (hU_gt z hzU)
      · intro hzL0
        have hzL : z ∈ L := by
          dsimp only [L]
          split_ifs with h0
          · exact Finset.mem_insert_of_mem hzL0
          · exact hzL0
        exact hL_lt z hzL
    have hS_ne : ∀ z ∈ S, z ≠ xNew := by
      intro z hz
      by_cases hzL0 : z ∈ L0
      · exact ((hS_lt_iff z hz).mpr hzL0).ne
      · have hzU : z ∈ U := by
          simp only [L0, Finset.mem_filter, hz, true_and, not_lt] at hzL0
          exact Finset.mem_filter.mpr ⟨hz, hzL0⟩
        exact (hU_gt z hzU).ne'
    let x' : Fin (k' + 1) → ℝ := Fin.snoc x xNew
    have hx'_mono : StrictMono x' := by
      intro i j hij
      induction j using Fin.lastCases with
      | last =>
        have hi_lt : i.val < k' := hij
        let i0 : Fin k' := ⟨i.val, hi_lt⟩
        have hi_eq : i = i0.castSucc := Fin.ext rfl
        have h0 : 0 < k' := by omega
        have hx_le : x i0 ≤ x ⟨k' - 1, by omega⟩ := by
          rcases eq_or_lt_of_le (show i0 ≤ ⟨k' - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
            with heq | hlt
          · rw [heq]
          · exact (hxMono hlt).le
        have hmemL : x ⟨k' - 1, by omega⟩ ∈ L := by
          dsimp only [L]
          rw [dite_eq_left h0]
          exact Finset.mem_insert_self _ _
        rw [hi_eq]
        dsimp only [x']
        rw [Fin.snoc_castSucc, Fin.snoc_last]
        exact lt_of_le_of_lt hx_le (hL_lt _ hmemL)
      | cast j0 =>
        have hi_lt : i.val < k' := lt_trans hij j0.isLt
        let i0 : Fin k' := ⟨i.val, hi_lt⟩
        have hi_eq : i = i0.castSucc := Fin.ext rfl
        rw [hi_eq]
        dsimp only [x']
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hxMono (Fin.mk_lt_mk.mpr hij)
    refine ⟨x', hx'_mono, ?_, ?_⟩
    · intro i j hij r
      induction j using Fin.lastCases with
      | last =>
        have hi_lt : i.val < k' := hij
        let i0 : Fin k' := ⟨i.val, hi_lt⟩
        have hi_eq : i = i0.castSucc := Fin.ext rfl
        rw [hi_eq]
        dsimp only [x']
        rw [Fin.snoc_castSucc, Fin.snoc_last]
        exact hS_ne (f (i0, r)) (Finset.mem_image.mpr ⟨(i0, r), Finset.mem_univ _, rfl⟩)
      | cast j0 =>
        have hi_lt : i.val < k' := lt_trans hij j0.isLt
        let i0 : Fin k' := ⟨i.val, hi_lt⟩
        have hi_eq : i = i0.castSucc := Fin.ext rfl
        rw [hi_eq]
        dsimp only [x']
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hxNe i0 j0 (Fin.mk_lt_mk.mpr hij) r
    · intro j
      induction j using Fin.lastCases with
      | last =>
        have hEq_set : (Finset.univ.filter fun p : Fin (k' + 1) × Fin m ↦
              x' p.1 + ((p.2.val + 1 : ℕ) : ℝ) < x' (Fin.last k')) =
            (Finset.univ.filter fun p : Fin k' × Fin m ↦ f p ∈ L0).map
              ⟨fun p ↦ (p.1.castSucc, p.2),
                fun a b h ↦ Prod.ext (Fin.castSucc_injective k' (congrArg Prod.fst h))
                  (congrArg (fun p : Fin (k' + 1) × Fin m ↦ p.2) h)⟩ := by
          ext ⟨i, r⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          induction i using Fin.lastCases with
          | last =>
            have hpos : (0 : ℝ) < ((r.val + 1 : ℕ) : ℝ) := by positivity
            constructor
            · intro hlt
              linarith
            · rintro ⟨p, _, hp⟩
              exact absurd (congrArg Prod.fst hp) (Fin.castSucc_ne_last p.1)
          | cast i0 =>
            dsimp only [x']
            rw [Fin.snoc_castSucc, Fin.snoc_last]
            constructor
            · intro hlt
              have hfS : f (i0, r) ∈ S :=
                Finset.mem_image.mpr ⟨(i0, r), Finset.mem_univ _, rfl⟩
              exact ⟨(i0, r), (hS_lt_iff _ hfS).mp hlt, rfl⟩
            · rintro ⟨p, hp, hEq⟩
              have hp1 : p.1 = i0 := Fin.castSucc_injective k' (congrArg Prod.fst hEq)
              have hp2 : p.2 = r := congrArg Prod.snd hEq
              subst hp1
              subst hp2
              have hfS : f (p.1, p.2) ∈ S :=
                Finset.mem_image.mpr ⟨(p.1, p.2), Finset.mem_univ _, rfl⟩
              exact (hS_lt_iff _ hfS).mpr hp
        rw [hEq_set, Finset.card_map]
        have himg : (Finset.univ.filter fun p : Fin k' × Fin m ↦ f p ∈ L0).image f = L0 := by
          ext z
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨p, hp, rfl⟩
            exact hp
          · intro hz
            obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hz).1
            exact ⟨p, hz, rfl⟩
        rw [← Finset.card_image_of_injective _ hf_inj, himg, card_filter_lt_rank_eq S ht_le]
        rfl
      | cast j0 =>
        have hEq_set : (Finset.univ.filter fun p : Fin (k' + 1) × Fin m ↦
              x' p.1 + ((p.2.val + 1 : ℕ) : ℝ) < x' j0.castSucc) =
            (Finset.univ.filter fun p : Fin k' × Fin m ↦
              x p.1 + ((p.2.val + 1 : ℕ) : ℝ) < x j0).map
              ⟨fun p ↦ (p.1.castSucc, p.2),
                fun a b h ↦ Prod.ext (Fin.castSucc_injective k' (congrArg Prod.fst h))
                  (congrArg (fun p : Fin (k' + 1) × Fin m ↦ p.2) h)⟩ := by
          ext ⟨i, r⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          induction i using Fin.lastCases with
          | last =>
            have hpos : (0 : ℝ) < ((r.val + 1 : ℕ) : ℝ) := by positivity
            have hlt_last : x' j0.castSucc < x' (Fin.last k') :=
              hx'_mono (Fin.castSucc_lt_last j0)
            constructor
            · intro hlt
              linarith
            · rintro ⟨p, _, hp⟩
              exact absurd (congrArg Prod.fst hp) (Fin.castSucc_ne_last p.1)
          | cast i0 =>
            dsimp only [x']
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            constructor
            · intro hlt
              exact ⟨(i0, r), hlt, rfl⟩
            · rintro ⟨p, hp, hEq⟩
              have hp1 : p.1 = i0 := Fin.castSucc_injective k' (congrArg Prod.fst hEq)
              have hp2 : p.2 = r := congrArg Prod.snd hEq
              subst hp1
              subst hp2
              exact hp
        rw [hEq_set, Finset.card_map]
        exact hxCnt j0

private lemma regionToSubdiagHit_surjective {n m : ℕ} :
    Function.Surjective (regionToSubdiagHit (n := n) (m := m)) := by
  intro s
  obtain ⟨x, hxMono, hxNe, hxCnt⟩ := exists_prefix_realization s n le_rfl
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hvC : v ∈ setAffineComplement (mCatalanArrangement n m) := by
    rw [mem_setAffineComplement_iff]
    intro H hH
    obtain ⟨i, j, hij, a, ha, rfl⟩ := mem_mCatalanArrangement_iff.mp hH
    rw [mem_typeAHyperplane_iff]
    change x i - x j ≠ a
    rcases ha with rfl | ⟨r, rfl | rfl⟩
    · exact sub_ne_zero.mpr (hxMono.injective.ne hij)
    · have hpos : (0 : ℝ) < ((r.val + 1 : ℕ) : ℝ) := by positivity
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have := hxMono hlt; linarith
      · intro h
        exact hxNe j i hgt r (by linarith)
    · have hpos : (0 : ℝ) < ((r.val + 1 : ℕ) : ℝ) := by positivity
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · intro h
        exact hxNe i j hlt r (by linarith)
      · have := hxMono hgt; linarith
  let R₀ : Region (mCatalanArrangement n m) := regionOfPoint hvC
  have hvR : v ∈ R₀ := mem_regionOfPoint_self hvC
  let R : ChamberRegion n m :=
    ⟨R₀, fun y hy i j hij ↦ by
      have hH : typeAHyperplane n i j hij.ne 0 ∈ mCatalanArrangement n m :=
        mem_mCatalanArrangement_iff.mpr ⟨i, j, hij.ne, 0, Or.inl rfl, rfl⟩
      have hlt := sub_lt_of_mem_region_of_mem hij.ne hH hvR hy
        (by change x i - x j < 0; linarith [hxMono hij])
      linarith⟩
  refine ⟨R, Subtype.ext (funext fun j ↦ ?_)⟩
  rw [regionToSubdiagHit_apply R hvR j]
  classical
  change ((Finset.univ : Finset (Fin n × Fin m)).filter
      fun p ↦ x p.1 + ((p.2.val + 1 : ℕ) : ℝ) < x j).card = s.1 j
  simpa using hxCnt j

/-- Bijection between fundamental-chamber regions of `\mathcal{C}_{n,[m]}` and `m`-subdiagonal
monotone sequences. -/
noncomputable def chamberRegionEquivSubdiagHit (n m : ℕ) :
    ChamberRegion n m ≃ SubdiagHitSeq n m :=
  Equiv.ofBijective regionToSubdiagHit
    ⟨regionToSubdiagHit_injective, regionToSubdiagHit_surjective⟩

/-- Applying `chamberRegionEquivSubdiagHit n m` agrees with `regionToSubdiagHit`. -/
@[simp]
theorem chamberRegionEquivSubdiagHit_apply {n m : ℕ} (R : ChamberRegion n m) :
    chamberRegionEquivSubdiagHit n m R = regionToSubdiagHit R := by
  rfl

end RegionBijection

end Papers.arxiv_2411_03756
