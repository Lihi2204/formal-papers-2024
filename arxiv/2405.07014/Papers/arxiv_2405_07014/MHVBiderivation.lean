module

public import Papers.arxiv_2405_07014.WOneHalfZeroBiderivation

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lie Biderivations, Commuting Maps, and Post-Lie Structures on `MHV`

Classifies Lie biderivations, commuting linear maps, and commutative post-Lie algebra structures
on the complex mirror Heisenberg–Virasoro Lie algebra `\mathfrak{D}` (`MHV`).

## Main declarations

- `Papers.arxiv_2405_07014.mhvUpsilon`: the symmetric bilinear family `\Upsilon_{\Omega}` on
  `\mathfrak{D}` parameterized by finitely supported sequences `\Omega : ℤ →₀ ℂ`.
- `Papers.arxiv_2405_07014.upsilon_single_zero_not_isLieBiderivation`: explicit counterexample
  showing `\Upsilon_{\Omega}` fails the Leibniz identity on `\mathfrak{D}` when `\Omega \neq 0`.
- `Papers.arxiv_2405_07014.IsLieBiderivation.mhv_eq_inner_add_upsilon` and
  `Papers.arxiv_2405_07014.isLieBiderivation_mhv_iff`: necessity of the paper's decomposition
  and the sharp classification showing every Lie biderivation of `\mathfrak{D}` is inner.
- `Papers.arxiv_2405_07014.isLieCommutingMap_mhv_iff`: classification of commuting linear maps
  on `\mathfrak{D}`.
- `Papers.arxiv_2405_07014.isTrivialPostLie_of_isCommutativePostLie_mhv`: triviality of every
  commutative post-Lie algebra structure on `\mathfrak{D}`.

## Source correspondence

`arXiv:2405.07014` (`main.tex`):

- Section 1.1, Theorem 1.6 (`\label{4.6}`, lines 236–263): `mhvUpsilon`,
  `upsilon_single_zero_not_isLieBiderivation`, `IsLieBiderivation.mhv_eq_inner_add_upsilon`,
  `isLieBiderivation_mhv_iff`.
- Section 1.2, Theorem 1.8 (lines 275–297): `isLieCommutingMap_mhv_iff`.
- Section 1.2, Theorem 1.10 (lines 313–337): `isTrivialPostLie_of_isCommutativePostLie_mhv`.

## Formalization Notes

- **Section 1.1, Theorem 1.6**: The paper states that a bilinear map `f` on
  `\mathfrak{D}` is a Lie biderivation if and only if
  `f(x, y) = \lambda [x, y] + \Upsilon_{\Omega}(x, y)` for some `\lambda \in \mathbb{C}` and
  finitely supported `\Omega = (\mu_k)_{k \in \mathbb{Z}}`. Necessity holds (indeed with
  `\Omega = 0`), whereas sufficiency fails whenever `\Omega \neq 0`: in `\mathfrak{D}` the
  Heisenberg bracket `[h_{m+1/2}, h_{n+1/2}] = (m + 1/2)\delta_{m+n+1, 0}\mathbf{l}` is nonzero,
  so for `\Omega = \delta_0` (`Finsupp.single 0 1`),
  `\Upsilon_{\Omega}([d_0, h_{-1/2}], d_0) = 0 \neq \tfrac{1}{4}\mathbf{l} =
  [\Upsilon_{\Omega}(d_0, d_0), h_{-1/2}] + [d_0, \Upsilon_{\Omega}(h_{-1/2}, d_0)]`
  (`upsilon_single_zero_not_isLieBiderivation`). Thus every Lie biderivation of `\mathfrak{D}` is
  inner (`isLieBiderivation_mhv_iff`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_07014

/-! ### 1. The Bilinear Family `\Upsilon_{\Omega}` on `\mathfrak{D}` -/

private lemma half_int_ne_zero (n : ℤ) : ((n : ℂ) + 1 / 2) ≠ 0 := by
  intro h
  have h2 : (2 : ℂ) * ((n : ℂ) + 1 / 2) = 0 := by rw [h, mul_zero]
  have h3 : ((2 * n + 1 : ℤ) : ℂ) = 0 := by push_cast; linear_combination h2
  have h4 : 2 * n + 1 = 0 := Int.cast_eq_zero.mp h3
  omega

/-- Basis action of `\Upsilon_{\Omega}` on `MHVBasis`. -/
def mhvUpsilonBasis (Ω : ℤ →₀ ℂ) : MHVBasis → MHVBasis → MHV
  | .d m, .d n => Ω.sum fun k c ↦ (c * ((k : ℂ) + 1 / 2)) • MHV.h (m + n + k)
  | _, _ => 0

@[simp]
theorem mhvUpsilonBasis_d_d (Ω : ℤ →₀ ℂ) (m n : ℤ) :
    mhvUpsilonBasis Ω (.d m) (.d n) =
      Ω.sum fun k c ↦ (c * ((k : ℂ) + 1 / 2)) • MHV.h (m + n + k) :=
  rfl

@[simp] theorem mhvUpsilonBasis_d_h (Ω : ℤ →₀ ℂ) (m n : ℤ) :
    mhvUpsilonBasis Ω (.d m) (.h n) = 0 := rfl
@[simp] theorem mhvUpsilonBasis_h_d (Ω : ℤ →₀ ℂ) (m n : ℤ) :
    mhvUpsilonBasis Ω (.h m) (.d n) = 0 := rfl
@[simp] theorem mhvUpsilonBasis_h_h (Ω : ℤ →₀ ℂ) (m n : ℤ) :
    mhvUpsilonBasis Ω (.h m) (.h n) = 0 := rfl
@[simp] theorem mhvUpsilonBasis_c_left (Ω : ℤ →₀ ℂ) (j : MHVBasis) :
    mhvUpsilonBasis Ω .c j = 0 := by cases j <;> rfl
@[simp] theorem mhvUpsilonBasis_c_right (Ω : ℤ →₀ ℂ) (i : MHVBasis) :
    mhvUpsilonBasis Ω i .c = 0 := by cases i <;> rfl
@[simp] theorem mhvUpsilonBasis_l_left (Ω : ℤ →₀ ℂ) (j : MHVBasis) :
    mhvUpsilonBasis Ω .l j = 0 := by cases j <;> rfl
@[simp] theorem mhvUpsilonBasis_l_right (Ω : ℤ →₀ ℂ) (i : MHVBasis) :
    mhvUpsilonBasis Ω i .l = 0 := by cases i <;> rfl

/-- The symmetric bilinear map `\Upsilon_{\Omega}` on `\mathfrak{D}` defined by
`\Upsilon_{\Omega}(d_m, d_n) = \sum_{k \in \mathbb{Z}} (k + 1/2)\mu_k h_{m+n+k+1/2}` and zero on
all other basis pairs. -/
def mhvUpsilon (Ω : ℤ →₀ ℂ) : MHV →ₗ[ℂ] MHV →ₗ[ℂ] MHV :=
  LinearMap.mk₂ ℂ
    (fun x y ↦ x.toFinsupp.sum fun i a ↦ y.toFinsupp.sum fun j b ↦
      (a * b) • mhvUpsilonBasis Ω i j)
    (fun x₁ x₂ y ↦ by
      simp only [MHV.add_toFinsupp]
      rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by
        simp only [add_mul, add_smul, Finsupp.sum_add])])
    (fun r x y ↦ by
      simp only [MHV.smul_toFinsupp]
      by_cases hr : r = 0
      · subst hr; simp [Finsupp.sum]
      · simp only [Finsupp.sum, Finsupp.support_smul_eq hr, Finsupp.coe_smul, Pi.smul_apply,
          smul_eq_mul, mul_assoc]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul])
    (fun x y₁ y₂ ↦ by
      simp only [MHV.add_toFinsupp]
      have hinner : ∀ i : MHVBasis, ∀ a : ℂ,
          (y₁.toFinsupp + y₂.toFinsupp).sum (fun j b ↦ (a * b) • mhvUpsilonBasis Ω i j) =
            y₁.toFinsupp.sum (fun j b ↦ (a * b) • mhvUpsilonBasis Ω i j) +
            y₂.toFinsupp.sum (fun j b ↦ (a * b) • mhvUpsilonBasis Ω i j) := fun i a ↦
        Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by
          simp only [mul_add, add_smul])
      simp only [hinner, Finsupp.sum_add])
    (fun r x y ↦ by
      simp only [MHV.smul_toFinsupp]
      by_cases hr : r = 0
      · subst hr; simp [Finsupp.sum]
      · simp only [Finsupp.sum, Finsupp.support_smul_eq hr, Finsupp.coe_smul, Pi.smul_apply,
          smul_eq_mul]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul]; congr 1; ring)

/-- Coordinate expansion of `mhvUpsilon`. -/
theorem mhvUpsilon_apply (Ω : ℤ →₀ ℂ) (x y : MHV) :
    mhvUpsilon Ω x y =
      x.toFinsupp.sum fun i a ↦ y.toFinsupp.sum fun j b ↦ (a * b) • mhvUpsilonBasis Ω i j :=
  rfl

@[simp]
theorem mhvUpsilon_basis (Ω : ℤ →₀ ℂ) (i j : MHVBasis) :
    mhvUpsilon Ω (MHV.basis i) (MHV.basis j) = mhvUpsilonBasis Ω i j := by
  rw [mhvUpsilon_apply, MHV.basis_toFinsupp, MHV.basis_toFinsupp]
  rw [Finsupp.sum_single_index (by simp [Finsupp.sum]), Finsupp.sum_single_index (by simp)]
  simp

@[simp]
theorem mhvUpsilon_d_d (Ω : ℤ →₀ ℂ) (m n : ℤ) :
    mhvUpsilon Ω (MHV.d m) (MHV.d n) =
      Ω.sum fun k c ↦ (c * ((k : ℂ) + 1 / 2)) • MHV.h (m + n + k) :=
  mhvUpsilon_basis Ω (.d m) (.d n)

@[simp] theorem mhvUpsilon_d_h (Ω : ℤ →₀ ℂ) (m n : ℤ) :
    mhvUpsilon Ω (MHV.d m) (MHV.h n) = 0 := mhvUpsilon_basis Ω (.d m) (.h n)
@[simp] theorem mhvUpsilon_h_d (Ω : ℤ →₀ ℂ) (m n : ℤ) :
    mhvUpsilon Ω (MHV.h m) (MHV.d n) = 0 := mhvUpsilon_basis Ω (.h m) (.d n)
@[simp] theorem mhvUpsilon_h_h (Ω : ℤ →₀ ℂ) (m n : ℤ) :
    mhvUpsilon Ω (MHV.h m) (MHV.h n) = 0 := mhvUpsilon_basis Ω (.h m) (.h n)

@[simp] theorem mhvUpsilon_c_left (Ω : ℤ →₀ ℂ) (y : MHV) : mhvUpsilon Ω MHV.c y = 0 := by
  rw [mhvUpsilon_apply, MHV.c_toFinsupp, Finsupp.sum_single_index (by simp [Finsupp.sum])]
  apply Finset.sum_eq_zero; intro j _; simp

@[simp] theorem mhvUpsilon_c_right (Ω : ℤ →₀ ℂ) (x : MHV) : mhvUpsilon Ω x MHV.c = 0 := by
  rw [mhvUpsilon_apply, Finsupp.sum]
  apply Finset.sum_eq_zero; intro i _
  rw [MHV.c_toFinsupp, Finsupp.sum_single_index (by simp)]
  simp

@[simp] theorem mhvUpsilon_l_left (Ω : ℤ →₀ ℂ) (y : MHV) : mhvUpsilon Ω MHV.l y = 0 := by
  rw [mhvUpsilon_apply, MHV.l_toFinsupp, Finsupp.sum_single_index (by simp [Finsupp.sum])]
  apply Finset.sum_eq_zero; intro j _; simp

@[simp] theorem mhvUpsilon_l_right (Ω : ℤ →₀ ℂ) (x : MHV) : mhvUpsilon Ω x MHV.l = 0 := by
  rw [mhvUpsilon_apply, Finsupp.sum]
  apply Finset.sum_eq_zero; intro i _
  rw [MHV.l_toFinsupp, Finsupp.sum_single_index (by simp)]
  simp

/-- Symmetry `\Upsilon_{\Omega}(x, y) = \Upsilon_{\Omega}(y, x)` on `\mathfrak{D}`. -/
theorem mhvUpsilon_symm (Ω : ℤ →₀ ℂ) (x y : MHV) :
    mhvUpsilon Ω x y = mhvUpsilon Ω y x := by
  have hbasis : ∀ i j : MHVBasis, mhvUpsilonBasis Ω i j = mhvUpsilonBasis Ω j i := by
    intro i j
    cases i <;> cases j <;> simp [add_comm]
  conv_lhs => rw [MHV.eq_sum_basis x, MHV.eq_sum_basis y]
  conv_rhs => rw [MHV.eq_sum_basis x, MHV.eq_sum_basis y]
  simp only [Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    mhvUpsilon_basis, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, smul_smul, mul_comm, hbasis i j]

/-- Compatibility of `mhvUpsilon` and `centerlessMHVUpsilon` under `mhvToCenterless`. -/
theorem mhvToCenterless_mhvUpsilon (Ω : ℤ →₀ ℂ) (x y : MHV) :
    mhvToCenterless (mhvUpsilon Ω x y) =
      centerlessMHVUpsilon Ω (mhvToCenterless x) (mhvToCenterless y) := by
  have hbasis : ∀ i j : MHVBasis,
      mhvToCenterless (mhvUpsilon Ω (MHV.basis i) (MHV.basis j)) =
        centerlessMHVUpsilon Ω (mhvToCenterless (MHV.basis i))
          (mhvToCenterless (MHV.basis j)) := by
    intro i j
    cases i <;> cases j <;> simp [Finsupp.sum, map_sum, map_smul]
  conv_lhs => rw [MHV.eq_sum_basis x, MHV.eq_sum_basis y]
  conv_rhs => rw [MHV.eq_sum_basis x, MHV.eq_sum_basis y]
  simp only [Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hbasis]

/-! ### 2. Counterexample to Sufficiency in Theorem 1.6 -/

/-- For `\Omega = \delta_0` (`Finsupp.single 0 1`), `\Upsilon_{\Omega}` is NOT a Lie biderivation
of `\mathfrak{D}`: the left Leibniz identity fails on `(d_0, h_{-1/2}, d_0)` with discrepancy
`\frac{1}{4}\mathbf{l}`. -/
theorem upsilon_single_zero_not_isLieBiderivation :
    ¬ IsLieBiderivation ℂ MHV (mhvUpsilon (Finsupp.single 0 1)) := by
  intro h
  have hleib := h.left_leibniz (MHV.d 0) (MHV.h (-1)) (MHV.d 0)
  rw [MHV.bracket_d_h, mhvUpsilon_d_d, mhvUpsilon_h_d, map_smul, LinearMap.smul_apply,
    mhvUpsilon_h_d, smul_zero, lie_zero, add_zero] at hleib
  rw [Finsupp.sum_single_index (by simp)] at hleib
  simp only [one_mul, Int.cast_zero, zero_add, add_zero, smul_lie, MHV.bracket_h_h,
    MHV.heisenbergCocycle_def] at hleib
  have hc := congrArg (fun z : MHV ↦ z.toFinsupp .l) hleib
  simp only [MHV.zero_toFinsupp, Finsupp.zero_apply, MHV.smul_toFinsupp, Finsupp.smul_apply,
    smul_eq_mul, MHV.l_toFinsupp, Finsupp.single_eq_same] at hc
  norm_num at hc

/-! ### 3. Classification of Lie Biderivations on `\mathfrak{D}` (Theorem 1.6) -/

private lemma mhv_center_mem {z : MHV} (hz : z ∈ LieAlgebra.center ℂ MHV) :
    z = z.toFinsupp .c • MHV.c + z.toFinsupp .l • MHV.l := by
  change z ∈ (LieAlgebra.center ℂ MHV : Submodule ℂ MHV) at hz
  rw [center_mhv_eq] at hz
  induction hz using Submodule.span_induction with
  | mem w hw =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl <;> ext b <;> cases b <;> simp [Finsupp.single_eq_of_ne]
  | zero => simp
  | add u v _ _ hu hv =>
    conv_lhs => rw [hu, hv]
    ext b; cases b <;> simp
  | smul r u _ hu =>
    conv_lhs => rw [hu]
    ext b; cases b <;> simp

private lemma mhv_apply_center_left {f : MHV →ₗ[ℂ] MHV →ₗ[ℂ] MHV}
    (hf : IsLieBiderivation ℂ MHV f) {z : MHV} (hz : z ∈ LieAlgebra.center ℂ MHV) (y : MHV) :
    f z y = 0 :=
  hf.apply_center_left derivedSeries_mhv_eq_top hz y

private lemma mhv_apply_center_right {f : MHV →ₗ[ℂ] MHV →ₗ[ℂ] MHV}
    (hf : IsLieBiderivation ℂ MHV f) {z : MHV} (hz : z ∈ LieAlgebra.center ℂ MHV) (x : MHV) :
    f x z = 0 :=
  hf.apply_center_right derivedSeries_mhv_eq_top hz x

private def pushToCenterless (f : MHV →ₗ[ℂ] MHV →ₗ[ℂ] MHV) :
    CenterlessMHV →ₗ[ℂ] CenterlessMHV →ₗ[ℂ] CenterlessMHV :=
  LinearMap.mk₂ ℂ
    (fun u v ↦ mhvToCenterless (f (centerlessToMHVLinear u) (centerlessToMHVLinear v)))
    (fun u₁ u₂ v ↦ by simp [map_add])
    (fun r u v ↦ by simp [map_smul])
    (fun u v₁ v₂ ↦ by simp [map_add])
    (fun r u v ↦ by simp [map_smul])

private lemma isLieBiderivation_pushToCenterless {f : MHV →ₗ[ℂ] MHV →ₗ[ℂ] MHV}
    (hf : IsLieBiderivation ℂ MHV f) :
    IsLieBiderivation ℂ CenterlessMHV (pushToCenterless f) := by
  have hsec : ∀ u v : CenterlessMHV,
      centerlessToMHVLinear ⁅u, v⁆ - ⁅centerlessToMHVLinear u, centerlessToMHVLinear v⁆ ∈
        LieAlgebra.center ℂ MHV := by
    intro u v
    rw [← ker_mhvToCenterless_eq_center, LieHom.mem_ker]
    change mhvToCenterless
        (centerlessToMHVLinear ⁅u, v⁆ - ⁅centerlessToMHVLinear u, centerlessToMHVLinear v⁆) = 0
    rw [map_sub, LieHom.map_lie, mhvToCenterless_centerlessToMHVLinear,
      mhvToCenterless_centerlessToMHVLinear, mhvToCenterless_centerlessToMHVLinear, sub_self]
  refine ⟨fun u v w ↦ ?_, fun u v w ↦ ?_⟩
  · simp only [pushToCenterless, LinearMap.mk₂_apply]
    have hdiff : f (centerlessToMHVLinear ⁅u, v⁆) (centerlessToMHVLinear w) =
        f ⁅centerlessToMHVLinear u, centerlessToMHVLinear v⁆ (centerlessToMHVLinear w) := by
      rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]
      exact mhv_apply_center_left hf (hsec u v) _
    rw [hdiff, hf.left_leibniz, map_add, LieHom.map_lie, LieHom.map_lie,
      mhvToCenterless_centerlessToMHVLinear, mhvToCenterless_centerlessToMHVLinear]
  · simp only [pushToCenterless, LinearMap.mk₂_apply]
    have hdiff : f (centerlessToMHVLinear u) (centerlessToMHVLinear ⁅v, w⁆) =
        f (centerlessToMHVLinear u) ⁅centerlessToMHVLinear v, centerlessToMHVLinear w⁆ := by
      rw [← sub_eq_zero, ← map_sub]
      exact mhv_apply_center_right hf (hsec v w) _
    rw [hdiff, hf.right_leibniz, map_add, LieHom.map_lie, LieHom.map_lie,
      mhvToCenterless_centerlessToMHVLinear, mhvToCenterless_centerlessToMHVLinear]

private lemma toFinsupp_finsetSum {ι : Type*} (s : Finset ι) (g : ι → MHV) (b : MHVBasis) :
    (∑ i ∈ s, g i).toFinsupp b = ∑ i ∈ s, (g i).toFinsupp b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert k S hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, MHV.add_toFinsupp, Finsupp.add_apply, ih]

private lemma bracket_mhvUpsilon_d_zero_h_l (Ω : ℤ →₀ ℂ) (m n : ℤ) :
    ⁅mhvUpsilon Ω (MHV.d m) (MHV.d 0), MHV.h n⁆.toFinsupp .l =
      Ω (-n - 1 - m) * ((-n - 1 - m : ℤ) + 1 / 2) * ((m + (-n - 1 - m) : ℤ) + 1 / 2) := by
  rw [mhvUpsilon_d_d, Finsupp.sum, MHV.bracket_sum_left, toFinsupp_finsetSum]
  have hterm : ∀ k : ℤ,
      (⁅(Ω k * ((k : ℂ) + 1 / 2)) • MHV.h (m + 0 + k), MHV.h n⁆).toFinsupp .l =
        if k = -n - 1 - m then
          Ω (-n - 1 - m) * ((-n - 1 - m : ℤ) + 1 / 2) * ((m + (-n - 1 - m) : ℤ) + 1 / 2)
        else 0 := by
    intro k
    rw [smul_lie, MHV.bracket_h_h, MHV.heisenbergCocycle_def]
    split_ifs with hk hsum
    · subst hsum
      have hidx : m + 0 + (-n - 1 - m) = m + (-n - 1 - m) := by omega
      rw [hidx]
      simp only [MHV.smul_toFinsupp, Finsupp.smul_apply, smul_eq_mul, MHV.l_toFinsupp,
        Finsupp.single_eq_same, mul_one, Int.cast_sub, Int.cast_neg, Int.cast_one, Int.cast_add]
    · exfalso; omega
    · subst k; exfalso; omega
    · simp
  simp only [hterm, Finset.sum_ite_eq', Finsupp.mem_support_iff]
  split_ifs with hs
  · rfl
  · have hΩ0 : Ω (-n - 1 - m) = 0 := not_not.mp hs
    simp [hΩ0]

private lemma mhv_biderivation_eq_inner {f : MHV →ₗ[ℂ] MHV →ₗ[ℂ] MHV}
    (hf : IsLieBiderivation ℂ MHV f) :
    ∃ lam : ℂ, ∀ x y : MHV, f x y = lam • ⁅x, y⁆ := by
  rcases (isLieBiderivation_centerlessMHV_iff (pushToCenterless f)).mp
    (isLieBiderivation_pushToCenterless hf) with ⟨lam, Ω, hbar⟩
  let r : MHV →ₗ[ℂ] MHV →ₗ[ℂ] MHV :=
    f - (lam • LieAlgebra.lieBracket ℂ MHV + mhvUpsilon Ω)
  have hr_apply : ∀ x y : MHV, r x y = f x y - (lam • ⁅x, y⁆ + mhvUpsilon Ω x y) :=
    fun _ _ ↦ rfl
  have hr_br_right : ∀ {z : MHV} (hz : z ∈ LieAlgebra.center ℂ MHV) (w : MHV), ⁅w, z⁆ = 0 :=
    fun {z} hz w ↦ (LieModule.mem_maxTrivSubmodule ℂ MHV MHV z).mp hz w
  have hr_br_left : ∀ {z : MHV} (hz : z ∈ LieAlgebra.center ℂ MHV) (w : MHV), ⁅z, w⁆ = 0 :=
    fun hz w ↦ by rw [← lie_skew, hr_br_right hz w, neg_zero]
  have hr_center : ∀ x y : MHV, r x y ∈ LieAlgebra.center ℂ MHV := by
    intro x y
    have hx : x - centerlessToMHVLinear (mhvToCenterless x) ∈ LieAlgebra.center ℂ MHV := by
      rw [← ker_mhvToCenterless_eq_center, LieHom.mem_ker]
      change mhvToCenterless (x - centerlessToMHVLinear (mhvToCenterless x)) = 0
      rw [map_sub, mhvToCenterless_centerlessToMHVLinear, sub_self]
    have hy : y - centerlessToMHVLinear (mhvToCenterless y) ∈ LieAlgebra.center ℂ MHV := by
      rw [← ker_mhvToCenterless_eq_center, LieHom.mem_ker]
      change mhvToCenterless (y - centerlessToMHVLinear (mhvToCenterless y)) = 0
      rw [map_sub, mhvToCenterless_centerlessToMHVLinear, sub_self]
    have hcenter_r : ∀ {z : MHV} (hz : z ∈ LieAlgebra.center ℂ MHV) (w : MHV),
        r z w = 0 ∧ r w z = 0 := by
      intro z hz w
      have hzc : ⁅z, w⁆ = 0 := hr_br_left hz w
      have hcw : ⁅w, z⁆ = 0 := hr_br_right hz w
      have huz : ∀ {a : MHV}, a ∈ LieAlgebra.center ℂ MHV →
          mhvUpsilon Ω a w = 0 ∧ mhvUpsilon Ω w a = 0 := by
        intro a ha
        rw [mhv_center_mem ha]
        simp [map_add, map_smul]
      exact ⟨by simp [hr_apply, mhv_apply_center_left hf hz, hzc, (huz hz).1],
             by simp [hr_apply, mhv_apply_center_right hf hz, hcw, (huz hz).2]⟩
    have hred : r x y =
        r (centerlessToMHVLinear (mhvToCenterless x))
          (centerlessToMHVLinear (mhvToCenterless y)) := by
      have h1 : r (x - centerlessToMHVLinear (mhvToCenterless x)) y =
          r x y - r (centerlessToMHVLinear (mhvToCenterless x)) y := by
        rw [map_sub, LinearMap.sub_apply]
      have h2 : r (centerlessToMHVLinear (mhvToCenterless x))
          (y - centerlessToMHVLinear (mhvToCenterless y)) =
          r (centerlessToMHVLinear (mhvToCenterless x)) y -
          r (centerlessToMHVLinear (mhvToCenterless x))
            (centerlessToMHVLinear (mhvToCenterless y)) := by
        rw [map_sub]
      rw [sub_eq_zero.mp (h1.symm.trans (hcenter_r hx y).1),
        sub_eq_zero.mp (h2.symm.trans (hcenter_r hy (centerlessToMHVLinear (mhvToCenterless x))).2)]
    rw [hred, ← ker_mhvToCenterless_eq_center, LieHom.mem_ker]
    change mhvToCenterless (r (centerlessToMHVLinear (mhvToCenterless x))
      (centerlessToMHVLinear (mhvToCenterless y))) = 0
    rw [hr_apply, map_sub, map_add, map_smul, LieHom.map_lie,
      mhvToCenterless_centerlessToMHVLinear, mhvToCenterless_centerlessToMHVLinear,
      mhvToCenterless_mhvUpsilon, mhvToCenterless_centerlessToMHVLinear,
      mhvToCenterless_centerlessToMHVLinear]
    exact sub_eq_zero.mpr (hbar (mhvToCenterless x) (mhvToCenterless y))
  have hmhvUpsilon_zero : ∀ x y : MHV, mhvUpsilon 0 x y = 0 := by
    intro x y
    rw [mhvUpsilon_apply]
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    cases i <;> cases j <;> simp [Finsupp.sum]
  have hΩ : ∀ k : ℤ, Ω k = 0 := by
    intro k
    have hleib_m : ∀ m : ℤ,
        (((m + k : ℤ) : ℂ) + 1 / 2) * (r (MHV.h (-k - 1)) (MHV.d 0)).toFinsupp .l =
          Ω k * ((k : ℂ) + 1 / 2) * (((m + k : ℤ) : ℂ) + 1 / 2) := by
      intro m
      have h1 := hf.left_leibniz (MHV.d m) (MHV.h (-k - 1 - m)) (MHV.d 0)
      have hidx1 : m + (-k - 1 - m) = -k - 1 := by omega
      have hcoeff1 : -(((-k - 1 - m : ℤ) : ℂ) + 1 / 2) = (((m + k : ℤ) : ℂ) + 1 / 2) := by
        push_cast; ring
      rw [MHV.bracket_d_h, hidx1, hcoeff1, map_smul, LinearMap.smul_apply] at h1
      have hf1 : f (MHV.h (-k - 1)) (MHV.d 0) =
          lam • ⁅MHV.h (-k - 1), MHV.d 0⁆ + r (MHV.h (-k - 1)) (MHV.d 0) := by
        have := hr_apply (MHV.h (-k - 1)) (MHV.d 0)
        rw [mhvUpsilon_h_d, add_zero] at this
        exact sub_eq_iff_eq_add'.mp this.symm
      have hf2 : f (MHV.d m) (MHV.d 0) =
          lam • ⁅MHV.d m, MHV.d 0⁆ + mhvUpsilon Ω (MHV.d m) (MHV.d 0) +
            r (MHV.d m) (MHV.d 0) :=
        sub_eq_iff_eq_add'.mp (hr_apply (MHV.d m) (MHV.d 0)).symm
      have hf3 : f (MHV.h (-k - 1 - m)) (MHV.d 0) =
          lam • ⁅MHV.h (-k - 1 - m), MHV.d 0⁆ + r (MHV.h (-k - 1 - m)) (MHV.d 0) := by
        have := hr_apply (MHV.h (-k - 1 - m)) (MHV.d 0)
        rw [mhvUpsilon_h_d, add_zero] at this
        exact sub_eq_iff_eq_add'.mp this.symm
      rw [hf1, hf2, hf3, add_lie, add_lie, lie_add,
        hr_br_left (hr_center _ _) _, hr_br_right (hr_center _ _) _, add_zero, add_zero] at h1
      have hjac : ⁅lam • ⁅MHV.d m, MHV.d 0⁆, MHV.h (-k - 1 - m)⁆ +
          ⁅MHV.d m, lam • ⁅MHV.h (-k - 1 - m), MHV.d 0⁆⁆ =
          (((m + k : ℤ) : ℂ) + 1 / 2) • (lam • ⁅MHV.h (-k - 1), MHV.d 0⁆) := by
        have hstep := (IsInnerLieBiderivation.isLieBiderivation
          (f := lam • LieAlgebra.lieBracket ℂ MHV) ⟨lam, fun _ _ ↦ rfl⟩).left_leibniz
          (MHV.d m) (MHV.h (-k - 1 - m)) (MHV.d 0)
        simp only [LinearMap.smul_apply, LieAlgebra.lieBracket_apply] at hstep
        rw [MHV.bracket_d_h, hidx1, hcoeff1, smul_lie, smul_comm] at hstep
        exact hstep.symm
      have h1' : (((m + k : ℤ) : ℂ) + 1 / 2) • (lam • ⁅MHV.h (-k - 1), MHV.d 0⁆) +
          (((m + k : ℤ) : ℂ) + 1 / 2) • r (MHV.h (-k - 1)) (MHV.d 0) =
          (((m + k : ℤ) : ℂ) + 1 / 2) • (lam • ⁅MHV.h (-k - 1), MHV.d 0⁆) +
          ⁅mhvUpsilon Ω (MHV.d m) (MHV.d 0), MHV.h (-k - 1 - m)⁆ := by
        calc
          _ = (((m + k : ℤ) : ℂ) + 1 / 2) •
                (lam • ⁅MHV.h (-k - 1), MHV.d 0⁆ + r (MHV.h (-k - 1)) (MHV.d 0)) := by
            rw [smul_add]
          _ = _ := h1
          _ = ⁅lam • ⁅MHV.d m, MHV.d 0⁆, MHV.h (-k - 1 - m)⁆ +
                ⁅MHV.d m, lam • ⁅MHV.h (-k - 1 - m), MHV.d 0⁆⁆ +
                ⁅mhvUpsilon Ω (MHV.d m) (MHV.d 0), MHV.h (-k - 1 - m)⁆ := by abel
          _ = _ := by rw [hjac]
      have h1'' := add_left_cancel h1'
      have hc := congrArg (fun z : MHV ↦ z.toFinsupp .l) h1''
      rw [MHV.smul_toFinsupp, Finsupp.smul_apply, smul_eq_mul, bracket_mhvUpsilon_d_zero_h_l] at hc
      have hkidx : -(-k - 1 - m) - 1 - m = k := by ring
      rw [hkidx] at hc
      exact hc
    have h0 := hleib_m 0
    have h1 := hleib_m 1
    have hdiff : (r (MHV.h (-k - 1)) (MHV.d 0)).toFinsupp .l = Ω k * ((k : ℂ) + 1 / 2) := by
      have hsub :
          ((((1 + k : ℤ) : ℂ) + 1 / 2) - (((0 + k : ℤ) : ℂ) + 1 / 2)) *
            (r (MHV.h (-k - 1)) (MHV.d 0)).toFinsupp .l =
          Ω k * ((k : ℂ) + 1 / 2) *
            ((((1 + k : ℤ) : ℂ) + 1 / 2) - (((0 + k : ℤ) : ℂ) + 1 / 2)) := by
        linear_combination h1 - h0
      have hone : (((1 + k : ℤ) : ℂ) + 1 / 2) - (((0 + k : ℤ) : ℂ) + 1 / 2) = 1 := by
        push_cast; ring
      rw [hone, one_mul, mul_one] at hsub
      exact hsub
    have hrleib := hf.right_leibniz (MHV.h (-k - 1)) (MHV.d 1) (MHV.d (-1))
    rw [MHV.bracket_d_d, MHV.virasoroCocycle_def] at hrleib
    simp only [sub_neg_eq_add, Int.reduceAdd, Int.cast_ofNat, ↓reduceIte, Int.one_pow, sub_self,
      Int.cast_zero, zero_div, zero_smul, add_zero, map_smul] at hrleib
    have hrc := congrArg (fun z : MHV ↦ z.toFinsupp .l) hrleib
    have hno_l : ∀ (w : MHV) (p : ℤ), ⁅w, MHV.d p⁆.toFinsupp .l = 0 := by
      intro w p
      conv_lhs => rw [MHV.eq_sum_basis w]
      simp only [Finsupp.sum, MHV.bracket_sum_left, MHV.bracket_smul_left]
      have hcoord : ∀ s : Finset MHVBasis,
          (∑ i ∈ s, w.toFinsupp i • ⁅MHV.basis i, MHV.d p⁆).toFinsupp .l =
            ∑ i ∈ s, (w.toFinsupp i • ⁅MHV.basis i, MHV.d p⁆).toFinsupp .l := by
        intro s; classical
        induction s using Finset.induction with
        | empty => simp
        | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, MHV.add_toFinsupp,
            Finsupp.add_apply, ih]
      rw [hcoord]
      apply Finset.sum_eq_zero; intro i _
      cases i with
      | d m =>
        simp only [MHV.basis_d, MHV.bracket_d_d, MHV.virasoroCocycle_def]
        split_ifs <;> simp [Finsupp.single_eq_of_ne]
      | h n => simp [Finsupp.single_eq_of_ne]
      | c => simp
      | l => simp
    rw [← lie_skew (MHV.d 1), MHV.add_toFinsupp, MHV.neg_toFinsupp, Finsupp.add_apply,
      Finsupp.neg_apply, hno_l, hno_l] at hrc
    simp only [MHV.smul_toFinsupp, Finsupp.smul_apply, smul_eq_mul, neg_zero, add_zero] at hrc
    have hfl0 : (f (MHV.h (-k - 1)) (MHV.d 0)).toFinsupp .l = 0 :=
      (mul_eq_zero.mp hrc).resolve_left (by norm_num)
    have hrl0 : (r (MHV.h (-k - 1)) (MHV.d 0)).toFinsupp .l = 0 := by
      rw [hr_apply, mhvUpsilon_h_d, add_zero, MHV.sub_toFinsupp, Finsupp.sub_apply, hfl0,
        MHV.smul_toFinsupp, Finsupp.smul_apply, smul_eq_mul, MHV.bracket_h_d]
      simp [Finsupp.single_eq_of_ne]
    rw [hrl0] at hdiff
    exact (mul_eq_zero.mp hdiff.symm).resolve_right (half_int_ne_zero k)
  have hΩ_eq : Ω = 0 := Finsupp.ext hΩ
  have hr_zero : ∀ x y : MHV, r x y = 0 := by
    have h1 : ∀ u v y : MHV, r ⁅u, v⁆ y = 0 := by
      intro u v y
      have hleib := hf.left_leibniz u v y
      have hf1 : f u y = lam • ⁅u, y⁆ + r u y := by
        have := hr_apply u y; rw [hΩ_eq, hmhvUpsilon_zero, add_zero] at this
        exact sub_eq_iff_eq_add'.mp this.symm
      have hf2 : f v y = lam • ⁅v, y⁆ + r v y := by
        have := hr_apply v y; rw [hΩ_eq, hmhvUpsilon_zero, add_zero] at this
        exact sub_eq_iff_eq_add'.mp this.symm
      have hfr : f ⁅u, v⁆ y = lam • ⁅⁅u, v⁆, y⁆ + r ⁅u, v⁆ y := by
        have := hr_apply ⁅u, v⁆ y; rw [hΩ_eq, hmhvUpsilon_zero, add_zero] at this
        exact sub_eq_iff_eq_add'.mp this.symm
      rw [hfr, hf1, hf2, add_lie, lie_add, hr_br_left (hr_center u y) v,
        hr_br_right (hr_center v y) u, add_zero, add_zero] at hleib
      have hjac := (IsInnerLieBiderivation.isLieBiderivation
        (f := lam • LieAlgebra.lieBracket ℂ MHV) ⟨lam, fun _ _ ↦ rfl⟩).left_leibniz u v y
      simp only [LinearMap.smul_apply, LieAlgebra.lieBracket_apply] at hjac
      rw [hjac] at hleib
      simpa using hleib
    intro x y
    have hx : x ∈ Submodule.span ℂ {⁅u, v⁆ | (u : MHV) (v : MHV)} := by
      rw [← LieAlgebra.coe_derivedSeries_one_eq, derivedSeries_mhv_eq_top]; simp
    induction hx using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨u, v, rfl⟩
      exact h1 u v y
    | zero => simp
    | add u v _ _ hu hv => simp [hu, hv]
    | smul c u _ hu => simp [hu]
  refine ⟨lam, fun x y ↦ ?_⟩
  have h := hr_apply x y
  rw [hr_zero x y, hΩ_eq, hmhvUpsilon_zero, add_zero] at h
  exact sub_eq_zero.mp h.symm

/-- Necessity direction of Theorem 1.6: every Lie biderivation `f` of
`\mathfrak{D}` has the form `f x y = lam • ⁅x, y⁆ + mhvUpsilon Ω x y` (with `Ω = 0`). -/
theorem IsLieBiderivation.mhv_eq_inner_add_upsilon
    {f : MHV →ₗ[ℂ] MHV →ₗ[ℂ] MHV} (hf : IsLieBiderivation ℂ MHV f) :
    ∃ (lam : ℂ) (Ω : ℤ →₀ ℂ), ∀ x y : MHV, f x y = lam • ⁅x, y⁆ + mhvUpsilon Ω x y := by
  rcases mhv_biderivation_eq_inner hf with ⟨lam, h⟩
  refine ⟨lam, 0, fun x y ↦ ?_⟩
  have h0 : mhvUpsilon 0 x y = 0 := by
    rw [mhvUpsilon_apply]
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    cases i <;> cases j <;> simp [Finsupp.sum]
  rw [h0, add_zero]
  exact h x y

/-- Complete classification of Lie biderivations on `\mathfrak{D}`: a bilinear map `f` on
`\mathfrak{D}` is a Lie biderivation if and only if it is inner, i.e., `f x y = lam • ⁅x, y⁆`
for some `lam : ℂ`. -/
theorem isLieBiderivation_mhv_iff (f : MHV →ₗ[ℂ] MHV →ₗ[ℂ] MHV) :
    IsLieBiderivation ℂ MHV f ↔ ∃ lam : ℂ, ∀ x y : MHV, f x y = lam • ⁅x, y⁆ :=
  ⟨mhv_biderivation_eq_inner, fun h ↦ IsInnerLieBiderivation.isLieBiderivation h⟩

/-! ### 4. Commuting Linear Maps and Post-Lie Structures on `\mathfrak{D}` -/

/-- Classification of commuting linear maps on `\mathfrak{D}`: a linear map `\phi` satisfies
`[\phi(x), x] = 0` for all `x \in \mathfrak{D}` if and only if `\phi(x) = \lambda x + \tau(x)`
for some `\lambda \in \mathbb{C}` and a linear map `\tau : \mathfrak{D} \to Z(\mathfrak{D})`. -/
theorem isLieCommutingMap_mhv_iff (φ : MHV →ₗ[ℂ] MHV) :
    IsLieCommutingMap ℂ MHV φ ↔
      ∃ (lam : ℂ) (τ : MHV →ₗ[ℂ] MHV),
        (∀ x : MHV, τ x ∈ LieAlgebra.center ℂ MHV) ∧ ∀ x : MHV, φ x = lam • x + τ x := by
  constructor
  · intro hφ
    rcases (isLieBiderivation_mhv_iff ((LieAlgebra.lieBracket ℂ MHV).comp φ)).mp
      hφ.isLieBiderivation with ⟨lam, hlam⟩
    refine ⟨lam, φ - lam • LinearMap.id, fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [LieModule.mem_maxTrivSubmodule]
      intro y
      rw [← lie_skew, neg_eq_zero]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_lie,
        smul_lie]
      have hx := hlam x y
      simp only [LinearMap.comp_apply, LieAlgebra.lieBracket_apply] at hx
      exact sub_eq_zero.mpr hx
    · simp
  · rintro ⟨lam, τ, hτ, hφ⟩ x
    rw [hφ x, add_lie, smul_lie, lie_self, smul_zero, zero_add, ← lie_skew, neg_eq_zero]
    exact (LieModule.mem_maxTrivSubmodule ℂ MHV MHV (τ x)).mp (hτ x) x

/-- Every commutative post-Lie algebra structure on `\mathfrak{D}` is trivial. -/
theorem isTrivialPostLie_of_isCommutativePostLie_mhv
    (mul : MHV →ₗ[ℂ] MHV →ₗ[ℂ] MHV)
    (hcomm : IsCommutativePostLieOn ℂ MHV mul) :
    mul = 0 := by
  rcases (isLieBiderivation_mhv_iff mul).mp hcomm.isLieBiderivation with ⟨lam, hlam⟩
  have hlam0 : lam = 0 := by
    have h1 := hlam (MHV.d 1) (MHV.d (-1))
    have h2 := hlam (MHV.d (-1)) (MHV.d 1)
    rw [hcomm.1 (MHV.d 1) (MHV.d (-1)), h2, ← lie_skew (MHV.d (-1)) (MHV.d 1), smul_neg] at h1
    have h4 : (2 * lam) • ⁅MHV.d 1, MHV.d (-1)⁆ = 0 := by
      rw [two_mul, add_smul]
      exact add_eq_zero_iff_eq_neg.mpr h1.symm
    rw [MHV.bracket_d_d, MHV.virasoroCocycle_def] at h4
    simp only [sub_neg_eq_add, Int.reduceAdd, Int.cast_ofNat, ↓reduceIte, Int.one_pow, sub_self,
      Int.cast_zero, zero_div, zero_smul, add_zero, smul_smul] at h4
    have hc := congrArg (fun z : MHV ↦ z.toFinsupp (.d 0)) h4
    simp only [MHV.smul_toFinsupp, MHV.zero_toFinsupp, Finsupp.smul_apply, Finsupp.zero_apply,
      smul_eq_mul, MHV.d_toFinsupp, Finsupp.single_eq_same] at hc
    linear_combination (1 / 4 : ℂ) * hc
  ext x y
  simp [hlam x y, hlam0]

end Papers.arxiv_2405_07014
