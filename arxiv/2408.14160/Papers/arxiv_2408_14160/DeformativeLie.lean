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

public import PaperLib.Algebra.Virasoro.Basic
public import Papers.arxiv_2408_14160.DeformativeCarrier

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Lie Structure, Center, and Virasoro Subalgebra for Deformative Extensions

Constructs the `LieRing` and `LieAlgebra K` structures on `DeformativeExt κ` for any
`DeformativeCocycle K lam mu Z`, proves center characterizations (`dfCentral_mem_center`,
`mem_center_modeL_modeY_eq_zero`, `mem_center_iff_of_lam_ne_zero`), non-abelianity
(`df_nonabelian`), and the canonical Lie algebra isomorphism `virSubalgebraEquiv` between the Witt
subalgebra `virSubalgebra κ cL hLL` and `LieAlgebra.Virasoro K`.

## Source correspondence

* `main.tex` (`arXiv:2408.14160v1`, Section 3, lines 754–887).

## Formalization Notes

None for the unified `LieRing`/`LieAlgebra` parameterization in this module.
-/

public section

namespace Papers.arxiv_2408_14160

section Helpers

private def halfCoeff (K : Type*) [CommRing K] [Algebra ℚ K] : K :=
  algebraMap ℚ K (2⁻¹)

private lemma two_mul_halfCoeff {K : Type*} [CommRing K] [Algebra ℚ K] :
    (2 : K) * halfCoeff K = 1 := by
  rw [halfCoeff, ← map_ofNat (algebraMap ℚ K) 2, ← map_mul, mul_inv_cancel₀ (by norm_num),
    map_one]

private def dfAlpha {K : Type*} [CommRing K] (lam mu : K) (m n : ℤ) : K :=
  (n : K) - lam * (m : K) + 2 * mu

private def dfBeta {K : Type*} [CommRing K] [Algebra ℚ K] (lam mu : K) (m n : ℤ) : K :=
  (n : K) + halfCoeff K - (lam + 1) * halfCoeff K * (m : K) + mu

private lemma dfAlpha_dfBeta_LYY {K : Type*} [CommRing K] [Algebra ℚ K]
    (lam mu : K) (k m n : ℤ) :
    ((n - m : ℤ) : K) * dfAlpha lam mu k (m + n + 1) =
      dfBeta lam mu k m * ((n - (k + m) : ℤ) : K) +
        dfBeta lam mu k n * ((k + n - m : ℤ) : K) := by
  dsimp only [dfAlpha, dfBeta]; push_cast
  have h2 : (2 : K) * halfCoeff K = 1 := two_mul_halfCoeff
  calc
    ((n : K) - m) * ((m : K) + n + 1 - lam * k + 2 * mu)
        = ((n : K) - m) * ((m : K) + n + 2 * halfCoeff K + 2 * mu -
            ((lam + 1) * (2 * halfCoeff K) - 1) * k) := by rw [h2]; ring
    _ = ((m : K) + halfCoeff K - (lam + 1) * halfCoeff K * k + mu) * ((n : K) - (k + m)) +
          ((n : K) + halfCoeff K - (lam + 1) * halfCoeff K * k + mu) * ((k : K) + n - m) := by
          ring

variable {K M : Type*} [CommRing K] [AddCommMonoid M] [Module K M]

private noncomputable def bilSum (f g : ℤ →₀ K) (h : ℤ → ℤ → M) : M :=
  f.sum fun m a ↦ g.sum fun n b ↦ (a * b) • h m n

private lemma bilSum_zero_left (g : ℤ →₀ K) (h : ℤ → ℤ → M) :
    bilSum (0 : ℤ →₀ K) g h = 0 := Finsupp.sum_zero_index

private lemma bilSum_zero_right (f : ℤ →₀ K) (h : ℤ → ℤ → M) :
    bilSum f (0 : ℤ →₀ K) h = 0 := by
  dsimp only [bilSum]; rw [Finsupp.sum]; exact Finset.sum_eq_zero fun _ _ ↦ Finsupp.sum_zero_index

private lemma bilSum_add_left (f₁ f₂ g : ℤ →₀ K) (h : ℤ → ℤ → M) :
    bilSum (f₁ + f₂) g h = bilSum f₁ g h + bilSum f₂ g h := by
  dsimp only [bilSum]
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ ?_
  rw [← Finsupp.sum_add]; exact Finsupp.sum_congr fun _ _ ↦ by rw [add_mul, add_smul]

private lemma bilSum_add_right (f g₁ g₂ : ℤ →₀ K) (h : ℤ → ℤ → M) :
    bilSum f (g₁ + g₂) h = bilSum f g₁ h + bilSum f g₂ h := by
  dsimp only [bilSum]; rw [← Finsupp.sum_add]
  exact Finsupp.sum_congr fun _ _ ↦
    Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by rw [mul_add, add_smul]

private lemma bilSum_smul_left (r : K) (f g : ℤ →₀ K) (h : ℤ → ℤ → M) :
    bilSum (r • f) g h = r • bilSum f g h := by
  dsimp only [bilSum]
  rw [Finsupp.smul_sum, Finsupp.sum_smul_index' (g := f) (fun _ ↦ by simp)]
  refine Finsupp.sum_congr fun m _ ↦ ?_; rw [Finsupp.smul_sum]
  exact Finsupp.sum_congr fun n _ ↦ by rw [smul_eq_mul, mul_assoc, smul_smul]

private lemma bilSum_smul_right (r : K) (f g : ℤ →₀ K) (h : ℤ → ℤ → M) :
    bilSum f (r • g) h = r • bilSum f g h := by
  dsimp only [bilSum]; rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun m _ ↦ ?_
  rw [Finsupp.smul_sum, Finsupp.sum_smul_index' (g := g) (fun _ ↦ by simp)]
  exact Finsupp.sum_congr fun n _ ↦ by rw [smul_eq_mul, mul_left_comm, smul_smul]

private lemma bilSum_single_single (m n : ℤ) (h : ℤ → ℤ → M) :
    bilSum (Finsupp.single m (1 : K)) (Finsupp.single n 1) h = h m n := by
  dsimp only [bilSum]
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), one_mul, one_smul]

private lemma bilSum_single_left (m : ℤ) (g : ℤ →₀ K) (h : ℤ → ℤ → M) :
    bilSum (Finsupp.single m (1 : K)) g h = g.sum fun n b ↦ b • h m n := by
  dsimp only [bilSum]; rw [Finsupp.sum_single_index (by simp)]
  exact Finsupp.sum_congr fun _ _ ↦ by rw [one_mul]

end Helpers

section LieStructure

variable {K Z : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup Z] [Module K Z]
variable {lam mu : K} {κ : DeformativeCocycle K lam mu Z}

/-- Unified Lie bracket on `DeformativeExt κ`. -/
noncomputable instance instBracketDeformativeExt :
    Bracket (DeformativeExt κ) (DeformativeExt κ) where
  bracket x y :=
    ⟨x.modeL.sum (fun m a ↦ y.modeL.sum fun n b ↦
        (a * b) • ((n - m : ℤ) : K) • Finsupp.single (m + n) 1),
     x.modeL.sum (fun m a ↦ y.modeM.sum fun n b ↦
        (a * b) • ((n : K) - lam * (m : K) + 2 * mu) • Finsupp.single (m + n) 1) -
       x.modeM.sum (fun n a ↦ y.modeL.sum fun m b ↦
        (a * b) • ((n : K) - lam * (m : K) + 2 * mu) • Finsupp.single (m + n) 1) +
       x.modeY.sum (fun m a ↦ y.modeY.sum fun n b ↦
        (a * b) • ((n - m : ℤ) : K) • Finsupp.single (m + n + 1) 1),
     x.modeL.sum (fun m a ↦ y.modeY.sum fun n b ↦
        (a * b) • ((n : K) + algebraMap ℚ K (2⁻¹) -
          (lam + 1) * algebraMap ℚ K (2⁻¹) * (m : K) + mu) • Finsupp.single (m + n) 1) -
       x.modeY.sum (fun n a ↦ y.modeL.sum fun m b ↦
        (a * b) • ((n : K) + algebraMap ℚ K (2⁻¹) -
          (lam + 1) * algebraMap ℚ K (2⁻¹) * (m : K) + mu) • Finsupp.single (m + n) 1),
     x.modeL.sum (fun m a ↦ y.modeL.sum fun n b ↦ (a * b) • κ.LL m n) +
       x.modeL.sum (fun m a ↦ y.modeM.sum fun n b ↦ (a * b) • κ.LM m n) -
       x.modeM.sum (fun n a ↦ y.modeL.sum fun m b ↦ (a * b) • κ.LM m n) +
       x.modeL.sum (fun m a ↦ y.modeY.sum fun n b ↦ (a * b) • κ.LY m n) -
       x.modeY.sum (fun n a ↦ y.modeL.sum fun m b ↦ (a * b) • κ.LY m n) +
       x.modeM.sum (fun m a ↦ y.modeY.sum fun n b ↦ (a * b) • κ.MY m n) -
       x.modeY.sum (fun n a ↦ y.modeM.sum fun m b ↦ (a * b) • κ.MY m n) +
       x.modeY.sum (fun m a ↦ y.modeY.sum fun n b ↦ (a * b) • κ.YY m n)⟩

private lemma lie_modeL_eq (x y : DeformativeExt κ) :
    (⁅x, y⁆).modeL =
      bilSum x.modeL y.modeL fun m n ↦ ((n - m : ℤ) : K) • Finsupp.single (m + n) 1 := rfl

private lemma lie_modeM_eq (x y : DeformativeExt κ) :
    (⁅x, y⁆).modeM =
      bilSum x.modeL y.modeM (fun m n ↦ dfAlpha lam mu m n • Finsupp.single (m + n) 1) -
        bilSum x.modeM y.modeL (fun n m ↦ dfAlpha lam mu m n • Finsupp.single (m + n) 1) +
        bilSum x.modeY y.modeY (fun m n ↦ ((n - m : ℤ) : K) • Finsupp.single (m + n + 1) 1) := rfl

private lemma lie_modeY_eq (x y : DeformativeExt κ) :
    (⁅x, y⁆).modeY =
      bilSum x.modeL y.modeY (fun m n ↦ dfBeta lam mu m n • Finsupp.single (m + n) 1) -
        bilSum x.modeY y.modeL (fun n m ↦ dfBeta lam mu m n • Finsupp.single (m + n) 1) := rfl

private lemma lie_central_eq (x y : DeformativeExt κ) :
    (⁅x, y⁆).central =
      bilSum x.modeL y.modeL κ.LL +
        bilSum x.modeL y.modeM κ.LM - bilSum x.modeM y.modeL (fun n m ↦ κ.LM m n) +
        bilSum x.modeL y.modeY κ.LY - bilSum x.modeY y.modeL (fun n m ↦ κ.LY m n) +
        bilSum x.modeM y.modeY κ.MY - bilSum x.modeY y.modeM (fun n m ↦ κ.MY m n) +
        bilSum x.modeY y.modeY κ.YY := rfl

private lemma bracket_add_left (x y z : DeformativeExt κ) : ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ := by
  refine DeformativeExt.ext ?_ ?_ ?_ ?_
  · simp [lie_modeL_eq, bilSum_add_left]
  · simp only [lie_modeM_eq, add_modeL, add_modeM, add_modeY, bilSum_add_left]; abel
  · simp only [lie_modeY_eq, add_modeL, add_modeY, bilSum_add_left]; abel
  · simp only [lie_central_eq, add_modeL, add_modeM, add_modeY, add_central, bilSum_add_left]; abel

private lemma bracket_add_right (x y z : DeformativeExt κ) : ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ := by
  refine DeformativeExt.ext ?_ ?_ ?_ ?_
  · simp [lie_modeL_eq, bilSum_add_right]
  · simp only [lie_modeM_eq, add_modeL, add_modeM, add_modeY, bilSum_add_right]; abel
  · simp only [lie_modeY_eq, add_modeL, add_modeY, bilSum_add_right]; abel
  · simp only [lie_central_eq, add_modeL, add_modeM, add_modeY, add_central, bilSum_add_right]; abel

private lemma bracket_smul_left (r : K) (x y : DeformativeExt κ) : ⁅r • x, y⁆ = r • ⁅x, y⁆ := by
  refine DeformativeExt.ext ?_ ?_ ?_ ?_
  · simp [lie_modeL_eq, bilSum_smul_left]
  · simp only [lie_modeM_eq, smul_modeL, smul_modeM, smul_modeY, bilSum_smul_left, smul_add,
      smul_sub]
  · simp only [lie_modeY_eq, smul_modeL, smul_modeY, bilSum_smul_left, smul_sub]
  · simp only [lie_central_eq, smul_modeL, smul_modeM, smul_modeY, smul_central,
      bilSum_smul_left, smul_add, smul_sub]

private lemma bracket_smul_right (r : K) (x y : DeformativeExt κ) : ⁅x, r • y⁆ = r • ⁅x, y⁆ := by
  refine DeformativeExt.ext ?_ ?_ ?_ ?_
  · simp [lie_modeL_eq, bilSum_smul_right]
  · simp only [lie_modeM_eq, smul_modeL, smul_modeM, smul_modeY, bilSum_smul_right, smul_add,
      smul_sub]
  · simp only [lie_modeY_eq, smul_modeL, smul_modeY, bilSum_smul_right, smul_sub]
  · simp only [lie_central_eq, smul_modeL, smul_modeM, smul_modeY, smul_central,
      bilSum_smul_right, smul_add, smul_sub]

private noncomputable def adLeft (x : DeformativeExt κ) :
    DeformativeExt κ →ₗ[K] DeformativeExt κ where
  toFun y := ⁅x, y⁆; map_add' := bracket_add_right x; map_smul' r y := bracket_smul_right r x y

private noncomputable def adRight (y : DeformativeExt κ) :
    DeformativeExt κ →ₗ[K] DeformativeExt κ where
  toFun x := ⁅x, y⁆; map_add' x₁ x₂ := bracket_add_left x₁ x₂ y
  map_smul' r x := bracket_smul_left r x y

private lemma bracket_zero_right (x : DeformativeExt κ) : ⁅x, (0 : DeformativeExt κ)⁆ = 0 :=
  (adLeft x).map_zero
private lemma bracket_neg_right (x y : DeformativeExt κ) : ⁅x, -y⁆ = -⁅x, y⁆ := by
  rw [← neg_one_smul K y, bracket_smul_right, neg_one_smul]

@[simp, grind =] theorem df_lie_central_left (z : Z) (x : DeformativeExt κ) :
    ⁅dfCentral κ z, x⁆ = 0 := by
  refine DeformativeExt.ext ?_ ?_ ?_ ?_ <;>
    simp [lie_modeL_eq, lie_modeM_eq, lie_modeY_eq, lie_central_eq, bilSum_zero_left]

@[simp, grind =] theorem df_lie_central_right (x : DeformativeExt κ) (z : Z) :
    ⁅x, dfCentral κ z⁆ = 0 := by
  refine DeformativeExt.ext ?_ ?_ ?_ ?_ <;>
    simp [lie_modeL_eq, lie_modeM_eq, lie_modeY_eq, lie_central_eq, bilSum_zero_right]

@[simp, grind =] theorem df_lie_L_L (m n : ℤ) :
    ⁅dfL κ m, dfL κ n⁆ = ((n - m : ℤ) : K) • dfL κ (m + n) + dfCentral κ (κ.LL m n) := by
  refine DeformativeExt.ext ?_ ?_ ?_ ?_ <;>
    simp [lie_modeL_eq, lie_modeM_eq, lie_modeY_eq, lie_central_eq,
      bilSum_zero_left, bilSum_zero_right, bilSum_single_single]

theorem df_lie_L_M_alg (m n : ℤ) :
    ⁅dfL κ m, dfM κ n⁆ =
      ((n : K) - lam * (m : K) + 2 * mu) • dfM κ (m + n) + dfCentral κ (κ.LM m n) := by
  refine DeformativeExt.ext ?_ ?_ ?_ ?_ <;>
    simp [lie_modeL_eq, lie_modeM_eq, lie_modeY_eq, lie_central_eq,
      bilSum_zero_left, bilSum_zero_right, bilSum_single_single, dfAlpha]

private lemma bracket_M_L (m n : ℤ) :
    ⁅dfM κ m, dfL κ n⁆ = -(dfAlpha lam mu n m • dfM κ (n + m) + dfCentral κ (κ.LM n m)) := by
  refine DeformativeExt.ext ?_ ?_ ?_ ?_ <;>
    simp [lie_modeL_eq, lie_modeM_eq, lie_modeY_eq, lie_central_eq,
      bilSum_zero_left, bilSum_zero_right, bilSum_single_single]

theorem df_lie_M_L_alg (m n : ℤ) :
    ⁅dfM κ m, dfL κ n⁆ =
      -(((m : K) - lam * (n : K) + 2 * mu) • dfM κ (n + m) + dfCentral κ (κ.LM n m)) :=
  bracket_M_L m n

theorem df_lie_L_Y_alg (m n : ℤ) :
    ⁅dfL κ m, dfY κ n⁆ =
      ((n : K) + algebraMap ℚ K (2⁻¹) - (lam + 1) * algebraMap ℚ K (2⁻¹) * (m : K) + mu) •
        dfY κ (m + n) + dfCentral κ (κ.LY m n) := by
  refine DeformativeExt.ext ?_ ?_ ?_ ?_ <;>
    simp [lie_modeL_eq, lie_modeM_eq, lie_modeY_eq, lie_central_eq,
      bilSum_zero_left, bilSum_zero_right, bilSum_single_single, dfBeta, halfCoeff]

private lemma bracket_Y_L (m n : ℤ) :
    ⁅dfY κ m, dfL κ n⁆ = -(dfBeta lam mu n m • dfY κ (n + m) + dfCentral κ (κ.LY n m)) := by
  refine DeformativeExt.ext ?_ ?_ ?_ ?_ <;>
    simp [lie_modeL_eq, lie_modeM_eq, lie_modeY_eq, lie_central_eq,
      bilSum_zero_left, bilSum_zero_right, bilSum_single_single]

theorem df_lie_Y_L_alg (m n : ℤ) :
    ⁅dfY κ m, dfL κ n⁆ =
      -(((m : K) + algebraMap ℚ K (2⁻¹) -
        (lam + 1) * algebraMap ℚ K (2⁻¹) * (n : K) + mu) •
        dfY κ (n + m) + dfCentral κ (κ.LY n m)) :=
  bracket_Y_L m n

@[simp, grind =] theorem df_lie_Y_Y (m n : ℤ) :
    ⁅dfY κ m, dfY κ n⁆ = ((n - m : ℤ) : K) • dfM κ (m + n + 1) + dfCentral κ (κ.YY m n) := by
  refine DeformativeExt.ext ?_ ?_ ?_ ?_ <;>
    simp [lie_modeL_eq, lie_modeM_eq, lie_modeY_eq, lie_central_eq,
      bilSum_zero_left, bilSum_zero_right, bilSum_single_single]

@[simp, grind =] theorem df_lie_M_Y (m n : ℤ) :
    ⁅dfM κ m, dfY κ n⁆ = dfCentral κ (κ.MY m n) := by
  refine DeformativeExt.ext ?_ ?_ ?_ ?_ <;>
    simp [lie_modeL_eq, lie_modeM_eq, lie_modeY_eq, lie_central_eq,
      bilSum_zero_left, bilSum_zero_right, bilSum_single_single]

@[simp, grind =] theorem df_lie_Y_M (m n : ℤ) :
    ⁅dfY κ m, dfM κ n⁆ = -dfCentral κ (κ.MY n m) := by
  refine DeformativeExt.ext ?_ ?_ ?_ ?_ <;>
    simp [lie_modeL_eq, lie_modeM_eq, lie_modeY_eq, lie_central_eq,
      bilSum_zero_left, bilSum_zero_right, bilSum_single_single]

@[simp, grind =] theorem df_lie_M_M (m n : ℤ) : ⁅dfM κ m, dfM κ n⁆ = 0 := by
  refine DeformativeExt.ext ?_ ?_ ?_ ?_ <;>
    simp [lie_modeL_eq, lie_modeM_eq, lie_modeY_eq, lie_central_eq,
      bilSum_zero_left, bilSum_zero_right]

private lemma bracket_skew (x y : DeformativeExt κ) : ⁅x, y⁆ = -⁅y, x⁆ := by
  suffices adRight y = -adLeft y from LinearMap.congr_fun this x
  refine linearMap_ext (fun m ↦ ?_) (fun m ↦ ?_) (fun m ↦ ?_)
    (fun z ↦ by change ⁅dfCentral κ z, y⁆ = -⁅y, dfCentral κ z⁆; simp)
  · suffices adLeft (dfL κ m) = -adRight (dfL κ m) from LinearMap.congr_fun this y
    refine linearMap_ext (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_)
      (fun z ↦ by change ⁅dfL κ m, dfCentral κ z⁆ = -⁅dfCentral κ z, dfL κ m⁆; simp)
    · change ⁅dfL κ m, dfL κ n⁆ = -⁅dfL κ n, dfL κ m⁆
      rw [df_lie_L_L, df_lie_L_L, neg_add, add_comm n m, ← neg_smul, κ.LL_skew m n,
        dfCentral_neg, neg_neg, ← Int.cast_neg, neg_sub]
    · change ⁅dfL κ m, dfM κ n⁆ = -⁅dfM κ n, dfL κ m⁆
      rw [df_lie_L_M_alg, bracket_M_L, neg_neg]; rfl
    · change ⁅dfL κ m, dfY κ n⁆ = -⁅dfY κ n, dfL κ m⁆
      rw [df_lie_L_Y_alg, bracket_Y_L, neg_neg]; rfl
  · suffices adLeft (dfM κ m) = -adRight (dfM κ m) from LinearMap.congr_fun this y
    refine linearMap_ext (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_)
      (fun z ↦ by change ⁅dfM κ m, dfCentral κ z⁆ = -⁅dfCentral κ z, dfM κ m⁆; simp)
    · change ⁅dfM κ m, dfL κ n⁆ = -⁅dfL κ n, dfM κ m⁆
      rw [bracket_M_L, df_lie_L_M_alg]; rfl
    · change ⁅dfM κ m, dfM κ n⁆ = -⁅dfM κ n, dfM κ m⁆; simp
    · change ⁅dfM κ m, dfY κ n⁆ = -⁅dfY κ n, dfM κ m⁆; simp
  · suffices adLeft (dfY κ m) = -adRight (dfY κ m) from LinearMap.congr_fun this y
    refine linearMap_ext (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_)
      (fun z ↦ by change ⁅dfY κ m, dfCentral κ z⁆ = -⁅dfCentral κ z, dfY κ m⁆; simp)
    · change ⁅dfY κ m, dfL κ n⁆ = -⁅dfL κ n, dfY κ m⁆
      rw [bracket_Y_L, df_lie_L_Y_alg]; rfl
    · change ⁅dfY κ m, dfM κ n⁆ = -⁅dfM κ n, dfY κ m⁆; simp
    · change ⁅dfY κ m, dfY κ n⁆ = -⁅dfY κ n, dfY κ m⁆
      rw [df_lie_Y_Y, df_lie_Y_Y, neg_add, add_comm n m, ← neg_smul, κ.YY_skew m n,
        dfCentral_neg, neg_neg, ← Int.cast_neg, neg_sub]

private lemma bracket_self (x : DeformativeExt κ) : ⁅x, x⁆ = 0 := by
  have h2 : (2 : K) • ⁅x, x⁆ = 0 := by
    rw [two_smul]; conv_rhs => rw [← add_neg_cancel ⁅x, x⁆]
    exact congrArg (⁅x, x⁆ + ·) (bracket_skew x x)
  calc ⁅x, x⁆ = (halfCoeff K * 2) • ⁅x, x⁆ := by rw [mul_comm, two_mul_halfCoeff, one_smul]
    _ = halfCoeff K • ((2 : K) • ⁅x, x⁆) := mul_smul _ _ _
    _ = 0 := by rw [h2, smul_zero]

private noncomputable def dfJ (x y z : DeformativeExt κ) : DeformativeExt κ :=
  ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆

private lemma dfJ_cycle (x y z : DeformativeExt κ) : dfJ x y z = dfJ y z x := by
  dsimp only [dfJ]; abel

private lemma dfJ_swap_left (x y z : DeformativeExt κ) : dfJ x y z = -dfJ y x z := by
  dsimp only [dfJ]
  rw [bracket_skew y z, bracket_neg_right, bracket_skew z x, bracket_neg_right,
    bracket_skew x y, bracket_neg_right]
  abel

private lemma dfJ_swap_right (x y z : DeformativeExt κ) : dfJ x y z = -dfJ x z y := by
  rw [dfJ_cycle, dfJ_swap_left, ← dfJ_cycle]

private lemma dfJ_perm213 {x y z : DeformativeExt κ} (h : dfJ x y z = 0) : dfJ y x z = 0 := by
  rw [← neg_eq_zero, ← dfJ_swap_left, h]
private lemma dfJ_perm132 {x y z : DeformativeExt κ} (h : dfJ x y z = 0) : dfJ x z y = 0 := by
  rw [← neg_eq_zero, ← dfJ_swap_right, h]
private lemma dfJ_perm231 {x y z : DeformativeExt κ} (h : dfJ x y z = 0) : dfJ y z x = 0 := by
  rw [← dfJ_cycle, h]
private lemma dfJ_perm312 {x y z : DeformativeExt κ} (h : dfJ x y z = 0) : dfJ z x y = 0 := by
  rw [dfJ_cycle, h]
private lemma dfJ_perm321 {x y z : DeformativeExt κ} (h : dfJ x y z = 0) : dfJ z y x = 0 := by
  rw [dfJ_cycle, ← neg_eq_zero, ← dfJ_swap_left, h]

private noncomputable def dfJ₁ (y z : DeformativeExt κ) :
    DeformativeExt κ →ₗ[K] DeformativeExt κ :=
  adRight ⁅y, z⁆ + (adLeft y).comp (adLeft z) + (adLeft z).comp (adRight y)

private noncomputable def dfJ₂ (x z : DeformativeExt κ) :
    DeformativeExt κ →ₗ[K] DeformativeExt κ :=
  (adLeft x).comp (adRight z) + adRight ⁅z, x⁆ + (adLeft z).comp (adLeft x)

private noncomputable def dfJ₃ (x y : DeformativeExt κ) :
    DeformativeExt κ →ₗ[K] DeformativeExt κ :=
  (adLeft x).comp (adLeft y) + (adLeft y).comp (adRight x) + adRight ⁅x, y⁆

private lemma dfJ_ext_left {y z : DeformativeExt κ}
    (hL : ∀ k, dfJ (dfL κ k) y z = 0) (hM : ∀ k, dfJ (dfM κ k) y z = 0)
    (hY : ∀ k, dfJ (dfY κ k) y z = 0) (x : DeformativeExt κ) : dfJ x y z = 0 :=
  LinearMap.congr_fun (linearMap_ext (f := dfJ₁ y z) (g := 0) hL hM hY fun c ↦ by
    change ⁅dfCentral κ c, ⁅y, z⁆⁆ + ⁅y, ⁅z, dfCentral κ c⁆⁆ + ⁅z, ⁅dfCentral κ c, y⁆⁆ = 0
    simp [bracket_zero_right]) x

private lemma dfJ_ext_mid {x z : DeformativeExt κ}
    (hL : ∀ m, dfJ x (dfL κ m) z = 0) (hM : ∀ m, dfJ x (dfM κ m) z = 0)
    (hY : ∀ m, dfJ x (dfY κ m) z = 0) (y : DeformativeExt κ) : dfJ x y z = 0 :=
  LinearMap.congr_fun (linearMap_ext (f := dfJ₂ x z) (g := 0) hL hM hY fun c ↦ by
    change ⁅x, ⁅dfCentral κ c, z⁆⁆ + ⁅dfCentral κ c, ⁅z, x⁆⁆ + ⁅z, ⁅x, dfCentral κ c⁆⁆ = 0
    simp [bracket_zero_right]) y

private lemma dfJ_ext_right {x y : DeformativeExt κ}
    (hL : ∀ n, dfJ x y (dfL κ n) = 0) (hM : ∀ n, dfJ x y (dfM κ n) = 0)
    (hY : ∀ n, dfJ x y (dfY κ n) = 0) (z : DeformativeExt κ) : dfJ x y z = 0 :=
  LinearMap.congr_fun (linearMap_ext (f := dfJ₃ x y) (g := 0) hL hM hY fun c ↦ by
    change ⁅x, ⁅y, dfCentral κ c⁆⁆ + ⁅y, ⁅dfCentral κ c, x⁆⁆ + ⁅dfCentral κ c, ⁅x, y⁆⁆ = 0
    simp [bracket_zero_right]) z

private lemma dfJ_LLL (k m n : ℤ) : dfJ (dfL κ k) (dfL κ m) (dfL κ n) = 0 := by
  dsimp only [dfJ]
  simp only [df_lie_L_L, bracket_add_right, bracket_smul_right, df_lie_central_right, add_zero,
    smul_add, smul_smul, ← dfCentral_smul, show k + (m + n) = k + m + n by omega,
    show m + (n + k) = k + m + n by omega, show n + (k + m) = k + m + n by omega]
  calc _ = (((n - m : ℤ) : K) * ((m + n - k : ℤ) : K) + ((k - n : ℤ) : K) * ((n + k - m : ℤ) : K) +
        ((m - k : ℤ) : K) * ((k + m - n : ℤ) : K)) • dfL κ (k + m + n) +
        dfCentral κ (((n - m : ℤ) : K) • κ.LL k (m + n) + ((k - n : ℤ) : K) • κ.LL m (n + k) +
          ((m - k : ℤ) : K) • κ.LL n (k + m)) := by
          simp only [add_smul, dfCentral_add]; abel
    _ = 0 := by
      rw [show ((n - m : ℤ) : K) * ((m + n - k : ℤ) : K) +
        ((k - n : ℤ) : K) * ((n + k - m : ℤ) : K) +
        ((m - k : ℤ) : K) * ((k + m - n : ℤ) : K) = 0 by push_cast; ring,
        κ.jacobi_LLL k m n, zero_smul, dfCentral_zero, add_zero]

private lemma dfJ_LLM (k m n : ℤ) : dfJ (dfL κ k) (dfL κ m) (dfM κ n) = 0 := by
  have hC := κ.jacobi_LLM k m n
  dsimp only [dfJ]
  simp only [df_lie_L_M_alg, bracket_M_L, df_lie_L_L, bracket_neg_right, bracket_add_right,
    bracket_smul_right, df_lie_central_right, add_zero]
  refine DeformativeExt.ext (by simp) ?_ (by simp) ?_
  · ext i
    rw [show k + (m + n) = k + m + n by omega, show m + (k + n) = k + m + n by omega]
    simp only [add_modeM, neg_modeM, smul_modeM, dfM_modeM, dfCentral_modeM, add_zero,
      Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul, zero_modeM,
      Finsupp.zero_apply]
    dsimp only [dfAlpha]; push_cast; ring
  · simp only [add_central, neg_central, smul_central, dfM_central, dfCentral_central,
      smul_zero, zero_add, zero_central]
    dsimp only [dfAlpha]; rw [hC, smul_neg, add_assoc]; simp

private lemma dfJ_LLY (k m n : ℤ) : dfJ (dfL κ k) (dfL κ m) (dfY κ n) = 0 := by
  have hC := κ.jacobi_LLY k m n
  dsimp only [dfJ]
  simp only [df_lie_L_Y_alg, bracket_Y_L, df_lie_L_L, bracket_neg_right, bracket_add_right,
    bracket_smul_right, df_lie_central_right, add_zero]
  refine DeformativeExt.ext (by simp) (by simp) ?_ ?_
  · ext i
    rw [show k + (m + n) = k + m + n by omega, show m + (k + n) = k + m + n by omega]
    simp only [add_modeY, neg_modeY, smul_modeY, dfY_modeY, dfCentral_modeY, add_zero,
      Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul, zero_modeY,
      Finsupp.zero_apply]
    dsimp only [dfBeta, halfCoeff]; push_cast; ring
  · simp only [add_central, neg_central, smul_central, dfY_central, dfCentral_central,
      smul_zero, zero_add, zero_central]
    dsimp only [dfBeta, halfCoeff]; rw [hC, smul_neg, add_assoc]; simp

private lemma dfJ_LMY (k m n : ℤ) : dfJ (dfL κ k) (dfM κ m) (dfY κ n) = 0 := by
  dsimp only [dfJ]
  rw [df_lie_M_Y, df_lie_central_right, zero_add, bracket_Y_L, df_lie_L_M_alg, bracket_neg_right,
    bracket_add_right, df_lie_central_right, add_zero, bracket_smul_right, df_lie_M_Y,
    bracket_add_right, df_lie_central_right, add_zero, bracket_smul_right, df_lie_Y_M]
  simp only [smul_neg, ← dfCentral_smul, ← dfCentral_neg, ← dfCentral_add, ← neg_add]
  have hC := κ.jacobi_LMY k m n
  dsimp only [dfBeta, halfCoeff] at hC ⊢
  rw [add_comm _ (((m : K) - lam * k + 2 * mu) • κ.MY (k + m) n), hC, neg_zero, dfCentral_zero]

private lemma dfJ_LYY (k m n : ℤ) : dfJ (dfL κ k) (dfY κ m) (dfY κ n) = 0 := by
  dsimp only [dfJ]
  rw [df_lie_Y_Y, bracket_add_right, df_lie_central_right, add_zero, bracket_smul_right,
    df_lie_L_M_alg, bracket_Y_L, df_lie_L_Y_alg, bracket_neg_right, bracket_add_right,
    df_lie_central_right, add_zero, bracket_add_right, df_lie_central_right, add_zero,
    bracket_smul_right, bracket_smul_right, df_lie_Y_Y, df_lie_Y_Y, smul_add, smul_add, smul_add,
    smul_smul, smul_smul, smul_smul, ← dfCentral_smul, ← dfCentral_smul, ← dfCentral_smul,
    show k + (m + n + 1) = k + m + n + 1 by omega, show m + (k + n) + 1 = k + m + n + 1 by omega,
    show n + (k + m) + 1 = k + m + n + 1 by omega]
  have hAB := dfAlpha_dfBeta_LYY lam mu k m n
  have hC := κ.jacobi_LYY k m n
  dsimp only [dfAlpha, dfBeta, halfCoeff] at hAB ⊢
  have hC' : ((n - m : ℤ) : K) • κ.LM k (m + n + 1) + -(dfBeta lam mu k n • κ.YY m (k + n)) +
      dfBeta lam mu k m • κ.YY n (k + m) = 0 := by
    rw [κ.YY_skew (k + m) n, smul_neg]
    dsimp only [dfBeta, halfCoeff] at hC ⊢; rw [hC]; abel
  calc _ = (dfBeta lam mu k m * ((n - (k + m) : ℤ) : K) +
        dfBeta lam mu k n * ((k + n - m : ℤ) : K) -
        dfBeta lam mu k n * ((k + n - m : ℤ) : K) +
        dfBeta lam mu k m * ((k + m - n : ℤ) : K)) • dfM κ (k + m + n + 1) +
        dfCentral κ (((n - m : ℤ) : K) • κ.LM k (m + n + 1) +
          -(dfBeta lam mu k n • κ.YY m (k + n)) + dfBeta lam mu k m • κ.YY n (k + m)) := by
          dsimp only [dfBeta, halfCoeff] at hAB ⊢
          rw [hAB]; simp only [sub_smul, add_smul, dfCentral_add, dfCentral_neg]; abel
    _ = 0 := by
      rw [show dfBeta lam mu k m * ((n - (k + m) : ℤ) : K) +
        dfBeta lam mu k n * ((k + n - m : ℤ) : K) -
        dfBeta lam mu k n * ((k + n - m : ℤ) : K) +
        dfBeta lam mu k m * ((k + m - n : ℤ) : K) = 0 by push_cast; ring,
        hC', zero_smul, dfCentral_zero, add_zero]

private lemma dfJ_LMM (k m n : ℤ) : dfJ (dfL κ k) (dfM κ m) (dfM κ n) = 0 := by
  simp [dfJ, bracket_M_L, df_lie_L_M_alg, bracket_zero_right, bracket_neg_right,
    bracket_add_right, bracket_smul_right]

private lemma dfJ_MMM (k m n : ℤ) : dfJ (dfM κ k) (dfM κ m) (dfM κ n) = 0 := by
  simp [dfJ, bracket_zero_right]

private lemma dfJ_MMY (k m n : ℤ) : dfJ (dfM κ k) (dfM κ m) (dfY κ n) = 0 := by
  simp [dfJ, bracket_neg_right, bracket_zero_right]

private lemma dfJ_MYY (k m n : ℤ) : dfJ (dfM κ k) (dfY κ m) (dfY κ n) = 0 := by
  simp [dfJ, bracket_add_right, bracket_smul_right, bracket_neg_right]

private lemma dfJ_YYY (k m n : ℤ) : dfJ (dfY κ k) (dfY κ m) (dfY κ n) = 0 := by
  simp only [dfJ, df_lie_Y_Y, bracket_add_right, bracket_smul_right, df_lie_central_right, add_zero,
    df_lie_Y_M, smul_neg, ← dfCentral_smul, ← dfCentral_neg, ← dfCentral_add, ← neg_add,
    κ.jacobi_YYY k m n, neg_zero, dfCentral_zero]

private lemma bracket_leibniz (x y z : DeformativeExt κ) :
    ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆ := by
  have hJ : dfJ x y z = 0 := by
    refine dfJ_ext_left
      (fun k ↦ dfJ_ext_mid
        (fun m ↦ dfJ_ext_right (dfJ_LLL k m) (dfJ_LLM k m) (dfJ_LLY k m) z)
        (fun m ↦ dfJ_ext_right (fun n ↦ dfJ_perm132 (dfJ_LLM k n m)) (dfJ_LMM k m)
          (dfJ_LMY k m) z)
        (fun m ↦ dfJ_ext_right (fun n ↦ dfJ_perm132 (dfJ_LLY k n m))
          (fun n ↦ dfJ_perm132 (dfJ_LMY k n m)) (dfJ_LYY k m) z) y)
      (fun k ↦ dfJ_ext_mid
        (fun m ↦ dfJ_ext_right (fun n ↦ dfJ_perm312 (dfJ_LLM m n k))
          (fun n ↦ dfJ_perm213 (dfJ_LMM m k n)) (fun n ↦ dfJ_perm213 (dfJ_LMY m k n)) z)
        (fun m ↦ dfJ_ext_right (fun n ↦ dfJ_perm231 (dfJ_LMM n k m)) (dfJ_MMM k m)
          (dfJ_MMY k m) z)
        (fun m ↦ dfJ_ext_right (fun n ↦ dfJ_perm231 (dfJ_LMY n k m))
          (fun n ↦ dfJ_perm132 (dfJ_MMY k n m)) (dfJ_MYY k m) z) y)
      (fun k ↦ dfJ_ext_mid
        (fun m ↦ dfJ_ext_right (fun n ↦ dfJ_perm312 (dfJ_LLY m n k))
          (fun n ↦ dfJ_perm312 (dfJ_LMY m n k)) (fun n ↦ dfJ_perm213 (dfJ_LYY m k n)) z)
        (fun m ↦ dfJ_ext_right (fun n ↦ dfJ_perm321 (dfJ_LMY n m k))
          (fun n ↦ dfJ_perm312 (dfJ_MMY m n k)) (fun n ↦ dfJ_perm213 (dfJ_MYY m k n)) z)
        (fun m ↦ dfJ_ext_right (fun n ↦ dfJ_perm231 (dfJ_LYY n k m))
          (fun n ↦ dfJ_perm231 (dfJ_MYY n k m)) (dfJ_YYY k m) z) y) x
  have h0 : ⁅x, ⁅y, z⁆⁆ - (⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆) = 0 := by
    calc ⁅x, ⁅y, z⁆⁆ - (⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆)
        = ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ := by
          rw [bracket_skew ⁅x, y⁆ z, bracket_skew x z, bracket_neg_right, sub_add_eq_sub_sub,
            sub_neg_eq_add, sub_neg_eq_add, add_assoc, add_comm ⁅z, ⁅x, y⁆⁆ ⁅y, ⁅z, x⁆⁆,
            ← add_assoc]
      _ = dfJ x y z := by dsimp [dfJ]
      _ = 0 := hJ
  exact sub_eq_zero.mp h0

/-- `LieRing` structure on `DeformativeExt κ` over any `ℚ`-algebra `K`. -/
noncomputable instance instLieRingDeformativeExt : LieRing (DeformativeExt κ) where
  add_lie x y z := by exact bracket_add_left x y z
  lie_add x y z := by exact bracket_add_right x y z
  lie_self x := by exact bracket_self x
  leibniz_lie x y z := by exact bracket_leibniz x y z

/-- `LieAlgebra K` structure on `DeformativeExt κ` over any `ℚ`-algebra `K`. -/
noncomputable instance instLieAlgebraDeformativeExt : LieAlgebra K (DeformativeExt κ) where
  lie_smul r x y := by exact bracket_smul_right r x y

/-- Every central element `dfCentral κ z` belongs to the center of `DeformativeExt κ`. -/
theorem dfCentral_mem_center (z : Z) :
    dfCentral κ z ∈ LieAlgebra.center K (DeformativeExt κ) := by
  rw [LieModule.mem_maxTrivSubmodule]; intro y; exact df_lie_central_right y z

/-- Every `DeformativeExt κ` over a nontrivial `ℚ`-algebra `K` is non-abelian. -/
theorem df_nonabelian [Nontrivial K] (κ : DeformativeCocycle K lam mu Z) :
    ∃ x y : DeformativeExt κ, ⁅x, y⁆ ≠ 0 := by
  refine ⟨dfL κ (-1), dfL κ 1, fun h ↦ ?_⟩
  have hm := congrArg (fun u : DeformativeExt κ ↦ u.modeL 0) h
  rw [df_lie_L_L] at hm
  simp only [add_modeL, smul_modeL, dfL_modeL, dfCentral_modeL, add_zero, Finsupp.smul_apply,
    Int.reduceNeg, neg_add_cancel, Finsupp.single_eq_same, smul_eq_mul, mul_one,
    zero_modeL, Finsupp.zero_apply, Int.cast_sub, Int.cast_one, Int.cast_neg] at hm
  have h1 : (1 : K) = 0 := by
    calc (1 : K) = halfCoeff K * (1 - (-1)) := by rw [sub_neg_eq_add, one_add_one_eq_two,
            mul_comm, two_mul_halfCoeff]
      _ = 0 := by rw [hm, mul_zero]
  exact one_ne_zero h1

end LieStructure

section FieldLieLemmas

variable {K Z : Type*} [Field K] [CharZero K] [AddCommGroup Z] [Module K Z]
variable {lam mu : K} {κ : DeformativeCocycle K lam mu Z}

@[simp, grind =] theorem df_lie_L_M (m n : ℤ) :
    ⁅dfL κ m, dfM κ n⁆ =
      ((n : K) - lam * (m : K) + 2 * mu) • dfM κ (m + n) + dfCentral κ (κ.LM m n) :=
  df_lie_L_M_alg m n

@[simp, grind =] theorem df_lie_L_Y (m n : ℤ) :
    ⁅dfL κ m, dfY κ n⁆ =
      ((n : K) + (2 : K)⁻¹ - (lam + 1) * (2 : K)⁻¹ * (m : K) + mu) •
        dfY κ (m + n) + dfCentral κ (κ.LY m n) := by
  rw [df_lie_L_Y_alg, map_inv₀, map_ofNat]

@[simp, grind =] theorem df_lie_M_L (m n : ℤ) :
    ⁅dfM κ m, dfL κ n⁆ =
      -(((m : K) - lam * (n : K) + 2 * mu) • dfM κ (n + m) + dfCentral κ (κ.LM n m)) :=
  bracket_M_L m n

@[simp, grind =] theorem df_lie_Y_L (m n : ℤ) :
    ⁅dfY κ m, dfL κ n⁆ =
      -(((m : K) + (2 : K)⁻¹ - (lam + 1) * (2 : K)⁻¹ * (n : K) + mu) •
        dfY κ (n + m) + dfCentral κ (κ.LY n m)) := by
  rw [bracket_Y_L, dfBeta, halfCoeff, map_inv₀, map_ofNat]

private lemma modeL_lie_L_zero (x : DeformativeExt κ) (n : ℤ) :
    (⁅dfL κ 0, x⁆).modeL n = (n : K) * x.modeL n := by
  rw [lie_modeL_eq, dfL_modeL, bilSum_single_left, Finsupp.sum_apply, Finsupp.sum_eq_single n]
  · simp [mul_comm]
  · intro b _ hbn
    rw [Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_eq_of_ne (by omega), smul_zero,
      smul_zero]
  · intro _; simp

private lemma modeM_lie_Y_succ (x : DeformativeExt κ) (n : ℤ) (hxL : x.modeL = 0) :
    (⁅dfY κ (n + 1), x⁆).modeM (2 * n + 2) = -x.modeY n := by
  rw [lie_modeM_eq, hxL, dfY_modeL, dfY_modeM, bilSum_zero_left, bilSum_zero_right, sub_zero,
    zero_add, dfY_modeY, bilSum_single_left, Finsupp.sum_apply, Finsupp.sum_eq_single n]
  · simp only [Finsupp.smul_apply, smul_eq_mul, show n + 1 + n + 1 = 2 * n + 2 by omega,
      Finsupp.single_eq_same]; push_cast; ring
  · intro b _ hbn
    rw [Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_eq_of_ne (by omega), smul_zero,
      smul_zero]
  · intro _; simp

private lemma modeM_lie_L (x : DeformativeExt κ) (m n : ℤ) (hxY : x.modeY = 0) :
    (⁅dfL κ m, x⁆).modeM (m + n) = dfAlpha lam mu m n * x.modeM n := by
  rw [lie_modeM_eq, hxY, dfL_modeM, bilSum_zero_left, bilSum_zero_right, sub_zero, add_zero,
    dfL_modeL, bilSum_single_left, Finsupp.sum_apply, Finsupp.sum_eq_single n]
  · simp [mul_comm]
  · intro b _ hbn
    rw [Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_eq_of_ne (by omega), smul_zero,
      smul_zero]
  · intro _; simp

/-- Any central element of `DeformativeExt κ` has vanishing `modeL` and `modeY` components. -/
theorem mem_center_modeL_modeY_eq_zero {x : DeformativeExt κ}
    (hx : x ∈ LieAlgebra.center K (DeformativeExt κ)) :
    x.modeL = 0 ∧ x.modeY = 0 := by
  rw [LieModule.mem_maxTrivSubmodule] at hx
  have hxL : x.modeL = 0 := by
    refine Finsupp.ext fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn
      have hm := congrArg (fun u : DeformativeExt κ ↦ u.modeL 1) (hx (dfL κ 1))
      rw [lie_modeL_eq, dfL_modeL, bilSum_single_left, Finsupp.sum_apply, Finsupp.sum_eq_single 0]
        at hm
      · simpa using hm
      · intro b _ hb0
        rw [Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_eq_of_ne (by omega), smul_zero,
          smul_zero]
      · intro _; simp
    · have h0 := congrArg (fun u : DeformativeExt κ ↦ u.modeL n) (hx (dfL κ 0))
      rw [modeL_lie_L_zero, zero_modeL, Finsupp.zero_apply] at h0
      exact (mul_eq_zero.mp h0).resolve_left (Int.cast_ne_zero.mpr hn)
  have hxY : x.modeY = 0 := by
    refine Finsupp.ext fun n ↦ ?_
    have h0 := congrArg (fun u : DeformativeExt κ ↦ u.modeM (2 * n + 2)) (hx (dfY κ (n + 1)))
    rw [modeM_lie_Y_succ x n hxL, zero_modeM, Finsupp.zero_apply, neg_eq_zero] at h0
    exact h0
  exact ⟨hxL, hxY⟩

/-- Characterization of the center of `DeformativeExt κ` whenever `lam ≠ 0`. -/
theorem mem_center_iff_of_lam_ne_zero (hlam : lam ≠ 0) {x : DeformativeExt κ} :
    x ∈ LieAlgebra.center K (DeformativeExt κ) ↔
      x.modeL = 0 ∧ x.modeM = 0 ∧ x.modeY = 0 := by
  refine ⟨fun hx ↦ ?_, fun ⟨hL, hM, hY⟩ ↦ ?_⟩
  · obtain ⟨hxL, hxY⟩ := mem_center_modeL_modeY_eq_zero hx
    rw [LieModule.mem_maxTrivSubmodule] at hx
    refine ⟨hxL, Finsupp.ext fun n ↦ ?_, hxY⟩
    have h0 := congrArg (fun u : DeformativeExt κ ↦ u.modeM (0 + n)) (hx (dfL κ 0))
    have h1 := congrArg (fun u : DeformativeExt κ ↦ u.modeM (1 + n)) (hx (dfL κ 1))
    rw [modeM_lie_L x 0 n hxY, zero_modeM, Finsupp.zero_apply] at h0
    rw [modeM_lie_L x 1 n hxY, zero_modeM, Finsupp.zero_apply] at h1
    have hdiff : (dfAlpha lam mu 0 n - dfAlpha lam mu 1 n) * x.modeM n = 0 := by
      rw [sub_mul, h0, h1, sub_zero]
    have hne : dfAlpha lam mu 0 n - dfAlpha lam mu 1 n ≠ 0 := by
      dsimp only [dfAlpha]; push_cast; ring_nf; exact hlam
    exact (mul_eq_zero.mp hdiff).resolve_left hne
  · rw [show x = dfCentral κ x.central from
      DeformativeExt.ext (by simp [hL]) (by simp [hM]) (by simp [hY]) (by simp)]
    exact dfCentral_mem_center x.central

end FieldLieLemmas

section VirasoroSubalgebra

variable {K Z : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup Z] [Module K Z]
variable {lam mu : K}

/-- The Virasoro Lie subalgebra of `DeformativeExt κ` spanned by `{L_n | n ∈ ℤ}` and `cL : Z`. -/
def virSubalgebra (κ : DeformativeCocycle K lam mu Z) (cL : Z)
    (hLL : ∀ m n : ℤ,
      κ.LL m n =
        if m + n = 0 then algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) • cL else 0) :
    LieSubalgebra K (DeformativeExt κ) where
  carrier := {x | x.modeM = 0 ∧ x.modeY = 0 ∧ x.central ∈ Submodule.span K {cL}}
  zero_mem' := ⟨rfl, rfl, Submodule.zero_mem _⟩
  add_mem' hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2.1, hy.2.1],
    Submodule.add_mem _ hx.2.2 hy.2.2⟩
  smul_mem' r _ hx := ⟨by simp [hx.1], by simp [hx.2.1], Submodule.smul_mem _ r hx.2.2⟩
  lie_mem' {x y} hx hy := by
    refine ⟨?_, ?_, ?_⟩
    · simp [lie_modeM_eq, hx.1, hy.1, hx.2.1, hy.2.1, bilSum_zero_left, bilSum_zero_right]
    · simp [lie_modeY_eq, hx.2.1, hy.2.1, bilSum_zero_left, bilSum_zero_right]
    · rw [lie_central_eq, hx.1, hy.1, hx.2.1, hy.2.1]
      simp only [bilSum_zero_left, bilSum_zero_right, add_zero, sub_zero]
      dsimp only [bilSum]; rw [Finsupp.sum]
      refine Submodule.sum_mem _ fun m _ ↦ ?_
      rw [Finsupp.sum]
      refine Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ ?_
      rw [hLL m n]; split_ifs
      · exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · exact Submodule.zero_mem _

/-- Membership characterization for `virSubalgebra κ cL hLL`. -/
theorem mem_virSubalgebra_iff (κ : DeformativeCocycle K lam mu Z) (cL : Z)
    (hLL : ∀ m n : ℤ,
      κ.LL m n =
        if m + n = 0 then algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) • cL else 0)
    (x : DeformativeExt κ) :
    x ∈ virSubalgebra κ cL hLL ↔
      x.modeM = 0 ∧ x.modeY = 0 ∧ x.central ∈ Submodule.span K {cL} :=
  Iff.rfl

private noncomputable def virToSubHom (κ : DeformativeCocycle K lam mu Z) (cL : Z)
    (hLL : ∀ m n : ℤ,
      κ.LL m n =
        if m + n = 0 then algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) • cL else 0) :
    LieAlgebra.Virasoro K →ₗ⁅K⁆ virSubalgebra κ cL hLL where
  toFun v := ⟨⟨v.mode, 0, 0, v.central • cL⟩,
    (mem_virSubalgebra_iff κ cL hLL _).mpr
      ⟨rfl, rfl, Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩⟩
  map_add' _ _ := Subtype.ext <| DeformativeExt.ext rfl (by simp) (by simp) (add_smul _ _ _)
  map_smul' r v := Subtype.ext <| DeformativeExt.ext rfl (by simp) (by simp) (mul_smul _ _ _)
  map_lie' {u v} := by
    refine Subtype.ext <| DeformativeExt.ext ?_ ?_ ?_ ?_
    · change ⁅u, v⁆.mode =
        (⁅(⟨u.mode, 0, 0, u.central • cL⟩ : DeformativeExt κ),
          (⟨v.mode, 0, 0, v.central • cL⟩ : DeformativeExt κ)⁆).modeL
      rw [lie_modeL_eq, LieAlgebra.Virasoro.lie_mode]; dsimp only [bilSum]
      refine Finsupp.sum_congr fun m _ ↦ Finsupp.sum_congr fun n _ ↦ ?_
      rw [smul_smul, mul_comm (u.mode m * v.mode n), zsmul_eq_mul]
    · change (0 : ℤ →₀ K) =
        (⁅(⟨u.mode, 0, 0, u.central • cL⟩ : DeformativeExt κ),
          (⟨v.mode, 0, 0, v.central • cL⟩ : DeformativeExt κ)⁆).modeM
      simp [lie_modeM_eq, bilSum_zero_left, bilSum_zero_right]
    · change (0 : ℤ →₀ K) =
        (⁅(⟨u.mode, 0, 0, u.central • cL⟩ : DeformativeExt κ),
          (⟨v.mode, 0, 0, v.central • cL⟩ : DeformativeExt κ)⁆).modeY
      simp [lie_modeY_eq, bilSum_zero_left, bilSum_zero_right]
    · change ⁅u, v⁆.central • cL =
        (⁅(⟨u.mode, 0, 0, u.central • cL⟩ : DeformativeExt κ),
          (⟨v.mode, 0, 0, v.central • cL⟩ : DeformativeExt κ)⁆).central
      rw [lie_central_eq, LieAlgebra.Virasoro.lie_central]
      simp only [bilSum_zero_left, bilSum_zero_right, add_zero, sub_zero]
      dsimp only [bilSum]; rw [Finsupp.sum, Finsupp.sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finsupp.sum_eq_single (-m)]
      · simp only [hLL m (-m), add_neg_cancel, ↓reduceIte, smul_smul, mul_assoc]
      · intro n _ hnm; rw [hLL m n, ite_eq_right_iff.mpr (by omega), smul_zero]
      · intro _; simp

/-- Canonical Lie algebra isomorphism between `virSubalgebra κ cL hLL` and
`LieAlgebra.Virasoro K`, sending `dfL κ n ↦ Virasoro.d K n` and `dfCentral κ cL ↦ Virasoro.c K`. -/
noncomputable def virSubalgebraEquiv (κ : DeformativeCocycle K lam mu Z) (cL : Z)
    (hcL : ∀ r : K, r • cL = 0 → r = 0)
    (hLL : ∀ m n : ℤ,
      κ.LL m n =
        if m + n = 0 then algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) • cL else 0) :
    virSubalgebra κ cL hLL ≃ₗ⁅K⁆ LieAlgebra.Virasoro K :=
  (LieEquiv.ofBijective (virToSubHom κ cL hLL) ⟨fun u v huv ↦ by
    have h := congrArg Subtype.val huv
    dsimp only [virToSubHom, LieHom.coe_mk] at h
    refine LieAlgebra.Virasoro.ext (congrArg DeformativeExt.modeL h) ?_
    have hc := congrArg DeformativeExt.central h
    dsimp only at hc
    exact sub_eq_zero.mp <| hcL (u.central - v.central) (by rw [sub_smul, hc, sub_self]),
    fun ⟨x, hx⟩ ↦ by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp ((mem_virSubalgebra_iff κ cL hLL x).mp hx).2.2
    refine ⟨⟨x.modeL, r⟩, Subtype.ext ?_⟩
    dsimp only [virToSubHom, LieHom.coe_mk]
    exact DeformativeExt.ext rfl hx.1.symm hx.2.1.symm hr⟩).symm

@[simp, grind =] theorem virSubalgebraEquiv_dfL (κ : DeformativeCocycle K lam mu Z) (cL : Z)
    (hcL : ∀ r : K, r • cL = 0 → r = 0)
    (hLL : ∀ m n : ℤ,
      κ.LL m n =
        if m + n = 0 then algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) • cL else 0)
    (n : ℤ) :
    virSubalgebraEquiv κ cL hcL hLL
        ⟨dfL κ n, (mem_virSubalgebra_iff κ cL hLL _).mpr
          ⟨dfL_modeM κ n, dfL_modeY κ n, by rw [dfL_central]; exact Submodule.zero_mem _⟩⟩ =
      LieAlgebra.Virasoro.d K n := by
  apply (virSubalgebraEquiv κ cL hcL hLL).symm.injective
  change (virSubalgebraEquiv κ cL hcL hLL).symm ((virSubalgebraEquiv κ cL hcL hLL) _) =
    (virSubalgebraEquiv κ cL hcL hLL).symm (LieAlgebra.Virasoro.d K n)
  rw [LieEquiv.symm_apply_apply]
  refine Subtype.ext <| DeformativeExt.ext ?_ ?_ ?_ ?_
  · change (dfL κ n).modeL = (LieAlgebra.Virasoro.d K n).mode; simp
  · change (dfL κ n).modeM = 0; simp
  · change (dfL κ n).modeY = 0; simp
  · change (dfL κ n).central = (LieAlgebra.Virasoro.d K n).central • cL; simp

@[simp, grind =] theorem virSubalgebraEquiv_cL (κ : DeformativeCocycle K lam mu Z) (cL : Z)
    (hcL : ∀ r : K, r • cL = 0 → r = 0)
    (hLL : ∀ m n : ℤ,
      κ.LL m n =
        if m + n = 0 then algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) • cL else 0) :
    virSubalgebraEquiv κ cL hcL hLL
        ⟨dfCentral κ cL, (mem_virSubalgebra_iff κ cL hLL _).mpr
          ⟨dfCentral_modeM κ cL, dfCentral_modeY κ cL,
            by rw [dfCentral_central]; exact Submodule.subset_span rfl⟩⟩ =
      LieAlgebra.Virasoro.c K := by
  apply (virSubalgebraEquiv κ cL hcL hLL).symm.injective
  change (virSubalgebraEquiv κ cL hcL hLL).symm ((virSubalgebraEquiv κ cL hcL hLL) _) =
    (virSubalgebraEquiv κ cL hcL hLL).symm (LieAlgebra.Virasoro.c K)
  rw [LieEquiv.symm_apply_apply]
  refine Subtype.ext <| DeformativeExt.ext ?_ ?_ ?_ ?_
  · change (dfCentral κ cL).modeL = (LieAlgebra.Virasoro.c K).mode; simp
  · change (dfCentral κ cL).modeM = 0; simp
  · change (dfCentral κ cL).modeY = 0; simp
  · change (dfCentral κ cL).central = (LieAlgebra.Virasoro.c K).central • cL; simp

end VirasoroSubalgebra

end Papers.arxiv_2408_14160
