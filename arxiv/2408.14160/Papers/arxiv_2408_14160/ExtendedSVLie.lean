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

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The Extended Schrödinger-Virasoro Lie Algebra $\hat{\mathfrak{so}}$: Carrier and Lie Structure

Constructs the extended Schrödinger-Virasoro Lie algebra `ExtendedSV K` ($\hat{\mathfrak{so}}$),
the universal 3-dimensional central extension of $\widetilde{\mathfrak{so}}$, over any commutative
`ℚ`-algebra `K`:

1. **Carrier and linear structure (`main.tex:517-527`)**: four `ℤ →₀ K` mode components
   `modeL`, `modeM`, `modeN`, `modeY` and three central components `centralL`, `centralLN`,
   `centralN`, with basis generators `esvL`, `esvM`, `esvN`, `esvY`, `esvCL`, `esvCLN`, `esvCN`,
   decomposition `eq_sum_generators`, and `linearMap_ext`.
2. **Lie structure (`main.tex:520-524`)**: `Bracket`, `LieRing`, and `LieAlgebra K` instances,
   generator bracket lemmas, nonabelianity, and center characterizations.

## Source correspondence

* `main.tex` (`arXiv:2408.14160v1`, Section 2, lines 517–527).

## Formalization Notes

None for the carrier and Lie algebra structure in this module.
-/

public section

namespace Papers.arxiv_2408_14160

section Helpers

variable {K : Type*} [CommRing K]

private noncomputable def esvBilFinsupp (f g : ℤ →₀ K)
    (idx : ℤ → ℤ → ℤ) (coeff : ℤ → ℤ → K) : ℤ →₀ K :=
  f.sum fun m a ↦ g.sum fun n b ↦ Finsupp.single (idx m n) (coeff m n * a * b)

private lemma esvBilFinsupp_zero_left (g : ℤ →₀ K) (idx : ℤ → ℤ → ℤ) (coeff : ℤ → ℤ → K) :
    esvBilFinsupp 0 g idx coeff = 0 := by simp [esvBilFinsupp]

private lemma esvBilFinsupp_zero_right (f : ℤ →₀ K) (idx : ℤ → ℤ → ℤ) (coeff : ℤ → ℤ → K) :
    esvBilFinsupp f 0 idx coeff = 0 := by simp [esvBilFinsupp]

private lemma esvBilFinsupp_add_left (f₁ f₂ g : ℤ →₀ K) (idx : ℤ → ℤ → ℤ)
    (coeff : ℤ → ℤ → K) : esvBilFinsupp (f₁ + f₂) g idx coeff =
      esvBilFinsupp f₁ g idx coeff + esvBilFinsupp f₂ g idx coeff := by
  rw [esvBilFinsupp, esvBilFinsupp, esvBilFinsupp]
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) fun m a₁ a₂ ↦ ?_
  rw [← Finsupp.sum_add]
  exact Finsupp.sum_congr fun n _ ↦ by rw [← Finsupp.single_add]; congr 1; ring

private lemma esvBilFinsupp_add_right (f g₁ g₂ : ℤ →₀ K) (idx : ℤ → ℤ → ℤ)
    (coeff : ℤ → ℤ → K) : esvBilFinsupp f (g₁ + g₂) idx coeff =
      esvBilFinsupp f g₁ idx coeff + esvBilFinsupp f g₂ idx coeff := by
  rw [esvBilFinsupp, esvBilFinsupp, esvBilFinsupp, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun m _ ↦ Finsupp.sum_add_index' (fun _ ↦ by simp) fun n b₁ b₂ ↦ ?_
  rw [← Finsupp.single_add]; congr 1; ring

private lemma esvBilFinsupp_smul_left (r : K) (f g : ℤ →₀ K) (idx : ℤ → ℤ → ℤ)
    (coeff : ℤ → ℤ → K) :
    esvBilFinsupp (r • f) g idx coeff = r • esvBilFinsupp f g idx coeff := by
  rw [esvBilFinsupp, esvBilFinsupp, Finsupp.sum_smul_index' (g := f) (fun _ ↦ by simp),
    Finsupp.smul_sum]
  refine Finsupp.sum_congr fun m _ ↦ ?_; rw [Finsupp.smul_sum]
  exact Finsupp.sum_congr fun n _ ↦ by
    rw [Finsupp.smul_single, smul_eq_mul, smul_eq_mul]; congr 1; ring

private lemma esvBilFinsupp_smul_right (r : K) (f g : ℤ →₀ K) (idx : ℤ → ℤ → ℤ)
    (coeff : ℤ → ℤ → K) :
    esvBilFinsupp f (r • g) idx coeff = r • esvBilFinsupp f g idx coeff := by
  rw [esvBilFinsupp, esvBilFinsupp, Finsupp.smul_sum]
  refine Finsupp.sum_congr fun m _ ↦ ?_
  rw [Finsupp.smul_sum, Finsupp.sum_smul_index' (g := g) (fun _ ↦ by simp)]
  exact Finsupp.sum_congr fun n _ ↦ by
    rw [Finsupp.smul_single, smul_eq_mul, smul_eq_mul]; congr 1; ring

private lemma esvBilFinsupp_single (m n : ℤ) (idx : ℤ → ℤ → ℤ) (coeff : ℤ → ℤ → K) :
    esvBilFinsupp (Finsupp.single m (1 : K)) (Finsupp.single n 1) idx coeff =
      Finsupp.single (idx m n) (coeff m n) := by
  rw [esvBilFinsupp, Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp), mul_one, mul_one]

private noncomputable def esvCentralSum (f g : ℤ →₀ K) (coeff : ℤ → ℤ → K) : K :=
  f.sum fun m a ↦ g.sum fun n b ↦ coeff m n * a * b

private lemma esvCentralSum_zero_left (g : ℤ →₀ K) (coeff : ℤ → ℤ → K) :
    esvCentralSum (0 : ℤ →₀ K) g coeff = 0 := by simp [esvCentralSum]

private lemma esvCentralSum_zero_right (f : ℤ →₀ K) (coeff : ℤ → ℤ → K) :
    esvCentralSum f (0 : ℤ →₀ K) coeff = 0 := by simp [esvCentralSum]

private lemma esvCentralSum_add_left (f₁ f₂ g : ℤ →₀ K) (coeff : ℤ → ℤ → K) :
    esvCentralSum (f₁ + f₂) g coeff =
      esvCentralSum f₁ g coeff + esvCentralSum f₂ g coeff := by
  rw [esvCentralSum, esvCentralSum, esvCentralSum]
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) fun m a₁ a₂ ↦ ?_
  rw [← Finsupp.sum_add]
  exact Finsupp.sum_congr fun n _ ↦ by ring

private lemma esvCentralSum_add_right (f g₁ g₂ : ℤ →₀ K) (coeff : ℤ → ℤ → K) :
    esvCentralSum f (g₁ + g₂) coeff =
      esvCentralSum f g₁ coeff + esvCentralSum f g₂ coeff := by
  rw [esvCentralSum, esvCentralSum, esvCentralSum, ← Finsupp.sum_add]
  exact Finsupp.sum_congr fun m _ ↦ Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by ring

private lemma esvCentralSum_smul_left (r : K) (f g : ℤ →₀ K) (coeff : ℤ → ℤ → K) :
    esvCentralSum (r • f) g coeff = r * esvCentralSum f g coeff := by
  rw [esvCentralSum, esvCentralSum, Finsupp.sum_smul_index' (g := f) (fun _ ↦ by simp),
    Finsupp.mul_sum]
  refine Finsupp.sum_congr fun m _ ↦ ?_; rw [Finsupp.mul_sum]
  exact Finsupp.sum_congr fun n _ ↦ by rw [smul_eq_mul]; ring

private lemma esvCentralSum_smul_right (r : K) (f g : ℤ →₀ K) (coeff : ℤ → ℤ → K) :
    esvCentralSum f (r • g) coeff = r * esvCentralSum f g coeff := by
  rw [esvCentralSum, esvCentralSum, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun m _ ↦ ?_
  rw [Finsupp.mul_sum, Finsupp.sum_smul_index' (g := g) (fun _ ↦ by simp)]
  exact Finsupp.sum_congr fun n _ ↦ by rw [smul_eq_mul]; ring

private lemma esvCentralSum_single (m n : ℤ) (coeff : ℤ → ℤ → K) :
    esvCentralSum (Finsupp.single m (1 : K)) (Finsupp.single n 1) coeff = coeff m n := by
  rw [esvCentralSum, Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
    mul_one, mul_one]

end Helpers

/-- The extended Schrödinger-Virasoro Lie algebra $\hat{\mathfrak{so}}$ over `K`, realized as
`(ℤ →₀ K)^4 × K^3` with basis `{L_n, M_n, N_n, Y_{n+1/2}, C_L, C_{LN}, C_N | n ∈ ℤ}`. -/
@[ext]
structure ExtendedSV (K : Type*) [CommRing K] where
  /-- Coefficient function on the Virasoro modes `L_n` (`n ∈ ℤ`). -/
  modeL : ℤ →₀ K
  /-- Coefficient function on the modes `M_n` (`n ∈ ℤ`). -/
  modeM : ℤ →₀ K
  /-- Coefficient function on the Heisenberg modes `N_n` (`n ∈ ℤ`). -/
  modeN : ℤ →₀ K
  /-- Coefficient function on the half-integer modes `Y_{n+1/2}` (`n ∈ ℤ`). -/
  modeY : ℤ →₀ K
  /-- Coefficient of the central element `C_L`. -/
  centralL : K
  /-- Coefficient of the central element `C_{LN}`. -/
  centralLN : K
  /-- Coefficient of the central element `C_N`. -/
  centralN : K

namespace ExtendedSV

section LinearStructure

variable {K : Type*} [CommRing K]

/-- Componentwise additive commutative group structure on `ExtendedSV K`. -/
noncomputable instance instAddCommGroup : AddCommGroup (ExtendedSV K) where
  zero := ⟨0, 0, 0, 0, 0, 0, 0⟩
  add x y := ⟨x.modeL + y.modeL, x.modeM + y.modeM, x.modeN + y.modeN, x.modeY + y.modeY,
    x.centralL + y.centralL, x.centralLN + y.centralLN, x.centralN + y.centralN⟩
  neg x := ⟨-x.modeL, -x.modeM, -x.modeN, -x.modeY, -x.centralL, -x.centralLN, -x.centralN⟩
  sub x y := ⟨x.modeL - y.modeL, x.modeM - y.modeM, x.modeN - y.modeN, x.modeY - y.modeY,
    x.centralL - y.centralL, x.centralLN - y.centralLN, x.centralN - y.centralN⟩
  nsmul n x := ⟨n • x.modeL, n • x.modeM, n • x.modeN, n • x.modeY,
    n • x.centralL, n • x.centralLN, n • x.centralN⟩
  zsmul z x := ⟨z • x.modeL, z • x.modeM, z • x.modeN, z • x.modeY,
    z • x.centralL, z • x.centralLN, z • x.centralN⟩
  add_assoc _ _ _ := ExtendedSV.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
    (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ExtendedSV.ext (zero_add _) (zero_add _) (zero_add _) (zero_add _)
    (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := ExtendedSV.ext (add_zero _) (add_zero _) (add_zero _) (add_zero _)
    (add_zero _) (add_zero _) (add_zero _)
  nsmul_zero _ := ExtendedSV.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
    (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := ExtendedSV.ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
    (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := ExtendedSV.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
    (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := ExtendedSV.ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
    (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
    (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ExtendedSV.ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
    (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
    (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := ExtendedSV.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
    (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := ExtendedSV.ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
    (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := ExtendedSV.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
    (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
    (sub_eq_add_neg _ _)

/-- Inhabited instance on `ExtendedSV K`, given by `0`. -/
noncomputable instance instInhabited : Inhabited (ExtendedSV K) := ⟨0⟩

/-- Componentwise `K`-module structure on `ExtendedSV K`. -/
noncomputable instance instModule : Module K (ExtendedSV K) where
  smul r x := ⟨r • x.modeL, r • x.modeM, r • x.modeN, r • x.modeY,
    r • x.centralL, r • x.centralLN, r • x.centralN⟩
  one_smul _ := ExtendedSV.ext (one_smul _ _) (one_smul _ _) (one_smul _ _) (one_smul _ _)
    (one_smul _ _) (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := ExtendedSV.ext (mul_smul _ _ _) (mul_smul _ _ _) (mul_smul _ _ _)
    (mul_smul _ _ _) (mul_smul _ _ _) (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := ExtendedSV.ext (smul_zero _) (smul_zero _) (smul_zero _) (smul_zero _)
    (smul_zero _) (smul_zero _) (smul_zero _)
  smul_add _ _ _ := ExtendedSV.ext (smul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _)
    (smul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := ExtendedSV.ext (add_smul _ _ _) (add_smul _ _ _) (add_smul _ _ _)
    (add_smul _ _ _) (add_smul _ _ _) (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := ExtendedSV.ext (zero_smul _ _) (zero_smul _ _) (zero_smul _ _) (zero_smul _ _)
    (zero_smul _ _) (zero_smul _ _) (zero_smul _ _)

section
variable (x y : ExtendedSV K) (r : K) (n : ℕ) (z : ℤ)
@[simp, grind =] theorem zero_modeL : (0 : ExtendedSV K).modeL = 0 := by rfl
@[simp, grind =] theorem zero_modeM : (0 : ExtendedSV K).modeM = 0 := by rfl
@[simp, grind =] theorem zero_modeN : (0 : ExtendedSV K).modeN = 0 := by rfl
@[simp, grind =] theorem zero_modeY : (0 : ExtendedSV K).modeY = 0 := by rfl
@[simp, grind =] theorem zero_centralL : (0 : ExtendedSV K).centralL = 0 := by rfl
@[simp, grind =] theorem zero_centralLN : (0 : ExtendedSV K).centralLN = 0 := by rfl
@[simp, grind =] theorem zero_centralN : (0 : ExtendedSV K).centralN = 0 := by rfl
@[simp, grind =] theorem add_modeL : (x + y).modeL = x.modeL + y.modeL := by rfl
@[simp, grind =] theorem add_modeM : (x + y).modeM = x.modeM + y.modeM := by rfl
@[simp, grind =] theorem add_modeN : (x + y).modeN = x.modeN + y.modeN := by rfl
@[simp, grind =] theorem add_modeY : (x + y).modeY = x.modeY + y.modeY := by rfl
@[simp, grind =] theorem add_centralL : (x + y).centralL = x.centralL + y.centralL := by rfl
@[simp, grind =] theorem add_centralLN : (x + y).centralLN = x.centralLN + y.centralLN := by rfl
@[simp, grind =] theorem add_centralN : (x + y).centralN = x.centralN + y.centralN := by rfl
@[simp, grind =] theorem neg_modeL : (-x).modeL = -x.modeL := by rfl
@[simp, grind =] theorem neg_modeM : (-x).modeM = -x.modeM := by rfl
@[simp, grind =] theorem neg_modeN : (-x).modeN = -x.modeN := by rfl
@[simp, grind =] theorem neg_modeY : (-x).modeY = -x.modeY := by rfl
@[simp, grind =] theorem neg_centralL : (-x).centralL = -x.centralL := by rfl
@[simp, grind =] theorem neg_centralLN : (-x).centralLN = -x.centralLN := by rfl
@[simp, grind =] theorem neg_centralN : (-x).centralN = -x.centralN := by rfl
@[simp, grind =] theorem sub_modeL : (x - y).modeL = x.modeL - y.modeL := by rfl
@[simp, grind =] theorem sub_modeM : (x - y).modeM = x.modeM - y.modeM := by rfl
@[simp, grind =] theorem sub_modeN : (x - y).modeN = x.modeN - y.modeN := by rfl
@[simp, grind =] theorem sub_modeY : (x - y).modeY = x.modeY - y.modeY := by rfl
@[simp, grind =] theorem sub_centralL : (x - y).centralL = x.centralL - y.centralL := by rfl
@[simp, grind =] theorem sub_centralLN : (x - y).centralLN = x.centralLN - y.centralLN := by rfl
@[simp, grind =] theorem sub_centralN : (x - y).centralN = x.centralN - y.centralN := by rfl
@[simp, grind =] theorem smul_modeL : (r • x).modeL = r • x.modeL := by rfl
@[simp, grind =] theorem smul_modeM : (r • x).modeM = r • x.modeM := by rfl
@[simp, grind =] theorem smul_modeN : (r • x).modeN = r • x.modeN := by rfl
@[simp, grind =] theorem smul_modeY : (r • x).modeY = r • x.modeY := by rfl
@[simp, grind =] theorem smul_centralL : (r • x).centralL = r • x.centralL := by rfl
@[simp, grind =] theorem smul_centralLN : (r • x).centralLN = r • x.centralLN := by rfl
@[simp, grind =] theorem smul_centralN : (r • x).centralN = r • x.centralN := by rfl
@[simp, grind =] theorem nsmul_modeL : (n • x).modeL = n • x.modeL := by rfl
@[simp, grind =] theorem nsmul_modeM : (n • x).modeM = n • x.modeM := by rfl
@[simp, grind =] theorem nsmul_modeN : (n • x).modeN = n • x.modeN := by rfl
@[simp, grind =] theorem nsmul_modeY : (n • x).modeY = n • x.modeY := by rfl
@[simp, grind =] theorem nsmul_centralL : (n • x).centralL = n • x.centralL := by rfl
@[simp, grind =] theorem nsmul_centralLN : (n • x).centralLN = n • x.centralLN := by rfl
@[simp, grind =] theorem nsmul_centralN : (n • x).centralN = n • x.centralN := by rfl
@[simp, grind =] theorem zsmul_modeL : (z • x).modeL = z • x.modeL := by rfl
@[simp, grind =] theorem zsmul_modeM : (z • x).modeM = z • x.modeM := by rfl
@[simp, grind =] theorem zsmul_modeN : (z • x).modeN = z • x.modeN := by rfl
@[simp, grind =] theorem zsmul_modeY : (z • x).modeY = z • x.modeY := by rfl
@[simp, grind =] theorem zsmul_centralL : (z • x).centralL = z • x.centralL := by rfl
@[simp, grind =] theorem zsmul_centralLN : (z • x).centralLN = z • x.centralLN := by rfl
@[simp, grind =] theorem zsmul_centralN : (z • x).centralN = z • x.centralN := by rfl
end

end LinearStructure

section Generators

variable (K : Type*) [CommRing K]

/-- Basis generator `L_n` (`n ∈ ℤ`) of `ExtendedSV K`. -/
noncomputable def esvL (n : ℤ) : ExtendedSV K := ⟨Finsupp.single n 1, 0, 0, 0, 0, 0, 0⟩
theorem esvL_def (n : ℤ) : esvL K n = ⟨Finsupp.single n 1, 0, 0, 0, 0, 0, 0⟩ := by rfl
@[simp, grind =] theorem esvL_modeL (n : ℤ) : (esvL K n).modeL = Finsupp.single n 1 := by rfl
@[simp, grind =] theorem esvL_modeM (n : ℤ) : (esvL K n).modeM = 0 := by rfl
@[simp, grind =] theorem esvL_modeN (n : ℤ) : (esvL K n).modeN = 0 := by rfl
@[simp, grind =] theorem esvL_modeY (n : ℤ) : (esvL K n).modeY = 0 := by rfl
@[simp, grind =] theorem esvL_centralL (n : ℤ) : (esvL K n).centralL = 0 := by rfl
@[simp, grind =] theorem esvL_centralLN (n : ℤ) : (esvL K n).centralLN = 0 := by rfl
@[simp, grind =] theorem esvL_centralN (n : ℤ) : (esvL K n).centralN = 0 := by rfl

/-- Basis generator `M_n` (`n ∈ ℤ`) of `ExtendedSV K`. -/
noncomputable def esvM (n : ℤ) : ExtendedSV K := ⟨0, Finsupp.single n 1, 0, 0, 0, 0, 0⟩
theorem esvM_def (n : ℤ) : esvM K n = ⟨0, Finsupp.single n 1, 0, 0, 0, 0, 0⟩ := by rfl
@[simp, grind =] theorem esvM_modeL (n : ℤ) : (esvM K n).modeL = 0 := by rfl
@[simp, grind =] theorem esvM_modeM (n : ℤ) : (esvM K n).modeM = Finsupp.single n 1 := by rfl
@[simp, grind =] theorem esvM_modeN (n : ℤ) : (esvM K n).modeN = 0 := by rfl
@[simp, grind =] theorem esvM_modeY (n : ℤ) : (esvM K n).modeY = 0 := by rfl
@[simp, grind =] theorem esvM_centralL (n : ℤ) : (esvM K n).centralL = 0 := by rfl
@[simp, grind =] theorem esvM_centralLN (n : ℤ) : (esvM K n).centralLN = 0 := by rfl
@[simp, grind =] theorem esvM_centralN (n : ℤ) : (esvM K n).centralN = 0 := by rfl

/-- Basis generator `N_n` (`n ∈ ℤ`) of `ExtendedSV K`. -/
noncomputable def esvN (n : ℤ) : ExtendedSV K := ⟨0, 0, Finsupp.single n 1, 0, 0, 0, 0⟩
theorem esvN_def (n : ℤ) : esvN K n = ⟨0, 0, Finsupp.single n 1, 0, 0, 0, 0⟩ := by rfl
@[simp, grind =] theorem esvN_modeL (n : ℤ) : (esvN K n).modeL = 0 := by rfl
@[simp, grind =] theorem esvN_modeM (n : ℤ) : (esvN K n).modeM = 0 := by rfl
@[simp, grind =] theorem esvN_modeN (n : ℤ) : (esvN K n).modeN = Finsupp.single n 1 := by rfl
@[simp, grind =] theorem esvN_modeY (n : ℤ) : (esvN K n).modeY = 0 := by rfl
@[simp, grind =] theorem esvN_centralL (n : ℤ) : (esvN K n).centralL = 0 := by rfl
@[simp, grind =] theorem esvN_centralLN (n : ℤ) : (esvN K n).centralLN = 0 := by rfl
@[simp, grind =] theorem esvN_centralN (n : ℤ) : (esvN K n).centralN = 0 := by rfl

/-- Basis generator `Y_{n+1/2}` (`n ∈ ℤ`) of `ExtendedSV K`. -/
noncomputable def esvY (n : ℤ) : ExtendedSV K := ⟨0, 0, 0, Finsupp.single n 1, 0, 0, 0⟩
theorem esvY_def (n : ℤ) : esvY K n = ⟨0, 0, 0, Finsupp.single n 1, 0, 0, 0⟩ := by rfl
@[simp, grind =] theorem esvY_modeL (n : ℤ) : (esvY K n).modeL = 0 := by rfl
@[simp, grind =] theorem esvY_modeM (n : ℤ) : (esvY K n).modeM = 0 := by rfl
@[simp, grind =] theorem esvY_modeN (n : ℤ) : (esvY K n).modeN = 0 := by rfl
@[simp, grind =] theorem esvY_modeY (n : ℤ) : (esvY K n).modeY = Finsupp.single n 1 := by rfl
@[simp, grind =] theorem esvY_centralL (n : ℤ) : (esvY K n).centralL = 0 := by rfl
@[simp, grind =] theorem esvY_centralLN (n : ℤ) : (esvY K n).centralLN = 0 := by rfl
@[simp, grind =] theorem esvY_centralN (n : ℤ) : (esvY K n).centralN = 0 := by rfl

/-- Central basis generator `C_L` of `ExtendedSV K`. -/
noncomputable def esvCL : ExtendedSV K := ⟨0, 0, 0, 0, 1, 0, 0⟩
theorem esvCL_def : esvCL K = ⟨0, 0, 0, 0, 1, 0, 0⟩ := by rfl
@[simp, grind =] theorem esvCL_modeL : (esvCL K).modeL = 0 := by rfl
@[simp, grind =] theorem esvCL_modeM : (esvCL K).modeM = 0 := by rfl
@[simp, grind =] theorem esvCL_modeN : (esvCL K).modeN = 0 := by rfl
@[simp, grind =] theorem esvCL_modeY : (esvCL K).modeY = 0 := by rfl
@[simp, grind =] theorem esvCL_centralL : (esvCL K).centralL = 1 := by rfl
@[simp, grind =] theorem esvCL_centralLN : (esvCL K).centralLN = 0 := by rfl
@[simp, grind =] theorem esvCL_centralN : (esvCL K).centralN = 0 := by rfl

/-- Central basis generator `C_{LN}` of `ExtendedSV K`. -/
noncomputable def esvCLN : ExtendedSV K := ⟨0, 0, 0, 0, 0, 1, 0⟩
theorem esvCLN_def : esvCLN K = ⟨0, 0, 0, 0, 0, 1, 0⟩ := by rfl
@[simp, grind =] theorem esvCLN_modeL : (esvCLN K).modeL = 0 := by rfl
@[simp, grind =] theorem esvCLN_modeM : (esvCLN K).modeM = 0 := by rfl
@[simp, grind =] theorem esvCLN_modeN : (esvCLN K).modeN = 0 := by rfl
@[simp, grind =] theorem esvCLN_modeY : (esvCLN K).modeY = 0 := by rfl
@[simp, grind =] theorem esvCLN_centralL : (esvCLN K).centralL = 0 := by rfl
@[simp, grind =] theorem esvCLN_centralLN : (esvCLN K).centralLN = 1 := by rfl
@[simp, grind =] theorem esvCLN_centralN : (esvCLN K).centralN = 0 := by rfl

/-- Central basis generator `C_N` of `ExtendedSV K`. -/
noncomputable def esvCN : ExtendedSV K := ⟨0, 0, 0, 0, 0, 0, 1⟩
theorem esvCN_def : esvCN K = ⟨0, 0, 0, 0, 0, 0, 1⟩ := by rfl
@[simp, grind =] theorem esvCN_modeL : (esvCN K).modeL = 0 := by rfl
@[simp, grind =] theorem esvCN_modeM : (esvCN K).modeM = 0 := by rfl
@[simp, grind =] theorem esvCN_modeN : (esvCN K).modeN = 0 := by rfl
@[simp, grind =] theorem esvCN_modeY : (esvCN K).modeY = 0 := by rfl
@[simp, grind =] theorem esvCN_centralL : (esvCN K).centralL = 0 := by rfl
@[simp, grind =] theorem esvCN_centralLN : (esvCN K).centralLN = 0 := by rfl
@[simp, grind =] theorem esvCN_centralN : (esvCN K).centralN = 1 := by rfl

/-- `ExtendedSV K` is nontrivial whenever `K` is nontrivial. -/
instance instNontrivial [Nontrivial K] : Nontrivial (ExtendedSV K) :=
  ⟨⟨esvCL K, 0, fun h ↦ one_ne_zero (α := K) (by simpa using congrArg ExtendedSV.centralL h)⟩⟩

variable {K}

private noncomputable def toProdEquiv :
    ExtendedSV K ≃ₗ[K] (ℤ →₀ K) × (ℤ →₀ K) × (ℤ →₀ K) × (ℤ →₀ K) × K × K × K where
  toFun x := (x.modeL, x.modeM, x.modeN, x.modeY, x.centralL, x.centralLN, x.centralN)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma modeL_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ExtendedSV K) :
    (∑ i ∈ s, f i).modeL = ∑ i ∈ s, (f i).modeL :=
  map_sum ((LinearMap.fst K (ℤ →₀ K) _).toAddMonoidHom.comp
    (toProdEquiv (K := K)).toAddMonoidHom) f s

private lemma modeM_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ExtendedSV K) :
    (∑ i ∈ s, f i).modeM = ∑ i ∈ s, (f i).modeM :=
  map_sum (((LinearMap.fst K (ℤ →₀ K) _).comp (LinearMap.snd K (ℤ →₀ K) _)).toAddMonoidHom.comp
    (toProdEquiv (K := K)).toAddMonoidHom) f s

private lemma modeN_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ExtendedSV K) :
    (∑ i ∈ s, f i).modeN = ∑ i ∈ s, (f i).modeN :=
  map_sum (((LinearMap.fst K (ℤ →₀ K) _).comp
    ((LinearMap.snd K (ℤ →₀ K) _).comp (LinearMap.snd K (ℤ →₀ K) _))).toAddMonoidHom.comp
    (toProdEquiv (K := K)).toAddMonoidHom) f s

private lemma modeY_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ExtendedSV K) :
    (∑ i ∈ s, f i).modeY = ∑ i ∈ s, (f i).modeY :=
  map_sum (((LinearMap.fst K (ℤ →₀ K) (K × K × K)).comp
    ((LinearMap.snd K (ℤ →₀ K) _).comp
      ((LinearMap.snd K (ℤ →₀ K) _).comp (LinearMap.snd K (ℤ →₀ K) _)))).toAddMonoidHom.comp
    (toProdEquiv (K := K)).toAddMonoidHom) f s

private lemma centralL_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ExtendedSV K) :
    (∑ i ∈ s, f i).centralL = ∑ i ∈ s, (f i).centralL :=
  map_sum (((LinearMap.fst K K (K × K)).comp
    ((LinearMap.snd K (ℤ →₀ K) _).comp
      ((LinearMap.snd K (ℤ →₀ K) _).comp
        ((LinearMap.snd K (ℤ →₀ K) _).comp (LinearMap.snd K (ℤ →₀ K) _))))).toAddMonoidHom.comp
    (toProdEquiv (K := K)).toAddMonoidHom) f s

private lemma centralLN_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ExtendedSV K) :
    (∑ i ∈ s, f i).centralLN = ∑ i ∈ s, (f i).centralLN :=
  map_sum (((LinearMap.fst K K K).comp ((LinearMap.snd K K (K × K)).comp
    ((LinearMap.snd K (ℤ →₀ K) _).comp
      ((LinearMap.snd K (ℤ →₀ K) _).comp
        ((LinearMap.snd K (ℤ →₀ K) _).comp (LinearMap.snd K (ℤ →₀ K) _)))))).toAddMonoidHom.comp
    (toProdEquiv (K := K)).toAddMonoidHom) f s

private lemma centralN_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ExtendedSV K) :
    (∑ i ∈ s, f i).centralN = ∑ i ∈ s, (f i).centralN :=
  map_sum (((LinearMap.snd K K K).comp ((LinearMap.snd K K (K × K)).comp
    ((LinearMap.snd K (ℤ →₀ K) _).comp
      ((LinearMap.snd K (ℤ →₀ K) _).comp
        ((LinearMap.snd K (ℤ →₀ K) _).comp (LinearMap.snd K (ℤ →₀ K) _)))))).toAddMonoidHom.comp
    (toProdEquiv (K := K)).toAddMonoidHom) f s

/-- Decomposition of any element `x : ExtendedSV K` into a finite `K`-linear combination of
generators `esvL`, `esvM`, `esvN`, `esvY`, `esvCL`, `esvCLN`, `esvCN`. -/
theorem eq_sum_generators (x : ExtendedSV K) :
    x = x.modeL.sum (fun n r ↦ r • esvL K n) + x.modeM.sum (fun n r ↦ r • esvM K n) +
      x.modeN.sum (fun n r ↦ r • esvN K n) + x.modeY.sum (fun n r ↦ r • esvY K n) +
      x.centralL • esvCL K + x.centralLN • esvCLN K + x.centralN • esvCN K := by
  refine ExtendedSV.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [add_modeL, add_modeL, add_modeL, add_modeL, add_modeL, add_modeL, Finsupp.sum,
      Finsupp.sum, Finsupp.sum, Finsupp.sum, modeL_finset_sum, modeL_finset_sum, modeL_finset_sum,
      modeL_finset_sum]
    simp only [smul_modeL, esvM_modeL, esvN_modeL, esvY_modeL, esvCL_modeL, esvCLN_modeL,
      esvCN_modeL, smul_zero, Finset.sum_const_zero, add_zero]
    conv_lhs => rw [← Finsupp.sum_single x.modeL, Finsupp.sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finsupp.smul_single]
  · rw [add_modeM, add_modeM, add_modeM, add_modeM, add_modeM, add_modeM, Finsupp.sum,
      Finsupp.sum, Finsupp.sum, Finsupp.sum, modeM_finset_sum, modeM_finset_sum, modeM_finset_sum,
      modeM_finset_sum]
    simp only [smul_modeM, esvL_modeM, esvN_modeM, esvY_modeM, esvCL_modeM, esvCLN_modeM,
      esvCN_modeM, smul_zero, Finset.sum_const_zero, zero_add, add_zero]
    conv_lhs => rw [← Finsupp.sum_single x.modeM, Finsupp.sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finsupp.smul_single]
  · rw [add_modeN, add_modeN, add_modeN, add_modeN, add_modeN, add_modeN, Finsupp.sum,
      Finsupp.sum, Finsupp.sum, Finsupp.sum, modeN_finset_sum, modeN_finset_sum, modeN_finset_sum,
      modeN_finset_sum]
    simp only [smul_modeN, esvL_modeN, esvM_modeN, esvY_modeN, esvCL_modeN, esvCLN_modeN,
      esvCN_modeN, smul_zero, Finset.sum_const_zero, zero_add, add_zero]
    conv_lhs => rw [← Finsupp.sum_single x.modeN, Finsupp.sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finsupp.smul_single]
  · rw [add_modeY, add_modeY, add_modeY, add_modeY, add_modeY, add_modeY, Finsupp.sum,
      Finsupp.sum, Finsupp.sum, Finsupp.sum, modeY_finset_sum, modeY_finset_sum, modeY_finset_sum,
      modeY_finset_sum]
    simp only [smul_modeY, esvL_modeY, esvM_modeY, esvN_modeY, esvCL_modeY, esvCLN_modeY,
      esvCN_modeY, smul_zero, Finset.sum_const_zero, zero_add, add_zero]
    conv_lhs => rw [← Finsupp.sum_single x.modeY, Finsupp.sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finsupp.smul_single]
  · simp [Finsupp.sum, centralL_finset_sum]
  · simp [Finsupp.sum, centralLN_finset_sum]
  · simp [Finsupp.sum, centralN_finset_sum]

/-- Generator extensionality for `K`-linear maps out of `ExtendedSV K`. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module K M] {f g : ExtendedSV K →ₗ[K] M}
    (hL : ∀ n : ℤ, f (esvL K n) = g (esvL K n)) (hM : ∀ n : ℤ, f (esvM K n) = g (esvM K n))
    (hN : ∀ n : ℤ, f (esvN K n) = g (esvN K n)) (hY : ∀ n : ℤ, f (esvY K n) = g (esvY K n))
    (hCL : f (esvCL K) = g (esvCL K)) (hCLN : f (esvCLN K) = g (esvCLN K))
    (hCN : f (esvCN K) = g (esvCN K)) : f = g := by
  refine LinearMap.ext fun x ↦ ?_
  conv_lhs => rw [eq_sum_generators x]
  conv_rhs => rw [eq_sum_generators x]
  simp only [Finsupp.sum, map_add, map_sum, map_smul, hL, hM, hN, hY, hCL, hCLN, hCN]

end Generators

section LieStructure

variable {K : Type*} [CommRing K] [Algebra ℚ K]

private noncomputable def esvCoeffY (m n : ℤ) : K :=
  algebraMap ℚ K ((n : ℚ) + (1 - m) / 2)

private noncomputable def esvCoeffCL (m n : ℤ) : K :=
  if m + n = 0 then algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) else 0

private def esvCoeffCLN (m n : ℤ) : K :=
  if m + n = 0 then ((m ^ 2 - m : ℤ) : K) else 0

private def esvCoeffCN (m n : ℤ) : K :=
  if m + n = 0 then (n : K) else 0

/-- Lie bracket on `ExtendedSV K` (`\hat{\mathfrak{so}}`) over any commutative `ℚ`-algebra `K`. -/
noncomputable instance instBracket : Bracket (ExtendedSV K) (ExtendedSV K) where
  bracket x y :=
    { modeL := x.modeL.sum fun m a ↦ y.modeL.sum fun n b ↦
        Finsupp.single (m + n) (((n : K) - m) * a * b)
      modeM :=
        (x.modeL.sum fun m a ↦ y.modeM.sum fun n b ↦ Finsupp.single (m + n) ((n : K) * a * b)) +
        (x.modeM.sum fun m a ↦ y.modeL.sum fun n b ↦
          Finsupp.single (m + n) (-(m : K) * a * b)) +
        (x.modeN.sum fun m a ↦ y.modeM.sum fun n b ↦ Finsupp.single (m + n) ((2 : K) * a * b)) +
        (x.modeM.sum fun m a ↦ y.modeN.sum fun n b ↦
          Finsupp.single (m + n) (-(2 : K) * a * b)) +
        (x.modeY.sum fun m a ↦ y.modeY.sum fun n b ↦
          Finsupp.single (m + n + 1) (((m : K) - n) * a * b))
      modeN :=
        (x.modeL.sum fun m a ↦ y.modeN.sum fun n b ↦ Finsupp.single (m + n) ((n : K) * a * b)) +
        (x.modeN.sum fun m a ↦ y.modeL.sum fun n b ↦ Finsupp.single (m + n) (-(m : K) * a * b))
      modeY :=
        (x.modeL.sum fun m a ↦ y.modeY.sum fun n b ↦
          Finsupp.single (m + n) (algebraMap ℚ K ((n : ℚ) + (1 - m) / 2) * a * b)) +
        (x.modeY.sum fun m a ↦ y.modeL.sum fun n b ↦
          Finsupp.single (m + n) (-algebraMap ℚ K ((m : ℚ) + (1 - n) / 2) * a * b)) +
        (x.modeN.sum fun m a ↦ y.modeY.sum fun n b ↦ Finsupp.single (m + n) (1 * a * b)) +
        (x.modeY.sum fun m a ↦ y.modeN.sum fun n b ↦ Finsupp.single (m + n) ((-1) * a * b))
      centralL := x.modeL.sum fun m a ↦ y.modeL.sum fun n b ↦
        (if m + n = 0 then algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) else 0) * a * b
      centralLN :=
        (x.modeL.sum fun m a ↦ y.modeN.sum fun n b ↦
          (if m + n = 0 then ((m ^ 2 - m : ℤ) : K) else 0) * a * b) +
        (x.modeN.sum fun m a ↦ y.modeL.sum fun n b ↦
          (-(if n + m = 0 then ((n ^ 2 - n : ℤ) : K) else 0)) * a * b)
      centralN := x.modeN.sum fun m a ↦ y.modeN.sum fun n b ↦
        (if m + n = 0 then (n : K) else 0) * a * b }

private lemma lie_modeL_eq (x y : ExtendedSV K) :
    (⁅x, y⁆).modeL = esvBilFinsupp x.modeL y.modeL (· + ·) (fun m n ↦ (n : K) - m) := by rfl
private lemma lie_modeM_eq (x y : ExtendedSV K) :
    (⁅x, y⁆).modeM =
      esvBilFinsupp x.modeL y.modeM (· + ·) (fun _ n ↦ (n : K)) +
      esvBilFinsupp x.modeM y.modeL (· + ·) (fun m _ ↦ -(m : K)) +
      esvBilFinsupp x.modeN y.modeM (· + ·) (fun _ _ ↦ (2 : K)) +
      esvBilFinsupp x.modeM y.modeN (· + ·) (fun _ _ ↦ -(2 : K)) +
      esvBilFinsupp x.modeY y.modeY (fun m n ↦ m + n + 1) (fun m n ↦ (m : K) - n) := by rfl
private lemma lie_modeN_eq (x y : ExtendedSV K) :
    (⁅x, y⁆).modeN =
      esvBilFinsupp x.modeL y.modeN (· + ·) (fun _ n ↦ (n : K)) +
      esvBilFinsupp x.modeN y.modeL (· + ·) (fun m _ ↦ -(m : K)) := by rfl
private lemma lie_modeY_eq (x y : ExtendedSV K) :
    (⁅x, y⁆).modeY =
      esvBilFinsupp x.modeL y.modeY (· + ·) (fun m n ↦ esvCoeffY m n) +
      esvBilFinsupp x.modeY y.modeL (· + ·) (fun m n ↦ -esvCoeffY n m) +
      esvBilFinsupp x.modeN y.modeY (· + ·) (fun _ _ ↦ 1) +
      esvBilFinsupp x.modeY y.modeN (· + ·) (fun _ _ ↦ -1) := by rfl
private lemma lie_centralL_eq (x y : ExtendedSV K) :
    (⁅x, y⁆).centralL = esvCentralSum x.modeL y.modeL esvCoeffCL := by rfl
private lemma lie_centralLN_eq (x y : ExtendedSV K) :
    (⁅x, y⁆).centralLN =
      esvCentralSum x.modeL y.modeN esvCoeffCLN +
      esvCentralSum x.modeN y.modeL (fun m n ↦ -esvCoeffCLN n m) := by rfl
private lemma lie_centralN_eq (x y : ExtendedSV K) :
    (⁅x, y⁆).centralN = esvCentralSum x.modeN y.modeN esvCoeffCN := by rfl

private lemma esv_add_left (x y z : ExtendedSV K) : ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ := by
  refine ExtendedSV.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [lie_modeL_eq, lie_modeM_eq, lie_modeN_eq, lie_modeY_eq, lie_centralL_eq,
      lie_centralLN_eq, lie_centralN_eq, add_modeL, add_modeM, add_modeN, add_modeY,
      add_centralL, add_centralLN, add_centralN, esvBilFinsupp_add_left,
      esvCentralSum_add_left] <;> abel

private lemma esv_add_right (x y z : ExtendedSV K) : ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ := by
  refine ExtendedSV.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [lie_modeL_eq, lie_modeM_eq, lie_modeN_eq, lie_modeY_eq, lie_centralL_eq,
      lie_centralLN_eq, lie_centralN_eq, add_modeL, add_modeM, add_modeN, add_modeY,
      add_centralL, add_centralLN, add_centralN, esvBilFinsupp_add_right,
      esvCentralSum_add_right] <;> abel

private lemma esv_smul_left (r : K) (x y : ExtendedSV K) : ⁅r • x, y⁆ = r • ⁅x, y⁆ := by
  refine ExtendedSV.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [lie_modeL_eq, lie_modeM_eq, lie_modeN_eq, lie_modeY_eq, lie_centralL_eq,
      lie_centralLN_eq, lie_centralN_eq, smul_modeL, smul_modeM, smul_modeN, smul_modeY,
      smul_centralL, smul_centralLN, smul_centralN, smul_eq_mul, esvBilFinsupp_smul_left,
      esvCentralSum_smul_left, smul_add, mul_add]

private lemma esv_smul_right (r : K) (x y : ExtendedSV K) : ⁅x, r • y⁆ = r • ⁅x, y⁆ := by
  refine ExtendedSV.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [lie_modeL_eq, lie_modeM_eq, lie_modeN_eq, lie_modeY_eq, lie_centralL_eq,
      lie_centralLN_eq, lie_centralN_eq, smul_modeL, smul_modeM, smul_modeN, smul_modeY,
      smul_centralL, smul_centralLN, smul_centralN, smul_eq_mul, esvBilFinsupp_smul_right,
      esvCentralSum_smul_right, smul_add, mul_add]

private lemma esv_neg_right (x y : ExtendedSV K) : ⁅x, -y⁆ = -⁅x, y⁆ := by
  rw [← neg_one_smul K y, esv_smul_right, neg_one_smul]

private noncomputable def esvAdLeft (x : ExtendedSV K) : ExtendedSV K →ₗ[K] ExtendedSV K where
  toFun y := ⁅x, y⁆; map_add' := esv_add_right x; map_smul' r y := esv_smul_right r x y

private noncomputable def esvAdRight (y : ExtendedSV K) : ExtendedSV K →ₗ[K] ExtendedSV K where
  toFun x := ⁅x, y⁆; map_add' x₁ x₂ := esv_add_left x₁ x₂ y; map_smul' r x := esv_smul_left r x y

private lemma esv_zero_right (x : ExtendedSV K) : ⁅x, (0 : ExtendedSV K)⁆ = 0 :=
  (esvAdLeft x).map_zero

attribute [local simp] lie_modeL_eq lie_modeM_eq lie_modeN_eq lie_modeY_eq lie_centralL_eq
  lie_centralLN_eq lie_centralN_eq esvBilFinsupp_zero_left esvBilFinsupp_zero_right
  esvBilFinsupp_single esvCentralSum_zero_left esvCentralSum_zero_right esvCentralSum_single
  esvCoeffY

variable (K)

@[simp, grind =] theorem lie_esvCL_left (x : ExtendedSV K) : ⁅esvCL K, x⁆ = 0 := by
  refine ExtendedSV.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
@[simp, grind =] theorem lie_esvCL_right (x : ExtendedSV K) : ⁅x, esvCL K⁆ = 0 := by
  refine ExtendedSV.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
@[simp, grind =] theorem lie_esvCLN_left (x : ExtendedSV K) : ⁅esvCLN K, x⁆ = 0 := by
  refine ExtendedSV.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
@[simp, grind =] theorem lie_esvCLN_right (x : ExtendedSV K) : ⁅x, esvCLN K⁆ = 0 := by
  refine ExtendedSV.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
@[simp, grind =] theorem lie_esvCN_left (x : ExtendedSV K) : ⁅esvCN K, x⁆ = 0 := by
  refine ExtendedSV.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
@[simp, grind =] theorem lie_esvCN_right (x : ExtendedSV K) : ⁅x, esvCN K⁆ = 0 := by
  refine ExtendedSV.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

@[simp, grind =] theorem lie_esvL_esvL (m n : ℤ) :
    ⁅esvL K m, esvL K n⁆ = ((n : K) - m) • esvL K (m + n) +
      (if m + n = 0 then algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) else 0) •
        esvCL K := by
  refine ExtendedSV.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (simp [esvCoeffCL]; split_ifs <;> simp)

@[simp, grind =] theorem lie_esvL_esvM (m n : ℤ) :
    ⁅esvL K m, esvM K n⁆ = (n : K) • esvM K (m + n) := by
  refine ExtendedSV.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

@[simp, grind =] theorem lie_esvM_esvL (m n : ℤ) :
    ⁅esvM K m, esvL K n⁆ = (-(m : K)) • esvM K (m + n) := by
  refine ExtendedSV.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

@[simp, grind =] theorem lie_esvL_esvN (m n : ℤ) :
    ⁅esvL K m, esvN K n⁆ = (n : K) • esvN K (m + n) +
      (if m + n = 0 then ((m ^ 2 - m : ℤ) : K) else 0) • esvCLN K := by
  refine ExtendedSV.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (simp [esvCoeffCLN]; split_ifs <;> simp)

@[simp, grind =] theorem lie_esvN_esvL (m n : ℤ) :
    ⁅esvN K m, esvL K n⁆ = (-(m : K)) • esvN K (m + n) +
      (-(if n + m = 0 then ((n ^ 2 - n : ℤ) : K) else 0)) • esvCLN K := by
  refine ExtendedSV.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (simp [esvCoeffCLN]; split_ifs <;> simp)

@[simp, grind =] theorem lie_esvN_esvM (m n : ℤ) :
    ⁅esvN K m, esvM K n⁆ = (2 : K) • esvM K (m + n) := by
  refine ExtendedSV.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

@[simp, grind =] theorem lie_esvM_esvN (m n : ℤ) :
    ⁅esvM K m, esvN K n⁆ = (-(2 : K)) • esvM K (m + n) := by
  refine ExtendedSV.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

@[simp, grind =] theorem lie_esvL_esvY (m n : ℤ) :
    ⁅esvL K m, esvY K n⁆ = algebraMap ℚ K ((n : ℚ) + (1 - m) / 2) • esvY K (m + n) := by
  refine ExtendedSV.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

@[simp, grind =] theorem lie_esvY_esvL (m n : ℤ) :
    ⁅esvY K m, esvL K n⁆ = (-algebraMap ℚ K ((m : ℚ) + (1 - n) / 2)) • esvY K (m + n) := by
  refine ExtendedSV.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

@[simp, grind =] theorem lie_esvN_esvY (m n : ℤ) :
    ⁅esvN K m, esvY K n⁆ = esvY K (m + n) := by
  refine ExtendedSV.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

@[simp, grind =] theorem lie_esvY_esvN (m n : ℤ) :
    ⁅esvY K m, esvN K n⁆ = -esvY K (m + n) := by
  refine ExtendedSV.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [Finsupp.single_neg]

@[simp, grind =] theorem lie_esvY_esvY (m n : ℤ) :
    ⁅esvY K m, esvY K n⁆ = ((m : K) - n) • esvM K (m + n + 1) := by
  refine ExtendedSV.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

@[simp, grind =] theorem lie_esvN_esvN (m n : ℤ) :
    ⁅esvN K m, esvN K n⁆ = (if m + n = 0 then (n : K) else 0) • esvCN K := by
  refine ExtendedSV.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (simp [esvCoeffCN]; split_ifs <;> simp)

@[simp, grind =] theorem lie_esvM_esvM (m n : ℤ) : ⁅esvM K m, esvM K n⁆ = 0 := by
  refine ExtendedSV.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

@[simp, grind =] theorem lie_esvM_esvY (m n : ℤ) : ⁅esvM K m, esvY K n⁆ = 0 := by
  refine ExtendedSV.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

@[simp, grind =] theorem lie_esvY_esvM (m n : ℤ) : ⁅esvY K m, esvM K n⁆ = 0 := by
  refine ExtendedSV.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

variable {K}

private lemma esv_skew (x y : ExtendedSV K) : ⁅x, y⁆ = -⁅y, x⁆ := by
  suffices h : esvAdRight y = -esvAdLeft y from LinearMap.congr_fun h x
  refine linearMap_ext (fun m ↦ ?_) (fun m ↦ ?_) (fun m ↦ ?_) (fun m ↦ ?_)
    (by simp [esvAdRight, esvAdLeft]) (by simp [esvAdRight, esvAdLeft])
    (by simp [esvAdRight, esvAdLeft])
  · refine LinearMap.congr_fun (linearMap_ext (f := esvAdLeft (esvL K m))
      (g := -esvAdRight (esvL K m)) (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_)
      (by simp [esvAdLeft, esvAdRight]) (by simp [esvAdLeft, esvAdRight])
      (by simp [esvAdLeft, esvAdRight])) y
    · change ⁅esvL K m, esvL K n⁆ = -⁅esvL K n, esvL K m⁆
      simp only [lie_esvL_esvL, neg_add, add_comm n m, ← neg_smul, neg_sub]
      by_cases h : m + n = 0
      · have hnm : n = -m := by omega
        simp [hnm, LieAlgebra.Virasoro.centralCoeff_neg]
      · simp [h]
    · change ⁅esvL K m, esvM K n⁆ = -⁅esvM K n, esvL K m⁆
      simp [add_comm m n, ← neg_smul]
    · change ⁅esvL K m, esvN K n⁆ = -⁅esvN K n, esvL K m⁆
      simp only [lie_esvL_esvN, lie_esvN_esvL, add_comm n m, ← neg_smul, neg_add, neg_neg]
    · change ⁅esvL K m, esvY K n⁆ = -⁅esvY K n, esvL K m⁆
      simp [add_comm m n, ← neg_smul]
  · refine LinearMap.congr_fun (linearMap_ext (f := esvAdLeft (esvM K m))
      (g := -esvAdRight (esvM K m)) (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_)
      (by simp [esvAdLeft, esvAdRight]) (by simp [esvAdLeft, esvAdRight])
      (by simp [esvAdLeft, esvAdRight])) y
    · change ⁅esvM K m, esvL K n⁆ = -⁅esvL K n, esvM K m⁆
      simp [add_comm m n, ← neg_smul]
    · change ⁅esvM K m, esvM K n⁆ = -⁅esvM K n, esvM K m⁆; simp
    · change ⁅esvM K m, esvN K n⁆ = -⁅esvN K n, esvM K m⁆
      simp [add_comm m n, ← neg_smul]
    · change ⁅esvM K m, esvY K n⁆ = -⁅esvY K n, esvM K m⁆; simp
  · refine LinearMap.congr_fun (linearMap_ext (f := esvAdLeft (esvN K m))
      (g := -esvAdRight (esvN K m)) (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_)
      (by simp [esvAdLeft, esvAdRight]) (by simp [esvAdLeft, esvAdRight])
      (by simp [esvAdLeft, esvAdRight])) y
    · change ⁅esvN K m, esvL K n⁆ = -⁅esvL K n, esvN K m⁆
      simp only [lie_esvN_esvL, lie_esvL_esvN, add_comm m n, ← neg_smul, neg_add]
    · change ⁅esvN K m, esvM K n⁆ = -⁅esvM K n, esvN K m⁆
      simp [add_comm m n, ← neg_smul]
    · change ⁅esvN K m, esvN K n⁆ = -⁅esvN K n, esvN K m⁆
      simp only [lie_esvN_esvN, add_comm n m, ← neg_smul]
      by_cases h : m + n = 0
      · have hnm : m = -n := by omega
        simp [hnm]
      · simp [h]
    · change ⁅esvN K m, esvY K n⁆ = -⁅esvY K n, esvN K m⁆
      simp [add_comm m n]
  · refine LinearMap.congr_fun (linearMap_ext (f := esvAdLeft (esvY K m))
      (g := -esvAdRight (esvY K m)) (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_)
      (by simp [esvAdLeft, esvAdRight]) (by simp [esvAdLeft, esvAdRight])
      (by simp [esvAdLeft, esvAdRight])) y
    · change ⁅esvY K m, esvL K n⁆ = -⁅esvL K n, esvY K m⁆
      simp [add_comm m n, ← neg_smul]
    · change ⁅esvY K m, esvM K n⁆ = -⁅esvM K n, esvY K m⁆; simp
    · change ⁅esvY K m, esvN K n⁆ = -⁅esvN K n, esvY K m⁆
      simp [add_comm m n]
    · change ⁅esvY K m, esvY K n⁆ = -⁅esvY K n, esvY K m⁆
      simp [add_comm m n, ← neg_smul, neg_sub]

private lemma esv_self (x : ExtendedSV K) : ⁅x, x⁆ = 0 := by
  have h2 : (2 : K) • ⁅x, x⁆ = 0 := by
    rw [two_smul]; conv_rhs => rw [← add_neg_cancel ⁅x, x⁆]
    exact congrArg (⁅x, x⁆ + ·) (esv_skew x x)
  have h2ne : (2 : K) * algebraMap ℚ K (1 / 2) = 1 := by
    rw [← map_ofNat (algebraMap ℚ K) 2, ← map_mul]; norm_num
  rw [← one_smul K ⁅x, x⁆, ← h2ne, mul_comm, mul_smul, h2, smul_zero]

private lemma esv_ite_right (p : Prop) [Decidable p] (x y z : ExtendedSV K) :
    ⁅x, if p then y else z⁆ = if p then ⁅x, y⁆ else ⁅x, z⁆ := by
  split_ifs <;> rfl

private noncomputable def esvJ (x y z : ExtendedSV K) : ExtendedSV K :=
  ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆

private lemma esvJ_cycle (x y z : ExtendedSV K) : esvJ x y z = esvJ y z x := by
  dsimp only [esvJ]; abel

private lemma esvJ_swap_left (x y z : ExtendedSV K) : esvJ x y z = -esvJ y x z := by
  dsimp only [esvJ]
  rw [esv_skew y z, esv_neg_right, esv_skew z x, esv_neg_right, esv_skew x y, esv_neg_right]; abel

private lemma esvJ_swap_right (x y z : ExtendedSV K) : esvJ x y z = -esvJ x z y := by
  rw [esvJ_cycle, esvJ_swap_left, ← esvJ_cycle]

private noncomputable def esvJ₁ (y z : ExtendedSV K) : ExtendedSV K →ₗ[K] ExtendedSV K :=
  esvAdRight ⁅y, z⁆ + (esvAdLeft y).comp (esvAdLeft z) + (esvAdLeft z).comp (esvAdRight y)
private noncomputable def esvJ₂ (x z : ExtendedSV K) : ExtendedSV K →ₗ[K] ExtendedSV K :=
  (esvAdLeft x).comp (esvAdRight z) + esvAdRight ⁅z, x⁆ + (esvAdLeft z).comp (esvAdLeft x)
private noncomputable def esvJ₃ (x y : ExtendedSV K) : ExtendedSV K →ₗ[K] ExtendedSV K :=
  (esvAdLeft x).comp (esvAdLeft y) + (esvAdLeft y).comp (esvAdRight x) + esvAdRight ⁅x, y⁆

private lemma esvJ₁_apply (y z x : ExtendedSV K) : esvJ₁ y z x = esvJ x y z := rfl
private lemma esvJ₂_apply (x z y : ExtendedSV K) : esvJ₂ x z y = esvJ x y z := rfl
private lemma esvJ₃_apply (x y z : ExtendedSV K) : esvJ₃ x y z = esvJ x y z := rfl

private lemma esvJ_ext_left {y z : ExtendedSV K}
    (hL : ∀ k, esvJ (esvL K k) y z = 0) (hM : ∀ k, esvJ (esvM K k) y z = 0)
    (hN : ∀ k, esvJ (esvN K k) y z = 0) (hY : ∀ k, esvJ (esvY K k) y z = 0) :
    ∀ x, esvJ x y z = 0 := fun x ↦ by
  rw [← esvJ₁_apply]
  refine LinearMap.congr_fun (linearMap_ext (f := esvJ₁ y z) (g := 0) hL hM hN hY ?_ ?_ ?_) x <;>
    simp [esvJ₁, esvAdRight, esvAdLeft, esv_zero_right]

private lemma esvJ_ext_mid {x z : ExtendedSV K}
    (hL : ∀ m, esvJ x (esvL K m) z = 0) (hM : ∀ m, esvJ x (esvM K m) z = 0)
    (hN : ∀ m, esvJ x (esvN K m) z = 0) (hY : ∀ m, esvJ x (esvY K m) z = 0) :
    ∀ y, esvJ x y z = 0 := fun y ↦ by
  rw [← esvJ₂_apply]
  refine LinearMap.congr_fun (linearMap_ext (f := esvJ₂ x z) (g := 0) hL hM hN hY ?_ ?_ ?_) y <;>
    simp [esvJ₂, esvAdRight, esvAdLeft, esv_zero_right]

private lemma esvJ_ext_right {x y : ExtendedSV K}
    (hL : ∀ n, esvJ x y (esvL K n) = 0) (hM : ∀ n, esvJ x y (esvM K n) = 0)
    (hN : ∀ n, esvJ x y (esvN K n) = 0) (hY : ∀ n, esvJ x y (esvY K n) = 0) :
    ∀ z, esvJ x y z = 0 := fun z ↦ by
  rw [← esvJ₃_apply]
  refine LinearMap.congr_fun (linearMap_ext (f := esvJ₃ x y) (g := 0) hL hM hN hY ?_ ?_ ?_) z <;>
    simp [esvJ₃, esvAdRight, esvAdLeft, esv_zero_right]

private lemma esvJ_p213 {x y z : ExtendedSV K} (h : esvJ x y z = 0) : esvJ y x z = 0 := by
  rw [esvJ_swap_left, h, neg_zero]
private lemma esvJ_p132 {x y z : ExtendedSV K} (h : esvJ x y z = 0) : esvJ x z y = 0 := by
  rw [esvJ_swap_right, h, neg_zero]
private lemma esvJ_p231 {x y z : ExtendedSV K} (h : esvJ x y z = 0) : esvJ y z x = 0 := by
  rw [← esvJ_cycle, h]
private lemma esvJ_p312 {x y z : ExtendedSV K} (h : esvJ x y z = 0) : esvJ z x y = 0 := by
  rw [esvJ_cycle, h]
private lemma esvJ_p321 {x y z : ExtendedSV K} (h : esvJ x y z = 0) : esvJ z y x = 0 := by
  rw [esvJ_cycle, esvJ_swap_left, h, neg_zero]

private lemma esvJ_LLL (k m n : ℤ) : esvJ (esvL K k) (esvL K m) (esvL K n) = 0 := by
  simp only [esvJ, lie_esvL_esvL, esv_add_right, esv_smul_right, lie_esvCL_right, smul_zero,
    add_zero, smul_add, smul_smul, show k + (m + n) = k + m + n by omega,
    show m + (n + k) = k + m + n by omega, show n + (k + m) = k + m + n by omega]
  calc _ = (((n : K) - m) * ((m + n : ℤ) - k) + ((k : K) - n) * ((n + k : ℤ) - m) +
        ((m : K) - k) * ((k + m : ℤ) - n)) • esvL K (k + m + n) +
        (((n : K) - m) * (if k + m + n = 0 then
            algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff k) else 0) +
          ((k : K) - n) * (if k + m + n = 0 then
            algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) else 0) +
          ((m : K) - k) * (if k + m + n = 0 then
            algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff n) else 0)) • esvCL K := by
          simp only [add_smul]; abel
    _ = 0 := by
      have hL : ((n : K) - m) * ((m + n : ℤ) - k) + ((k : K) - n) * ((n + k : ℤ) - m) +
          ((m : K) - k) * ((k + m : ℤ) - n) = 0 := by push_cast; ring
      have hC : ((n : K) - m) * (if k + m + n = 0 then
            algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff k) else 0) +
          ((k : K) - n) * (if k + m + n = 0 then
            algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) else 0) +
          ((m : K) - k) * (if k + m + n = 0 then
            algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff n) else 0) = 0 := by
        by_cases h : k + m + n = 0
        · simp only [h, ↓reduceIte]
          have hj := LieAlgebra.Virasoro.centralCoeff_jacobi h
          have hmap := congrArg (algebraMap ℚ K) hj
          simp only [map_add, map_mul, map_sub, map_intCast, map_zero] at hmap
          calc _ = -((((m : K) - n) * algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff k) +
              ((n : K) - k) * algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) +
              ((k : K) - m) * algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff n))) := by ring
            _ = 0 := by rw [hmap, neg_zero]
        · simp [h]
      rw [hL, hC, zero_smul, zero_smul, add_zero]

private lemma esvJ_LLM (k m n : ℤ) : esvJ (esvL K k) (esvL K m) (esvM K n) = 0 := by
  simp only [esvJ, lie_esvL_esvM, lie_esvM_esvL, lie_esvL_esvL, esv_add_right, esv_smul_right,
    lie_esvCL_right, smul_zero, add_zero, smul_smul,
    show k + (m + n) = k + m + n by omega, show m + (n + k) = k + m + n by omega,
    show n + (k + m) = k + m + n by omega, ← add_smul]
  rw [show ((n : K) * (m + n : ℤ) + (-(n : K)) * (n + k : ℤ) +
    ((m : K) - k) * (-n)) = 0 by push_cast; ring, zero_smul]

private lemma esvJ_LLN (k m n : ℤ) : esvJ (esvL K k) (esvL K m) (esvN K n) = 0 := by
  simp only [esvJ, lie_esvL_esvN, lie_esvN_esvL, lie_esvL_esvL, esv_add_right, esv_smul_right,
    lie_esvCLN_right, lie_esvCL_right, smul_zero, add_zero, smul_add, smul_smul,
    show k + (m + n) = k + m + n by omega, show m + (n + k) = k + m + n by omega,
    show n + (k + m) = k + m + n by omega]
  have hN : (n : K) * (m + n : ℤ) + (-(n : K)) * (n + k : ℤ) +
      ((m : K) - k) * (-(n : K)) = 0 := by push_cast; ring
  have hC : (n : K) * (if k + m + n = 0 then ((k ^ 2 - k : ℤ) : K) else 0) +
      (-(n : K)) * (if k + m + n = 0 then ((m ^ 2 - m : ℤ) : K) else 0) +
      ((m : K) - k) * -(if k + m + n = 0 then
        (((k + m) ^ 2 - (k + m) : ℤ) : K) else 0) = 0 := by
    by_cases h : k + m + n = 0
    · simp only [h, ↓reduceIte]
      have hn : n = -(k + m) := by omega
      rw [hn]; push_cast; ring
    · simp [h]
  calc _ = ((n : K) * (m + n : ℤ) + (-(n : K)) * (n + k : ℤ) +
        ((m : K) - k) * (-(n : K))) • esvN K (k + m + n) +
        ((n : K) * (if k + m + n = 0 then ((k ^ 2 - k : ℤ) : K) else 0) +
          (-(n : K)) * (if k + m + n = 0 then ((m ^ 2 - m : ℤ) : K) else 0) +
          ((m : K) - k) * -(if k + m + n = 0 then
            (((k + m) ^ 2 - (k + m) : ℤ) : K) else 0)) •
          esvCLN K := by simp only [add_smul]; abel
    _ = 0 := by rw [hN, hC, zero_smul, zero_smul, add_zero]

private lemma esvJ_LLY (k m n : ℤ) : esvJ (esvL K k) (esvL K m) (esvY K n) = 0 := by
  simp only [esvJ, lie_esvL_esvY, lie_esvY_esvL, lie_esvL_esvL, esv_add_right, esv_smul_right,
    lie_esvCL_right, smul_zero, add_zero, smul_smul,
    show k + (m + n) = k + m + n by omega, show m + (n + k) = k + m + n by omega,
    show n + (k + m) = k + m + n by omega, ← add_smul]
  simp only [← map_intCast (algebraMap ℚ K), ← map_sub, ← map_neg, ← map_mul, ← map_add]
  rw [show ((n : ℚ) + (1 - m) / 2) * ((m + n : ℤ) + (1 - k) / 2) +
    (-((n : ℚ) + (1 - k) / 2)) * ((n + k : ℤ) + (1 - m) / 2) +
    ((m : ℚ) - k) * (-((n : ℚ) + (1 - (k + m : ℤ)) / 2)) = 0 by push_cast; ring,
    map_zero, zero_smul]

private lemma esvJ_LMN (k m n : ℤ) : esvJ (esvL K k) (esvM K m) (esvN K n) = 0 := by
  simp only [esvJ, lie_esvM_esvN, lie_esvN_esvL, lie_esvL_esvM, lie_esvN_esvM, esv_add_right,
    esv_smul_right, lie_esvCLN_right, smul_zero, add_zero, smul_smul,
    show k + (m + n) = k + m + n by omega, show m + (n + k) = k + m + n by omega,
    show n + (k + m) = k + m + n by omega, ← add_smul]
  rw [show (-(2 : K)) * (m + n : ℤ) + (-(n : K)) * (-(2 : K)) +
    (m : K) * (2 : K) = 0 by push_cast; ring, zero_smul]

private lemma esvJ_LNN (k m n : ℤ) : esvJ (esvL K k) (esvN K m) (esvN K n) = 0 := by
  simp only [esvJ, lie_esvN_esvN, lie_esvN_esvL, lie_esvL_esvN, esv_add_right, esv_smul_right,
    lie_esvCN_right, lie_esvCLN_right, smul_zero, add_zero, zero_add]
  have hC : (-(n : K)) * (if m + (n + k) = 0 then ((n + k : ℤ) : K) else 0) +
      (m : K) * (if n + (k + m) = 0 then ((k + m : ℤ) : K) else 0) = 0 := by
    by_cases h : k + m + n = 0
    · have h1 : m + (n + k) = 0 := by omega
      have h2 : n + (k + m) = 0 := by omega
      simp only [h1, h2, ↓reduceIte]
      have hk1 : n + k = -m := by omega
      have hk2 : k + m = -n := by omega
      rw [hk1, hk2]; push_cast; ring
    · have h1 : m + (n + k) ≠ 0 := by omega
      have h2 : n + (k + m) ≠ 0 := by omega
      simp [h1, h2]
  simp only [smul_smul, ← add_smul, hC, zero_smul]

private lemma esvJ_LNY (k m n : ℤ) : esvJ (esvL K k) (esvN K m) (esvY K n) = 0 := by
  simp only [esvJ, lie_esvN_esvY, lie_esvY_esvL, lie_esvL_esvN, lie_esvL_esvY, lie_esvY_esvN,
    esv_add_right, esv_smul_right, lie_esvCLN_right, smul_zero, add_zero, smul_neg,
    show k + (m + n) = k + m + n by omega, show m + (n + k) = k + m + n by omega,
    show n + (k + m) = k + m + n by omega]
  rw [← neg_smul, ← add_smul, ← add_smul]
  simp only [← map_intCast (algebraMap ℚ K), ← map_neg, ← map_add]
  rw [show ((m + n : ℤ) + (1 - k) / 2) + (-((n : ℚ) + (1 - k) / 2)) +
    -(m : ℚ) = 0 by push_cast; ring, map_zero, zero_smul]

private lemma esvJ_LYY (k m n : ℤ) : esvJ (esvL K k) (esvY K m) (esvY K n) = 0 := by
  simp only [esvJ, lie_esvY_esvY, lie_esvY_esvL, lie_esvL_esvY, lie_esvL_esvM, esv_smul_right,
    smul_smul, show k + (m + n + 1) = k + m + n + 1 by omega,
    show m + (n + k) + 1 = k + m + n + 1 by omega, show n + (k + m) + 1 = k + m + n + 1 by omega,
    ← add_smul]
  simp only [← map_intCast (algebraMap ℚ K), ← map_sub, ← map_neg, ← map_mul, ← map_add]
  rw [show ((m : ℚ) - n) * (m + n + 1 : ℤ) +
    (-((n : ℚ) + (1 - k) / 2)) * (m - (n + k : ℤ)) +
    ((m : ℚ) + (1 - k) / 2) * (n - (k + m : ℤ)) = 0 by push_cast; ring, map_zero, zero_smul]

private lemma esvJ_NYY (k m n : ℤ) : esvJ (esvN K k) (esvY K m) (esvY K n) = 0 := by
  simp only [esvJ, lie_esvY_esvY, lie_esvY_esvN, lie_esvN_esvY, lie_esvN_esvM, esv_smul_right,
    esv_neg_right, smul_smul, show k + (m + n + 1) = k + m + n + 1 by omega,
    show m + (n + k) + 1 = k + m + n + 1 by omega, show n + (k + m) + 1 = k + m + n + 1 by omega]
  rw [← neg_smul, ← add_smul, ← add_smul, show ((m : K) - n) * 2 + -((m : K) - (n + k : ℤ)) +
    ((n : K) - (k + m : ℤ)) = 0 by push_cast; ring, zero_smul]

private lemma esvJ_L_gen (k : ℤ) (y z : ExtendedSV K) : esvJ (esvL K k) y z = 0 := by
  refine esvJ_ext_mid (fun m ↦ ?_) (fun m ↦ ?_) (fun m ↦ ?_) (fun m ↦ ?_) y
  · exact esvJ_ext_right (esvJ_LLL k m) (esvJ_LLM k m) (esvJ_LLN k m) (esvJ_LLY k m) z
  · refine esvJ_ext_right (fun n ↦ esvJ_p132 (esvJ_LLM k n m)) ?_ (esvJ_LMN k m) ?_ z <;>
      simp [esvJ, esv_neg_right, esv_smul_right, esv_zero_right]
  · exact esvJ_ext_right (fun n ↦ esvJ_p132 (esvJ_LLN k n m))
      (fun n ↦ esvJ_p132 (esvJ_LMN k n m)) (esvJ_LNN k m) (esvJ_LNY k m) z
  · exact esvJ_ext_right (fun n ↦ esvJ_p132 (esvJ_LLY k n m))
      (fun _ ↦ by simp [esvJ, esv_neg_right, esv_smul_right, esv_zero_right])
      (fun n ↦ esvJ_p132 (esvJ_LNY k n m)) (esvJ_LYY k m) z

private lemma esvJ_M_gen (k : ℤ) (y z : ExtendedSV K) : esvJ (esvM K k) y z = 0 := by
  refine esvJ_ext_mid (fun m ↦ ?_) (fun m ↦ ?_) (fun m ↦ ?_) (fun m ↦ ?_) y
  · refine esvJ_ext_right (fun n ↦ esvJ_p312 (esvJ_LLM m n k)) ?_
      (fun n ↦ esvJ_p213 (esvJ_LMN m k n)) ?_ z <;>
      simp [esvJ, esv_neg_right, esv_smul_right, esv_zero_right]
  · refine esvJ_ext_right ?_ ?_ ?_ ?_ z <;>
      simp [esvJ, esv_neg_right, esv_smul_right, esv_zero_right]
  · refine esvJ_ext_right (fun n ↦ esvJ_p231 (esvJ_LMN n k m)) (fun n ↦ ?_) (fun n ↦ ?_)
      (fun n ↦ ?_) z
    · simp [esvJ, esv_neg_right, esv_smul_right, esv_zero_right]
    · simp [esvJ, esv_ite_right, esv_neg_right, esv_smul_right, esv_zero_right,
        show m + (n + k) = n + (k + m) by omega, smul_smul]
    · simp [esvJ, esv_neg_right, esv_smul_right, esv_zero_right]
  · refine esvJ_ext_right ?_ ?_ ?_ ?_ z <;>
      simp [esvJ, esv_neg_right, esv_smul_right, esv_zero_right]

private lemma esvJ_N_gen (k : ℤ) (y z : ExtendedSV K) : esvJ (esvN K k) y z = 0 := by
  refine esvJ_ext_mid (fun m ↦ ?_) (fun m ↦ ?_) (fun m ↦ ?_) (fun m ↦ ?_) y
  · exact esvJ_ext_right (fun n ↦ esvJ_p312 (esvJ_LLN m n k))
      (fun n ↦ esvJ_p312 (esvJ_LMN m n k)) (fun n ↦ esvJ_p213 (esvJ_LNN m k n))
      (fun n ↦ esvJ_p213 (esvJ_LNY m k n)) z
  · refine esvJ_ext_right (fun n ↦ esvJ_p321 (esvJ_LMN n m k)) (fun n ↦ ?_) (fun n ↦ ?_)
      (fun n ↦ ?_) z
    · simp [esvJ, esv_neg_right, esv_smul_right, esv_zero_right]
    · simp [esvJ, esv_ite_right, esv_neg_right, esv_smul_right, esv_zero_right,
        show k + (m + n) = n + (k + m) by omega, smul_smul]
    · simp [esvJ, esv_neg_right, esv_smul_right, esv_zero_right]
  · refine esvJ_ext_right (fun n ↦ esvJ_p231 (esvJ_LNN n k m)) (fun n ↦ ?_) (fun n ↦ ?_)
      (fun n ↦ ?_) z
    · simp [esvJ, esv_ite_right, esv_neg_right, esv_smul_right, esv_zero_right,
        show k + (m + n) = m + (n + k) by omega, smul_smul]
    · simp [esvJ, esv_ite_right, esv_smul_right, esv_zero_right]
    · simp [esvJ, esv_ite_right, esv_neg_right, esv_smul_right, esv_zero_right,
        show k + (m + n) = m + (n + k) by omega]
  · exact esvJ_ext_right (fun n ↦ esvJ_p231 (esvJ_LNY n k m))
      (fun _ ↦ by simp [esvJ, esv_neg_right, esv_smul_right, esv_zero_right])
      (fun n ↦ by
        simp [esvJ, esv_ite_right, esv_neg_right, esv_smul_right, esv_zero_right,
          show n + (k + m) = k + (m + n) by omega])
      (esvJ_NYY k m) z

private lemma esvJ_Y_gen (k : ℤ) (y z : ExtendedSV K) : esvJ (esvY K k) y z = 0 := by
  refine esvJ_ext_mid (fun m ↦ ?_) (fun m ↦ ?_) (fun m ↦ ?_) (fun m ↦ ?_) y
  · exact esvJ_ext_right (fun n ↦ esvJ_p312 (esvJ_LLY m n k))
      (fun _ ↦ by simp [esvJ, esv_smul_right, esv_zero_right])
      (fun n ↦ esvJ_p312 (esvJ_LNY m n k)) (fun n ↦ esvJ_p213 (esvJ_LYY m k n)) z
  · refine esvJ_ext_right ?_ ?_ ?_ ?_ z <;>
      simp [esvJ, esv_neg_right, esv_smul_right, esv_zero_right]
  · exact esvJ_ext_right (fun n ↦ esvJ_p321 (esvJ_LNY n m k))
      (fun _ ↦ by simp [esvJ, esv_neg_right, esv_smul_right, esv_zero_right])
      (fun n ↦ by
        simp [esvJ, esv_ite_right, esv_neg_right, esv_smul_right, esv_zero_right,
          show m + (n + k) = n + (k + m) by omega])
      (fun n ↦ esvJ_p213 (esvJ_NYY m k n)) z
  · exact esvJ_ext_right (fun n ↦ esvJ_p231 (esvJ_LYY n k m))
      (fun _ ↦ by simp [esvJ, esv_smul_right, esv_zero_right])
      (fun n ↦ esvJ_p231 (esvJ_NYY n k m))
      (fun n ↦ by simp [esvJ, esv_smul_right]) z

private lemma esv_leibniz (x y z : ExtendedSV K) :
    ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆ := by
  have hJ : esvJ x y z = 0 :=
    esvJ_ext_left (fun k ↦ esvJ_L_gen k y z) (fun k ↦ esvJ_M_gen k y z)
      (fun k ↦ esvJ_N_gen k y z) (fun k ↦ esvJ_Y_gen k y z) x
  have h0 : ⁅x, ⁅y, z⁆⁆ - (⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆) = 0 := by
    calc ⁅x, ⁅y, z⁆⁆ - (⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆)
        = ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ := by
          rw [esv_skew ⁅x, y⁆ z, esv_skew x z, esv_neg_right, sub_add_eq_sub_sub,
            sub_neg_eq_add, sub_neg_eq_add, add_assoc, add_comm ⁅z, ⁅x, y⁆⁆ ⁅y, ⁅z, x⁆⁆,
            ← add_assoc]
      _ = esvJ x y z := by dsimp [esvJ]
      _ = 0 := hJ
  exact sub_eq_zero.mp h0

/-- `LieRing` structure on `ExtendedSV K` over any commutative `ℚ`-algebra `K`. -/
noncomputable instance instLieRing : LieRing (ExtendedSV K) where
  add_lie x y z := by exact esv_add_left x y z
  lie_add x y z := by exact esv_add_right x y z
  lie_self x := by exact esv_self x
  leibniz_lie x y z := by exact esv_leibniz x y z

/-- `LieAlgebra K` structure on `ExtendedSV K` over any commutative `ℚ`-algebra `K`. -/
noncomputable instance instLieAlgebra : LieAlgebra K (ExtendedSV K) where
  lie_smul r x y := by exact esv_smul_right r x y

/-- `ExtendedSV K` is non-abelian whenever `K` is nontrivial. -/
theorem esv_nonabelian [Nontrivial K] : ∃ x y : ExtendedSV K, ⁅x, y⁆ ≠ 0 := by
  refine ⟨esvN K 0, esvY K 0, fun h ↦ ?_⟩
  have hm := congrArg (fun v : ExtendedSV K ↦ v.modeY 0) h
  simp at hm

/-- The central generators `esvCL K`, `esvCLN K`, and `esvCN K` belong to the center of
`ExtendedSV K`. -/
theorem esvCL_mem_center : esvCL K ∈ LieAlgebra.center K (ExtendedSV K) := by
  rw [LieModule.mem_maxTrivSubmodule]; intro y; exact lie_esvCL_right K y

theorem esvCLN_mem_center : esvCLN K ∈ LieAlgebra.center K (ExtendedSV K) := by
  rw [LieModule.mem_maxTrivSubmodule]; intro y; exact lie_esvCLN_right K y

theorem esvCN_mem_center : esvCN K ∈ LieAlgebra.center K (ExtendedSV K) := by
  rw [LieModule.mem_maxTrivSubmodule]; intro y; exact lie_esvCN_right K y

/-- Exact characterization of `LieAlgebra.center K (ExtendedSV K)` over any commutative
`ℚ`-algebra `K`. -/
theorem mem_center_iff {x : ExtendedSV K} :
    x ∈ LieAlgebra.center K (ExtendedSV K) ↔
      x.modeL = 0 ∧ x.modeM = 0 ∧ x.modeN = 0 ∧ x.modeY = 0 := by
  have hbil : ∀ (m : ℤ) (f : ℤ →₀ K) (c : ℤ → K) (n : ℤ),
      (esvBilFinsupp (Finsupp.single m (1 : K)) f (· + ·) (fun _ k ↦ c k)) n =
        c (n - m) * f (n - m) := fun m f c n ↦ by
    rw [esvBilFinsupp, Finsupp.sum_single_index (by simp), Finsupp.sum_apply,
      Finsupp.sum_eq_single (n - m)]
    · simp [add_sub_cancel]
    · intro k _ hk; exact Finsupp.single_eq_of_ne (by omega : n ≠ m + k)
    · intro _; simp
  refine ⟨fun hx ↦ ?_, fun ⟨hL, hM, hN, hY⟩ ↦ ?_⟩
  · rw [LieModule.mem_maxTrivSubmodule] at hx
    have hL : x.modeL = 0 := Finsupp.ext fun n ↦ by
      by_cases hn : n = 0
      · subst hn
        have hm := congrArg (fun u : ExtendedSV K ↦ u.modeL 1) (hx (esvL K 1))
        simp only [zero_modeL, Finsupp.zero_apply] at hm
        rw [lie_modeL_eq, esvL_modeL, esvBilFinsupp, Finsupp.sum_single_index (by simp),
          Finsupp.sum_apply, Finsupp.sum_eq_single 0] at hm
        · simpa using hm
        · intro b _ hb0; exact Finsupp.single_eq_of_ne (by omega : (1 : ℤ) ≠ 1 + b)
        · intro _; simp
      · have hm := congrArg (fun u : ExtendedSV K ↦ u.modeL n) (hx (esvL K 0))
        simp only [zero_modeL, Finsupp.zero_apply] at hm
        rw [lie_modeL_eq, esvL_modeL, esvBilFinsupp, Finsupp.sum_single_index (by simp),
          Finsupp.sum_apply, Finsupp.sum_eq_single n] at hm
        · simp only [Finsupp.single_eq_same, zero_add, Int.cast_zero, sub_zero, mul_one] at hm
          have hq : algebraMap ℚ K ((n : ℚ)⁻¹) * (n : K) = 1 := by
            rw [← map_intCast (algebraMap ℚ K) n, ← map_mul,
              inv_mul_cancel₀ (Int.cast_ne_zero.mpr hn), map_one]
          have hm2 := congrArg (algebraMap ℚ K ((n : ℚ)⁻¹) * ·) hm
          rw [mul_zero, ← mul_assoc, hq, one_mul] at hm2
          exact hm2
        · intro b _ hbn; exact Finsupp.single_eq_of_ne (by omega : n ≠ 0 + b)
        · intro _; simp
    have hM : x.modeM = 0 := Finsupp.ext fun n ↦ by
      have hm := congrArg (fun u : ExtendedSV K ↦ u.modeM n) (hx (esvN K 0))
      simp only [zero_modeM, Finsupp.zero_apply, lie_modeM_eq, hL, esvN_modeL, esvN_modeM,
        esvN_modeY, esvN_modeN, esvBilFinsupp_zero_left, esvBilFinsupp_zero_right, zero_add,
        add_zero] at hm
      rw [hbil 0 x.modeM (fun _ ↦ (2 : K)) n, sub_zero] at hm
      have h2 : algebraMap ℚ K (2⁻¹) * (2 : K) = 1 := by
        rw [← map_ofNat (algebraMap ℚ K) 2, ← map_mul]; norm_num
      have hm2 := congrArg (algebraMap ℚ K (2⁻¹) * ·) hm
      rw [mul_zero, ← mul_assoc, h2, one_mul] at hm2
      simpa using hm2
    have hY : x.modeY = 0 := Finsupp.ext fun n ↦ by
      have hm := congrArg (fun u : ExtendedSV K ↦ u.modeY n) (hx (esvN K 0))
      simp only [zero_modeY, Finsupp.zero_apply, lie_modeY_eq, hL, esvN_modeL, esvN_modeY,
        esvN_modeN, esvBilFinsupp_zero_left, esvBilFinsupp_zero_right, zero_add, add_zero] at hm
      rw [hbil 0 x.modeY (fun _ ↦ (1 : K)) n, sub_zero, one_mul] at hm
      simpa using hm
    have hN : x.modeN = 0 := Finsupp.ext fun n ↦ by
      have hm := congrArg (fun u : ExtendedSV K ↦ u.modeY n) (hx (esvY K 0))
      simp only [zero_modeY, Finsupp.zero_apply, lie_modeY_eq, hL, hY, esvY_modeL, esvY_modeN,
        esvY_modeY, esvBilFinsupp_zero_right, zero_add, add_zero] at hm
      rw [hbil 0 x.modeN (fun _ ↦ (-1 : K)) n, sub_zero] at hm
      simpa using hm
    exact ⟨hL, hM, hN, hY⟩
  · rw [LieModule.mem_maxTrivSubmodule]
    intro y
    conv_lhs => rw [eq_sum_generators x]
    rw [hL, hM, hN, hY]
    simp [Finsupp.sum_zero_index, lie_add, lie_smul]

end LieStructure

end ExtendedSV

end Papers.arxiv_2408_14160
